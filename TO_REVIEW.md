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

### 9. `0b407118`, a fourth conjunct in `usubst`

Not a change to `cumulSpec0`, but a change to a definition of Matthieu's that
the expert should see. `usubst` in `Syntax/PCUICInstDef.v` gained, in the left
disjunct of its let-case,

```coq
rename (rshiftk (S x')) decl'.(decl_type) = decl.(decl_type).[↑^(S x) ∘s σ]
```

`cumul_rel` concludes at the type `lift0 (S i) decl.(decl_type)`. When `σ`
sends a let-bound variable to a variable `x'` of the target, the instantiated
derivation must be a `cumul_rel` at `x'`, whose index is
`lift0 (S x') decl'.(decl_type)`; `well_subst` supplies a typing derivation but
nothing moves the index, and `cumul_Cumul` would need a conversion between the
two types that is not available. **`urenaming` already carries exactly this
equation**, for every variable rather than only let-bound ones, which is why
renaming never met the problem.

It cannot be hoisted out of the disjunct: a substitution list may send a
let-bound variable to a term that is a `tRel` whose declared type is merely
convertible to the substituted one, and there the right disjunct applies and
the case closes by `cumul_Refl` instead.

Blast radius was small. `usubst` is used only in `PCUICInstDef.v`,
`PCUICInstConv.v` and `PCUICSubslet.v`; the five constructions
(`usubst_ext`, `usubst_Up`, `usubst_Up'`, `subs_usubst`, `subslet_usubst`)
each prove the new conjunct with the script that already proved the
`decl_body` one beside it, about 45 lines. `usubst_app`, `usubst_up_vass`,
`usubst_up_vdef` and the `closed_subst_*` family came for free.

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

### 10. `14957bd7`, the type-directed algorithmic conversion

`Conversion/PCUICAlgoConv.v` and `Conversion/PCUICAlgoConvSound.v`. Not a
change to `cumulSpec0`, but the design the route to injectivity rests on, so
recorded here for review.

Four judgements, on the shape of `logrel-mltt`'s `Definition/Conversion.agda`:
`conv_check` reduces the type and both terms to weak head normal form and
defers to `conv_whnf`; `conv_ne` compares neutrals and **infers** a type rather
than checking against one; `conv_ne_whnf` is `conv_ne` with that inferred type
reduced. Reduction is part of the rules rather than layered over them.

**The untyped comparison cannot survive as a fallback.** At `list (nat -> nat)`
the arguments `g` and `fun x => g x` are related by `cumulSpec0`, through
`cumul_Construct` on the spine and then `cumul_η_fun`, but the type there is
neither a product nor irrelevant, so a fallback branch would hand both to
`eq_term_upto_univ_napp` and fail. Eta at a subterm is visible only if the
recursive call knows the subterm's type.

**Record eta compares projections pairwise**, not by rebuilding the constructor
of the projections. This is what one wants in practice and it also makes the
recursion descend, at the projection's own type rather than at the record type
on strictly larger terms. The eta rules carry weak head normal form guards,
which the declarative rules do not.

**Two unplanned payoffs.** The `napp` overlap disappears, since `tInd` and
`tConstruct` are not neutral and so never head an application node, meaning
cumulativity of inductives can no longer be silently weakened to instance
equality. And `cumul_alt`, left commented out upstream, stops being a lemma: it
is what `conv_check` says.

**Symmetry forced mirror typing premises** on `cd_Ind`, `cd_Construct` and
`cd_Prod`. At the neutral layers the inferred type mentions the left side, so
swapping roles changes it to a convertible but not identical type; symmetry is
existential there, as `sym~` is in `Symmetry.agda`.

**`whnf` and `whne` are a deliberate over-approximation**, `PCUICNormal.v` not
existing here. A coarser guard enlarges the relation, so soundness is easier
and completeness harder, which is the safe direction. Sharpening it is O11.

Open statements, none of them proved:

| | |
|---|---|
| O1 | subject reduction |
| O2 | `red1` included in `cumulSpec` |
| O3 | algorithmic implies declarative, over all four judgements |
| O4 | admissibility of type conversion |
| O5 | symmetry: same type at the checking layers, existential at the neutral ones |
| O6 | `Conv` included in `Cumul` |
| O7 | the untyped comparison is contained in the typed one |
| O8 | declarative implies algorithmic |
| O9 | the coincidence theorem |
| O10 | pairwise record eta against `cumul_η_record` |
| O11 | sharpening `whnf` |
| O12 | stability under context conversion |
| O13 | absorbing a reduction prefix into a `conv_check` derivation |

`eq_term_App`, that the comparison preserves head shape, is **dropped and not
recoverable**: it is exactly the property surrendered to absorb eta, since at
`nat -> nat` eta relates a variable to an application.

This was described in earlier drafts as the most disruptive item in the port,
on the reasoning that every downstream consumer of head-shape preservation
would have to be re-derived from typing. **That was wrong and is withdrawn.**
`eq_term_App` and `leq_term_App` occur exactly twice in the whole upstream
tree, on their own `Lemma` lines: they have no consumers at all. Dropping them
costs nothing. The observation about eta and head shape stands; the cost
estimate attached to it did not.

### 11. `f9b1c145`, sort relevance, and a dependency that runs the other way

`Conversion/PCUICSortRelevance.v`. No admits, everything `Qed`. Landed for two
results and one correction.

**`cumulSpec0_sorts_inv`** is a complete inversion of a conversion between two
sorts at a sort type index. Exactly five rules survive: `cumul_Refl` and
`cumul_Sort`, which settle relevance outright, plus `cumul_Trans`, `cumul_Sym`,
`cumul_Cumul`, and `cumul_PI`. Everything else is excluded syntactically, the
congruences and reductions by the shape of their left-hand side, the eta rules
and the three case-shaped rules by the shape of their type index.

So **at a sort type index the only rule without an untyped counterpart that can
fire is `cumul_PI`**, and it fires exactly when `sort_not_irrelevant` fails.
That is the fact a type-directed comparison needs in order to dispatch
deterministically on a sort.

**`sort_not_irrelevant` is not proved, and it is not below injectivity of the
type constructors, it is at the same level.** Closing it needs a
confluence-strength analysis of chains passing through a redex that contracts
to a sort, and no-confusion between a sort and a product, since `cumul_η_fun`
fires as soon as `Σ ;;; Γ |- tSort a : tProd na A B` is derivable, which is
another instance of the same statement. It should therefore be picked up
**after** the algorithmic comparison of section 10, not before it. No
counterexample was found and it is not believed to be false.

`sort_typing_chain` reduces the whole remaining content to a single statement
about chains at the meta level, which sidesteps the reason a direct induction
fails: `cumulSpec0` composes only at a fixed type index, so index-sensitive
invariants die at `cumul_Cumul` and index-insensitive ones die at
`cumul_Trans`.

**A correction worth recording.** It is tempting to argue that a derivation of
`Σ ;;; Γ |- tSort s : tSort sProp` must be `type_Sort` followed by `type_Cumul`
steps, so that blocking conversions between sorts suffices. That is false, and
`type_sort_at_beta_redex` is the counterexample: `cumul_beta` read backwards
puts a beta-redex in the type position, well typed at the same sort, so the
intermediate types of the chain need not be sorts at all.

### 12. `51d9ce26`, the let restriction lifted, and an argument-order defect

**The let-free premise on `cumul_iota_irrel` is gone.**
`make_projections` now recurses over a **context** rather than a list of types,
and emits **no projection for a let declaration**: a let is not a component of
the scrutinee, its value being determined by the assumptions around it, and
`expand_lets` has already replaced it in the branch body. So the list has one
entry per assumption, which is what `iota_red 0` consumes.

The de Bruijn index is **unchanged**, still `tRel (#|ctx| - S #|ctx_args|)`.
Since `ctx_args` is now a suffix of `ctx` itself, that expression already is
the position of the declaration in the unsmashed context. What was wrong was
never the index, it was that lets were being given one at all.

The return predicate now substitutes into `expand_lets ctx_args (decl_type d)`
rather than `decl_type d`. That is the whole of the fix: the type lives in
`ctx_args`, `expand_lets` moves it to the smashed context, and the projections
of the tail are exactly a substitution for that. On a let-free context
`expand_lets` is the identity, so this specialises to the previous definition.

The arity is now a stated lemma, `make_projections_case_branch_length`,
`#|get_proj x| = context_assumptions br.(bcontext)`, under the alpha premise
`case_branch_typing` already carries.

**A separate defect found while doing it: the arguments were in the wrong
order.** `make_projections` must emit innermost-assumption-first, since that is
the order the return predicates want, but `iota_red` reverses the list it is
given, which is why `cumul_iota_rel` hands it `args` in constructor-application
order. The old rule passed the list unreversed, so the branch body received its
arguments **backwards**: `tRel 0`, the last constructor argument, was
substituted by the projection of the first. `get_proj` is now
`List.rev (make_projections ...)`. This was independent of let-ins, and
invisible to the `on_free_vars` and `rename` lemmas, which are order-blind.
Confirmed by computation on `[a2; z := b; a1]`.

**`red_iota_irrel` in `PCUICReduction.v` is now in step**: same projection
list, same `iota_red 0`, no let-free premise. The disagreement recorded in
section 7 is resolved.

Both consumers got **easier**, which is some evidence the shape is right.
`on_free_vars_make_projections` loses its pointwise per-entry hypothesis for a
plain `on_free_vars_ctx`, and its helper is deleted;
`rename_make_projections` loses a `mapi_ext` argument for two rewrites, needing
one new four-line lemma. `cumulSpec0_is_open` remains proved for all 29 rules
with no admits.

---

### 13. `aa66f996`, what the algorithmic judgements do and do not satisfy

`Conversion/PCUICAlgoConvProps.v` collects the properties of the four
algorithmic judgements of section 10. It is admit-free, and its value is as
much in what it refutes as in what it proves.

**Proved.** O6, that the algorithmic relation is stable under weakening of the
context by a well formed extension, and O13, that a neutral comparison
determines its inferred type up to conversion, both by the mutual induction
over the four judgements.

**Refuted, with counterexamples in the file.** O4 (reflexivity of
`conv_check` on well typed terms), O5 (transitivity), and O12 (that a
neutral comparison at `Cumul` implies one at `Conv`). None of the three holds
as stated. O4 and O5 fail because the judgements are type-directed and a
reflexivity or transitivity proof has to pick the whnf of the ambient type,
which the statements did not quantify over correctly. O12 fails outright: at
`Cumul` a neutral comparison may relate two sorts that are not equal.

These three are not defects of the algorithm; they are defects of the
statements I wrote in section 10, and they are the reason the completeness
argument is not simply an induction on the algorithmic relation.

**Two rules of `PCUICAlgoConv.v` still need repair,** found while proving the
above and not yet applied:

- `cd_Sort` concludes at `tSort (Sort.super s')` with no premise relating the
  two sorts' well formedness to that conclusion in the way `cd_Ind`,
  `cd_Construct` and `cd_Prod` do. It needs the same mirror premises.
- `cn_Rel` reads the type of the conclusion off `nth_error Γ n` directly. It
  should take it from a typing premise, as `var-refl` does in `logrel-mltt`,
  so that the inferred type is the one typing assigns rather than the raw
  declaration.

---

### 14. `HEAD`, soundness of the algorithmic conversion, modulo two lemmas

`Conversion/PCUICAlgoConvSound.v` proves **O3, that the algorithmic relation
implies the specification**: everything the algorithm accepts is derivable in
`cumulSpec0`. The induction is complete. It goes through
`algo_impl_spec_all`, a single simultaneous induction over all four
judgements, which is what the four-way mutual definition forces; no smaller
induction closes.

`O3_algo_impl_spec`, `O3_neutral_impl_spec`, `O10_eta_record_pairwise` and
`O2_red1_cumulSpec` are all discharged. `Print Assumptions` on each shows they
rest on exactly two named lemmas and nothing else, not even the guard axioms:

- `red1_cumulSpec`, that a `red1` step from a well typed term is a `Conv`
  derivation in the specification. Nine `red1` rules do not map across today.
  Four of them (`fix_red_ty`, `fix_red_body`, `cofix_red_ty`, `cofix_red_body`)
  need subject reduction, `red_beta` needs inversion on `tLambda`, `red_zeta`
  needs validity, and `red_fix` needs the relevance of the ambient type. Those
  are real dependencies, not gaps in the script.
- `record_eta_spine`, that the parameters of a well typed inductive
  application are well typed with a consistent instance, and that the
  constructor applied to the parameters and to all projections of `t` is again
  at the record type. This is record eta for typing.

**Two defects of `PCUICReduction.v` found here,** neither yet fixed:

- `red_iota_rel`'s first premise is written `Σ ;;; Γ |- ... ⇝ T`, a recursive
  reduction premise, where `cumul_iota_rel` has a typing premise `... : T`. As
  written the rule demands the scrutinee reduce, so iota never fires on a
  scrutinee already in normal form, and the `T` it binds is a reduct, not a
  type, so the `is_relevant typing Σ Γ T` beside it constrains nothing
  relevant. This only shrinks `red1`, so it is not unsound, but the rule
  cannot be mapped onto `cumul_iota_rel` until the `⇝` becomes a `:`.
- `red_iota_irrel` carries its branch premise at `Cumul`. `red1_cumulSpec`
  concludes at `Conv`, which is what `cc_red` needs since it uses reduction
  sequences in both directions, so the premise is needed at `Conv` and only
  `Cumul` is available.

Separately, the `array_red_*` rules are underivable, because `cumulSpec0` has
no `tPrim` rule at all. That is the same hole as the commented out
`cumul_Prim`, seen from the reduction side.

One simplification worth noting: threading `is_closed_context` through the
soundness proof turned out to be unnecessary, since `typing_closed_context`
recovers it from the typing derivation that `cc_red` already carries.

---

### 15. `HEAD`, two rules of the algorithmic conversion repaired, and two
refutations withdrawn

Section 13 recorded O4, O5 and O12 as refuted. Two of the three refutations
turned on defects in the rules, not on the statements, and both rules are now
repaired. **The refutations of O4 and O5 are withdrawn**; O12's is too, in the
part that section 13 called fatal.

**`cd_Sort`.** Its type index was written `tSort (Sort.super s')`,
syntactically, while its premise `compare_sort Σ pb s s'` is a semantic
comparison (`eq_sort` is `forall v, satisfies v φ -> val v u = val v u'`). So
two `Conv`-comparable sorts had their comparison at one type index and at no
other. It now carries the universe bound
`compare_sort Σ Cumul (Sort.super s') S` and concludes at `tSort S`.

A typing premise, the shape `cd_Ind` and `cd_Construct` use, would **not** have
worked: `cumul_Sort` in the specification is pinned the same way, so deriving
the conclusion at `tSort S` from `typing Σ Γ (tSort s') (tSort S)` needs
inversion on typing, which is the thing being built toward. The universe bound
is the same content in a form O3 can discharge, by `cumul_Sort` followed by
`cumul_Cumul`.

Two lemmas in `PCUICAlgoConvProps.v` now demonstrate the repair, both proved:
`conv_whnf_tSort_conv` is the sort case of O4, and `conv_whnf_tSort_sym` is the
sort case of O5, where symmetry recovers the bound for `s` from the bound for
`s'` by `leq_sort_super` and transitivity. `conv_whnf_tSort_conv` takes
`is_irrelevant typing Σ Γ (tSort S) -> is_irrelevant typing Σ Γ (tSort S')` as
a hypothesis for its `cd_PI` case, rather than smuggling in
`sort_not_irrelevant`, which `Conversion/PCUICSortRelevance.v` places at the
level of injectivity of type constructors.

**`cn_Rel`.** It read the inferred type off the context,
`lift0 (S n) decl.(decl_type)`. Under a context whose n-th declaration has a
merely convertible type the inferred type changed with it, and `conv_ne` has no
rule that converts an inferred type, which is what refuted O12. It now takes
its type from a typing premise, `typing Σ Γ (tRel n) A`, as logrel-mltt's
`var-refl` does. A typing premise is closed under conversion of the type by
`type_Cumul`, so the `cn_Rel` case of O12 closes by
`context_cumulativity_typing` alone.

**`ConvNeSymStatement`** now states the residual equality of the two inferred
types with the declarative `≤S` rather than the algorithmic `≤A`. Stated
algorithmically it implied weak normalisation of the type of every variable,
since `cc_red` can only produce a reflexive comparison by exhibiting a weak
head normal form. logrel-mltt's `sym~↑` likewise returns the declarative
`Γ ⊢ A ≡ B`.

**What is not withdrawn.** O4 still needs injectivity of Pi, at `cd_eta_fun`,
and confluence of `red1` with uniqueness of weak head normal forms, at
`cd_ne`. O5 is downstream of O4 through `cd_ne`. The existential shape of the
neutral half of O5 is not a defect and stays: `cn_App`, `cn_Proj` and `cn_Case`
infer a type mentioning the left-hand side. O12's other two obstructions stand,
namely that its context relation must be the decorated `cumul_ctx_pb` and must
preserve `decl_body` on the nose.

Both files remain admit-free and the whole build, PCUIC and SafeChecker, is
green.

---

### 16. `HEAD`, `type_Prim` commented out

`type_Prim` is commented out in `PCUICTyping.v`, with the restoration notes
kept in place of the rule. `typing` now has fourteen rules.

The reason is not that primitives are hard to type. It is that `cumulSpec0`
has no congruence for them: `cumul_Prim` was already commented out when this
branch was made, so `type_Prim` was the one typing rule with no matching rule
of the conversion relation. That gap blocks the universe instance congruence,

```
(Σ.1,univs) ;;; Γ |- t : T ->
cmp_universe_instance (eq_universe Σ) ui ui' ->
Σ ;;; Γ@[ui] |- t@[ui] ≤s[Conv] t@[ui'] : T@[ui]
```

which is proved by induction on the typing derivation with one conversion
congruence per typing rule, and which `cumul_Const`'s right half needs.
`subst_instance` does move a primitive array's universe, so `tPrim p@[ui]` and
`tPrim p@[ui']` are distinct terms that no rule of `cumulSpec0` relates.

**Restoring it needs more than uncommenting.** The text left in
`PCUICCumulativitySpec.v` for `cumul_Prim` is written for the old untyped
relation: its conclusion carries no type index, and its comparison premise is
`onPrims` at an untyped `eq_term : term -> term -> Type`. A typed conversion
needs each component compared at its own type, so `onPrims` needs a typed
counterpart giving, for `primArray`, `array_type` at
`tSort (sType a.(array_universe))` and `array_default` and `array_value` at
`array_type`, and the rule should conclude at `prim_type p prim_ty` as
`type_Prim` did.

**Files resynced,** nine of the thirteen predicted, since four of the
predicted occurrences were comments rather than code: `PCUICTyping.v` (the
rule, its `typing_size` case, its clause in both hand-written induction
principles, and its case in the proof of `typing_ind_env_app_size`),
`PCUICCumulSize.v` (the `typing_size'` case, the `T14` hypothesis of
`typing_cumulSpec0_ind`, and the two tactic lists), `Typing/PCUICClosedTyp.v`,
`PCUICWfUniverses.v`, `Typing/PCUICWeakeningEnvTyp.v`,
`Typing/PCUICRenameTyp.v`, `Typing/PCUICInstTyp.v`,
`Typing/PCUICContextConversionTyp.v`, `Typing/PCUICUnivSubstitutionTyp.v` and
`PCUICValidity.v`.

**One incidental fix.** The proof of `typing_ind_env_app_size` used a hypothesis
named `X14` that Rocq had named automatically, from the count of hypotheses
introduced above it; a stale comment `(* rename X13 into X14. *)` recorded that
this had already moved once. The `assert` now names it explicitly, so the proof
no longer depends on that count.

**One free simplification.** `head_global` in `PCUICValidity.v` loses `tPrim`
and goes from six heads to five, so the residual obligation `validity_global`
is correspondingly smaller. This is part of the queued validity refactor,
obtained here at no cost.

The whole build, PCUIC and SafeChecker, is green. `PCUICPrincipality.v` also
mentions `type_Prim` but is not in `_RocqProject` and was left alone.

---

### 17. `HEAD`, the typed universe-instance congruence, and 43/58

`Typing/PCUICUnivInstanceCongr.v` proves

```
(Σ.1, univs) ;;; Γ |- t : T ->
cmp_universe_instance (eq_universe Σ) u u' ->
Σ ;;; Γ@[u] |- t@[u] ≤s[Conv] t@[u'] : T@[u]
```

by one induction over typing with one congruence rule of `cumulSpec0` per
typing rule. All fourteen cases are proved and the file is admit-free.
`Print Assumptions` on the declaration-level corollary shows it rests on the
two guard axioms and nothing else.

This is what section 16 removed `type_Prim` for, and it closes
**`cumul_Const`'s right half, taking `PCUICCumulTyping.v` from 42/58 to 43/58
with 15 `admit`s.** Nothing else is unlocked: cases 5, 6, 9 and 13 need
inversion onto a spine, the substitution congruence for typed conversion, or
validity, none of which this supplies.

**The one structural difficulty, and how it is resolved.** A congruence relates
`t@[u]` to `t@[u']` in the context `Γ@[u]`. But `cumul_Fix`, `cumul_CoFix` and
the branch premises of `cumul_Case` carry typing premises for the `u'` side,
and those have to hold in the `u` context, while `typing_subst_instance` gives
them in `Γ@[u']`. The bridge is context conversion: `ctx_conv_ui` builds
`cumul_ctx Σ Γ@[u] Γ@[u']` by induction over the `wf_local` premise, so each
declaration's congruence is an induction hypothesis rather than a circular
appeal, and `context_cumulativity_typing` then moves the typings across.

**Two smaller points.** `cd_Sort`'s repair in section 15 has an analogue here:
`cumul_Sort` in the specification is pinned to `tSort (Sort.super s')`, so the
`type_Sort` case needs `cumul_Cumul` over a second `cumul_Sort` to land at the
type index the goal asks for. And the `tCase` case is where the two families of
contexts meet: `type_Case` states them as `case_predicate_context` and
`case_branch_context`, `cumul_predicate` and `cumul_branches` as
`inst_case_predicate_context` and `inst_case_branch_context`.
`case_predicate_context_eq` and `case_branch_context_eq`
(`Typing/PCUICRenameTyp.v`) say the two are equal, given exactly the
`conv_pctx` field of `case_side_conditions` and the per-branch
`eq_context_upto_names` of `case_branch_typing`.

`PCUICCumulTyping.v` also gains `weaken_ctx_cumulSpec0`, the conversion
analogue of `weaken_ctx`: a conversion between closed terms in the empty
context holds in any well formed context. The openness side conditions come
from `cumulSpec0_is_open`.

---

### 18. `HEAD`, the two `PCUICReduction.v` defects fixed

Both were reported in section 14 and are now repaired, since the weak head
strategy of section 19 has to map onto `red1`.

- **`red_iota_rel`.** Its first premise was written
  `Σ ;;; Γ |- mkApps (tConstruct ..) args ⇝ T`, a recursive reduction premise,
  where `cumul_iota_rel` has a typing premise `... : T`. As written the rule
  demanded that the scrutinee reduce, so iota never fired on a scrutinee
  already in normal form, and the `T` it bound was a reduct rather than a type,
  so the `is_relevant typing Σ Γ T` beside it constrained nothing relevant. It
  is now `typing Σ Γ (mkApps (tConstruct ..) args) T`.
- **`red_iota_irrel`.** Its branch premise was at `<=s`, that is at `Cumul`.
  Its shadow `cumul_iota_irrel` carries the premise at the `pb` of its own
  conclusion, and every client that maps `red1` into `cumulSpec0` concludes at
  `Conv`, since `cc_red` uses reduction sequences in both directions. It is
  now at `=s`.

Neither rule had any consumer in the build beyond comments, so the change is
confined to the two rules.

---

### 19. `HEAD`, a deterministic weak head reduction

`Conversion/PCUICNormal.v`, 706 lines, admit-free, resting on the guard axiom
and nothing else. **This is route B of the decision in the closing section: a
strategy instead of confluence.**

**`whred1`** is a deterministic weak head reduction. It is a *sub-relation* of
`red1` (`whred1_red1`), it never reduces under a binder, and from any term at
most one step is possible (`whred1_det`). Together with `whnf_whred1`, that a
weak head normal form does not step, a term has at most one weak head normal
form, which is what `cc_red` needs and what confluence would otherwise have to
supply.

**How determinism is arranged.** Every redex rule requires a value in head
position and every congruence requires the head to step, so the two are
disjoint and no rule needs a negative side condition, with one exception noted
below. Two design points carry that:

- The fixpoint rule fires at the **smallest** spine that can fire it, the one
  whose last argument is the recursive one. Stated at a larger spine it would
  overlap with the application congruence, since
  `mkApps f (args ++ [a])` is `tApp (mkApps f args) a`.
- `wh_fix_arg`, which reduces the recursive argument of a fixpoint waiting for
  it, is the one step that is not leftmost. It is what makes the strategy
  complete for fixpoints, since `red_fix` demands `is_constructor narg args`
  syntactically and the argument has to be exposed first.

**`whne` and `whnf` are sharpened and move here** from `PCUICAlgoConv.v`, where
they were a deliberate over-approximation. They are now indexed by `Σ` and `Γ`,
because whether a `tRel` or a `tConst` is blocked depends on whether it has a
body. The one negative side condition is in `whne_tApp`, which excludes a
fix-headed function: without it a fixpoint awaiting its last argument would be
neutral while the application supplying a constructor for that argument
reduces.

**What `whred1` deliberately omits.** `red_iota_irrel`, the proof-irrelevance
rule for matches at an irrelevant type, is not a strategy step. It applies to
an arbitrary scrutinee, so it overlaps with every congruence and no
deterministic relation can contain it. It is not an operational reduction
either: the algorithmic conversion handles proof irrelevance at the comparison
layer, in `cd_PI`, which is where it belongs. Omitting it keeps
`whred1 ⊆ red1` and costs nothing.

**`wf Σ` is assumed** for determinism and for `whnf_whred1`, and only for the
delta rule: `declared_constant` is membership in the declaration list, so two
declarations for the same name coincide only because a well formed environment
has no duplicate names.

---

### 20. `HEAD`, the strategy wired into the algorithmic conversion, and
uniqueness of weak head normal forms

Section 19 built `whred1`; this is what it is for.

**`red_typed` now carries `whred1`, not `red1`.** That is the essential
change: with an arbitrary `red1` step a term has many weak head normal forms
and `cc_red` determines nothing. Everything `whred1` does is a `red1` step, so
the relation only shrinks.

**`red_typed_whnf_unique` is proved** (`Conversion/PCUICAlgoConvProps.v`): two
`red_typed` sequences out of the same term, each ending in a weak head normal
form, end at the *same* term. It goes through `whnf_unique`
(`Conversion/PCUICNormal.v`), which is determinism plus the fact that a normal
form does not step. `Print Assumptions` shows it rests on the guard axiom and
nothing else. **This is the obstruction `cd_ne` of O4 was waiting on, and it
is now discharged without confluence.**

**`whne` and `whnf` are the sharp ones everywhere.** They gained `Σ` and `Γ`
arguments, which touched seven premise sites in `PCUICAlgoConv.v` and one in
the properties file. The old `red1_tSort`, an ad hoc argument that sorts do not
reduce, is replaced by `whred1_tSort`.

**O11 was the placeholder for this and is now half done.** It used to read
"sharpen `whnf`, then re-check completeness", with a note that the real
statement could not be written before the sharp `whnf` existed. The sharpening
and the uniqueness half are done. What remains under that number is
**progress**, `WhnfProgressStatement`: a well typed term is either a weak head
normal form or it steps. That is needed for completeness (O8) but *not* for
O4. It is genuinely hard: the `tCase`, `tProj` and `tFix` cases need that a
well typed scrutinee of inductive type is a constructor application or
neutral.

**O2 is restated at `whred1`, and six of its nine hard cases are gone.** It was
`Red1CumulSpecStatement`, now `Whred1CumulSpecStatement`. Of the nine `red1`
rules that did not map onto `cumulSpec0`:

- `fix_red_ty`, `fix_red_body`, `cofix_red_ty`, `cofix_red_body` needed subject
  reduction and the guard for a reduced mfixpoint. `whred1` never reduces
  inside a fixpoint's definitions, so those four rules do not exist;
- `array_red_val`, `array_red_def`, `array_red_type` needed a `cumul_Prim`.
  `whred1` has no `tPrim` rule either;
- the two `PCUICReduction.v` defects are fixed (section 18), and
  `red_iota_irrel` is not a strategy step at all.

**Three remain, and they are the cluster the whole branch is blocked on:**
`wh_beta` needs inversion on `tLambda`, `wh_zeta` needs validity, and `wh_fix`
needs to transport relevance between two types of one term, that is uniqueness
of types. Nothing specific to reduction is left in it. `whred1_cumulSpec` stays
`Admitted`, and it is still the only reason `algo_impl_spec` is not closed
under `Print Assumptions`.

`Conversion/PCUICNormal.v`, `PCUICAlgoConv.v` and `PCUICAlgoConvProps.v` are
all admit-free; `PCUICAlgoConvSound.v` keeps its two, `whred1_cumulSpec` and
`record_eta_spine`. Build green, PCUIC and SafeChecker.

---

### OPEN: `cumul_fix`'s relevance premise is about the wrong type (reported by Nicolas)

`cumul_fix` reads

```
typing Σ Γ (mkApps (tFix mfix idx) args) T ->
is_relevant typing Σ Γ T ->
unfold_fix mfix idx = Some (narg, fn) ->
is_constructor narg args = true ->
Σ ;;; Γ ⊢ mkApps (tFix mfix idx) args ≤s[pb] mkApps fn args : T
```

so the relevance condition was on `T`, the type of the fixpoint application
itself. **Nicolas reported that this is wrong**: it should be about the type of
the fixpoint's structural argument, the `narg`-th one. **Now fixed under
reading (a); see section 28.**

Recorded here with the two readings of the report, since it is a one-word
difference and the two are not equivalent:

- (a) the relevance is about the structural argument's type **instead of** the
  fixpoint's own type;
- (b) it is about the structural argument's type **as well as** the fixpoint's
  own type.

I read the report as (a), on the grounds that the comment beside the rule says
the point is to avoid undecidability, and it is the argument's inductive type
that decides whether iota can fire underneath. Nothing turns on the choice
until the rule is changed.

**Where the same premise is mirrored, and would have to move with it:**
`red_fix` in `PCUICReduction.v` and `wh_fix` in `Conversion/PCUICNormal.v` both
carry the premise in the current shape, and `cumul_iota_rel` / `red_iota_rel` /
`wh_iota` carry the analogous one for the match scrutinee.

**Why it matters beyond tidiness.** As it stands the premise is the third of
the three obstacles left in `whred1_cumulSpec` (section 20): under induction on
typing the ambient type index is one type of the term and the rule supplies
relevance of another, so bridging them is uniqueness of types. If the premise
is about the structural argument instead, that obstacle changes shape
entirely, and may disappear: the argument's type is fixed by the fixpoint's own
type and is not re-indexed by the induction. The same premise is also what
makes progress for the strategy fail at an irrelevant fixpoint, see section 21.

---

### 21. `HEAD`, termination and progress for the strategy

`Conversion/PCUICWhnfProgress.v`, 334 lines, admit-free, resting on the guard
axiom and nothing else. Three theorems.

**`whred1_wf`, termination.** On a well typed term the strategy is well
founded. It is `PCUICSN.v`'s normalization assumption transported along
`whred1_red1`, since every strategy step is a reduction step. No typing beyond
`welltyped` is used.

**`whnf_or_step`, progress.** Every term is a weak head normal form, or steps,
or is **blocked** in one of four ways. **Proved with no typing at all**, which
is the point: it says exactly what typing still has to rule out, namely the
four leaves of `whblocked`.

- `whb_app`: a `tSort`, `tProd` or `tPrim` in function position. Ill typed.
- `whb_case`, `whb_proj`: an eliminee that is a normal form but not neutral.
  This splits in two. When it is a `tLambda`, a sort, a product, an inductive
  or a primitive the term is ill typed. When it is a **constructor
  application** the term really is a redex, and what is missing is not
  classification but the side conditions of `wh_iota` and `wh_proj`: a typing
  derivation and, for `wh_iota`, relevance of the scrutinee's type.
- `whb_fix`: the same at the recursive argument of a fixpoint waiting for it.

So the residue is **one canonicity statement plus the relevance premises**, and
the relevance premises are precisely what Nicolas is revising in `cumul_fix`
(see the OPEN entry above). That is not a coincidence: as the premise stands,
relevance is asked of the type of the fixpoint application, and what the
strategy needs at that point is relevance of the structural argument's type.

**`whred_whnf_or_blocked`, the two together.** Iterating the strategy from a
well typed term reaches, in finitely many steps, a term that is a normal form
or is blocked. The recursion is on the accessibility witness rather than on a
typing derivation, so **no subject reduction is needed** to keep the invariant
across a step. With `whnf_unique` that endpoint is *the* weak head normal form
whenever it is one.

**Three supporting lemmas landed in `Conversion/PCUICNormal.v`:**
`whnf_former`, the head formers a normal form can have (`value_former` plus
`tLambda`, which is a normal form but not a value in head position, since
`tApp (tLambda ..) a` steps); `whnf_whne`, that a normal form whose head is not
canonical is neutral; and `whnf_tLambda_inv`, that a normal form with a lambda
head is a lambda.

`whne_tConst_free` is also restated as "no declaration at all" rather than
"`lookup_env` returns `None`", so that it covers a name bound to an inductive
and so that the delta case of `whne_whred1` closes by applying it directly.

---

### 22. `HEAD`, injectivity of Pi, proved

**Injectivity of Pi is done**, and so is the same statement for applied
inductive types. Both are in `Conversion/PCUICAlgoConvProps.v`, admit-free,
resting on the guard axiom and nothing else.

**Why it turned out to be inversion rather than a logical relation.** In the
*declarative* relation, injectivity of the type constructors is the theorem
logrel-mltt gets from its logical relation
(`Definition/Typed/Consequences/Injectivity.agda`), and that is what the
earlier notes in this repository were describing. In the *algorithmic*
relation it is inversion, because that relation is syntax directed: at a weak
head normal form a product can only be compared by `cd_Prod`, by `cd_Refl`, or
under proof irrelevance. **That is the point of having an algorithmic
relation**, and it is why the route Nicolas set out reaches injectivity without
building a logical relation.

Concretely:

- `conv_whnf_tProd_inv`: a product compared to a weak head normal form at a
  sort type is compared to a product, with the domains and the codomains
  compared. `conv_check_tProd_inv` is the checking-layer form, which is what
  O4 meets: **a term compared with a product reduces to a product.** Sorts do
  not step and neither do products, so the type index does not move.
- `conv_whnf_mkApps_tInd_inv`: the same for applied inductive types, which O4
  needs at `cd_eta_record`, `cd_Ind` and `cd_Construct`. Its supporting lemma
  `conv_ne_mkApps_tInd`, that an inductive spine is never neutral, is an
  induction down the spine: walking `cn_App` reaches the bare `tInd`, which
  matches no rule of `conv_ne`.

### CORRECTION: what `cd_ne` needs, and O14

An earlier note in `PCUICAlgoConvProps.v`, repeated in section 20 of this file,
said that O4's `cd_ne` case needed "confluence of `red1` and uniqueness of weak
head normal forms". **That is withdrawn.** Uniqueness is now available and does
not help: `cd_ne` carries the *inferred* type of a neutral, and O4 asks for the
comparison at a merely *convertible* type. Two convertible weak head normal
forms need not be equal, so no uniqueness result identifies them.

`conv_whnf_neutral_type_inv` says what is actually needed, and it is exactly
one thing. Inverting the type conversion when the source type is neutral leaves
three cases: the target is the same type, the two types are themselves related
as neutrals, or the sort is irrelevant. Only the middle one is open, and it is
now named **O14, `NeutralTypeTransportStatement`**, in `PCUICAlgoConv.v`:
transporting a neutral comparison along a neutral comparison of its inferred
types.

**OPEN, and it is a design gap rather than a missing proof.** logrel-mltt's
`ne-ins` demands that the *type* be neutral, and its `_~_↓_` records the type
only up to conversion, so the transport is built into the judgement. `cd_ne`
here omits the neutrality requirement, which the design note calls the safe
direction, and `cnw_red` pins the type to one particular weak head normal form.
The repair I would make, recorded in the file beside the statement:

```
| cnw_conv t u A B s :
    Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ A ->
    Σ ;;; Γ ⊢ A ~↓[Conv] B ▹ tSort s ->
    typing Σ Γ B (tSort s) ->
    Σ ;;; Γ ⊢ t ~↓[pb] u ▹ B
```

Its soundness case is `cumul_Cumul` over the two conversions the premises
supply, which is why the typing premise is there. It changes the inductive of
`PCUICAlgoConv.v` and so the soundness proof and the inversion lemmas above,
which is why it is put to you rather than made.

**Where that leaves O4.** Three of its four ingredients are discharged, the
fourth is O14, and beyond them O4 is one mutual induction, with `cd_eta_fun`
additionally needing O12 to move its body premise from `Γ ,, vass na A` to
`Γ ,, vass na' A'`.

---

### 23. `HEAD`, `cd_ne` put in logrel-mltt's `ne-ins` shape

Nicolas gave the rule from the Agda development:

```
ne-ins : Γ ⊢ k ∷ N -> Γ ⊢ l ∷ N -> Neutral N -> Γ ⊢ k ~ l ↓! M ->
         Γ ⊢ k [conv↓] l ∷ N
```

**Note what it does not say.** The inferred type `M` of the neutral comparison
and the type `N` the conclusion is at are related by nothing at all. `N` comes
from the two typing premises, and the only condition on it is that it be
neutral. My earlier proposal, `cnw_conv`, required a conversion between the
two types; that was a reconstruction from the shape of the rule rather than
the rule, and it is withdrawn.

`cd_ne` now reads

```
| cd_ne : forall t u A M,
    typing Σ Γ t A -> typing Σ Γ u A -> whne Σ Γ A ->
    Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : A
```

**A second rule was needed.** logrel-mltt keeps a separate judgement for types,
whose neutral rule is `ne : Γ ⊢ K ~ L ↓! U -> Γ ⊢ K [conv↓] L`. Here types are
compared at a sort by the same judgement, and `cd_ne` cannot cover that,
because a sort is not neutral. So `cd_ne_type` is that rule:

```
| cd_ne_type : forall t u s M,
    typing Σ Γ t (tSort s) -> typing Σ Γ u (tSort s) ->
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : tSort s
```

Neutrality of the two subjects is carried rather than derived from the
comparison. That is the safe direction, and it is exactly what type conversion
needs at this rule.

**What it bought, and what it cost.**

- **Bought: O4's neutral case.** `conv_whnf_neutral_type_inv` now returns
  `whne Σ Γ C` directly, so moving `cd_ne` from `A` to a convertible `C` is
  re-typing both sides by `type_Cumul` over O3, and nothing else. The inferred
  type is untouched. Two earlier claims about this case are withdrawn: that it
  needed confluence and uniqueness of weak head normal forms, and that it
  needed a transport along a comparison of the inferred types. Both were
  artefacts of the old rule.
- **Cost: O3 is now conditional on O14.** Turning `t ≤S[Conv] u : M` into
  `t ≤S[pb] u : A` needs a conversion between `M` and `A`, available in one
  direction only, because `M` is the PRINCIPAL type of the neutral. **O14 is
  now `NeutralPrincipalTypeStatement`**: the inferred type of a neutral is
  below every type the term has, with the sort as an output so that a client
  does not need validity separately. In logrel-mltt this is free, since types
  there are unique; in PCUIC it is principality, which sits in the same
  cluster as validity and inversion.

The trade is deliberate and, I think, the right way round: the old rule made
the O3 side free and left O4 stuck, and O4 is what completeness is downstream
of. `O3_algo_impl_spec` and `O3_neutral_impl_spec` are now stated as
`NeutralPrincipalTypeStatement -> ...`.

The three inversion lemmas of section 22 got *simpler*, not harder: their
`cd_ne` cases are now closed by "a sort is not neutral" rather than by an
argument about `conv_ne`. `whne_tSort_False`, `whne_tProd_False` and
`whne_tInd_False` are the new one-line lemmas in `Conversion/PCUICNormal.v`
that do it.

---

### 24. `HEAD`, moving a normal form and a strategy step between contexts

The ingredients O12 needs, and the restatement of O12 itself.

**The condition a context change has to satisfy** is that it store the same
*bodies*. Weak head reduction is context sensitive in exactly one place,
`wh_rel`, which unfolds the body at a variable, and `whne_tRel` is blocked in
exactly one place, when there is no such body. The types may move, which is
what the conversion clients need. `ctx_bodies_eq` in
`Conversion/PCUICNormal.v` is that condition, stated pointwise on
`nth_error`, with reflexivity, a snoc rule and an append rule.

**Three transport lemmas**, all proved: `whne_ctx`, `whnf_ctx` and
`whred1_ctx`. The first two need only the bodies. The third additionally needs
the decorated `cumul_ctx` and `wf_local Σ Δ`, because `wh_iota` and `wh_fix`
carry typing premises and `context_cumulativity_typing` is what moves those.

**O12 is restated** with the hypotheses section 13's analysis showed it needs,
all of which are now available: the decorated `cumul_ctx` rather than a
relation carrying only `conv_check` derivations, `wf_local Σ Δ`, and
`ctx_bodies_eq`. The third obstruction section 13 recorded, `cn_Rel` reading
its type off the context, is gone: that rule now takes its type from a typing
premise (section 15). The intended client, `cd_eta_fun` under type conversion,
extends by a `vass`, so the body condition costs it nothing.

What is left of O12 is the four-judgement mutual induction itself. Its heavy
cases are the two `tCase` records and the fixpoint premises, the same ones that
are heavy in every other structural induction on this branch.

---

### 25. `HEAD`, O12 proved

`Conversion/PCUICAlgoConvCtx.v`, 468 lines, admit-free, resting on the two
guard axioms and nothing else. **O12, stability of the algorithmic conversion
under context conversion, is proved for all four judgements**, and with it the
last named ingredient of O4 is in place.

`conv_ctx_vass` is the form O4 meets: the two contexts differ in one
assumption. It takes the judgement for the new domain whole rather than as a
bare typing, because the binder also stores a relevance, and `cd_Prod`, which
is where injectivity of Pi hands the client that domain, carries exactly that
judgement.

**All three obstructions section 13 recorded are gone.** The first two were
resolved by stating the hypotheses correctly, which sections 19 and 24 made
possible: the decorated `cumul_ctx` for the typing premises, and
`ctx_bodies_eq` for the strategy, which is context sensitive only at `wh_rel`.
The third, `cn_Rel` reading its inferred type off the context, was fixed in
section 15 by giving that rule a typing premise.

**Two things were more work than the shape suggested.** The fixpoint cases need
`wf_local Σ (Γ ,,, fix_context mfix)`, which `conv_mutrect` does not hand over;
it is recovered from the bodies' own judgements, with `nth_error mfix idx` as
the witness that the mfixpoint is non-empty. And the `tCase` case meets the
same two families of contexts as the universe congruence did in section 17:
the records state them as `case_predicate_context` and `case_branch_context`,
`cumul_predicate` and `cumul_branches` as the `inst_case_*` forms.
`csc_wf_inst_predctx` and `cbt_wf_inst_brctx` read the second off the first,
through `case_predicate_context_eq` and `case_branch_context_eq`.

**One incidental note for anyone reading the proof.** The induction hypothesis
for a nested `All3`, `All2` or `Alli` premise arrives as the parametricity
lifting `Scheme All` generates, and its constructors take FOUR arguments, the
witness, its lifting, the payload and its lifting. Destructuring one with a
three-name pattern silently shifts the names, which cost some time here; the
adapters `All3_all_impl`, `All2_all_impl` and `Alli_all_impl` now live in
`PCUICAlgoConv.v` so both clients share them.

---

### 26. `HEAD`, `cd_ne_ind`: neutrals at an inductive type (reported by Nicolas)

Nicolas: *I think Claude is also missing rules like `ℕ-ins` for neutrals at an
inductive type. Again a simplification in logrel as there is only one inductive
type `ℕ`.*

He is right, and the omission was real. `cd_ne` requires the TYPE to be
neutral, and an applied inductive is a value, not a neutral. `cd_Construct`
covers only canonical terms. So **two neutrals of inductive type could not be
compared at all**, which would have shown up as a completeness failure rather
than an unsound rule.

```
| cd_ne_ind : forall t u i univ args M,
    typing Σ Γ t (mkApps (tInd i univ) args) ->
    typing Σ Γ u (mkApps (tInd i univ) args) ->
    Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : mkApps (tInd i univ) args
```

logrel-mltt states this once, at `ℕ`, because that development has exactly one
inductive type; here it is a rule about an arbitrary applied inductive. This is
the same divergence as `cd_ne_type` in section 23, in a second place: there the
simplification was in universes, here in inductives.

**One deliberate difference from `cd_ne_type`.** This rule does *not* carry
neutrality of the two subjects. Nothing needs it, and requiring it would
exclude two cofixpoint applications, which are weak head normal at an inductive
type and are compared by `cn_CoFix` but are not `whne`.

Cheap to absorb: the four inversion lemmas of sections 22 and 23 are untouched
in substance, because `cd_ne_ind`'s type is an applied inductive and each of
them is at a sort type, so the new case is discharged by
`mkApps_tSort_inv`. O6, O12 and O3 each gain one line, O3's being the same
appeal to O14 that `cd_ne` and `cd_ne_type` make.

**A general note for the review.** Two omissions of this kind have now been
caught by the same cause, logrel-mltt being deliberately thinner than PCUIC.
The check worth doing systematically is to walk logrel's `[conv↓]` rules by the
type former they dispatch on, and confirm that every former has a rule here for
neutrals as well as for canonical terms. What is here now: a neutral type
(`cd_ne`), a sort (`cd_ne_type`), an applied inductive (`cd_ne_ind`), a product
(`cd_eta_fun`, which applies to any two terms including neutrals), a record
(`cd_eta_record`, likewise). The former with no neutral rule is `tPrim`, which
is moot while the primitive rules are commented out (section 16).

---

### 27. `HEAD`, `cd_ne_type` and `cd_ne_ind` simplified to match `ne`

Nicolas asked for these two to mirror `ne` in `Conversion.agda` more closely:
the inferred type of the neutral comparison IS the conclusion type, with no
separate typing premises and no carried neutrality.

```
| cd_ne_type : forall t u s,
    Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ tSort s -> Σ ;;; Γ ⊢ t ≤↓[pb] u : tSort s
| cd_ne_ind : forall t u i univ args,
    Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ mkApps (tInd i univ) args ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : mkApps (tInd i univ) args
```

**This is a clear improvement on the soundness side.** Both rules now discharge
in O3 by `spec_conv_pb` alone, because the inferred type is the conclusion
type. **Only `cd_ne` still needs O14**, and that is exactly right: `ne-ins` is
the rule that deliberately leaves the two types unrelated.

**One thing it costs, and it is worth flagging.** The three inversion lemmas
are back to their earlier form, discharging the `cd_ne_type` case by "no
neutral comparison has a sort, a product, an inductive spine on the left"
rather than by carried neutrality; that is fine. But
`conv_whnf_neutral_type_inv` no longer yields `whne Σ Γ C` in its middle case,
only `Σ ;;; Γ ⊢ A ~W[Conv] C ▹ tSort S`. O4's `cd_ne` case needs the former,
since `ne-ins` requires its type to be neutral.

So O4's `cd_ne` case now needs one new statement:

> **`conv_ne_neutral`**: if `Σ ;;; Γ ⊢ t ~N[pb] u ▹ T` then `t` and `u` are
> both neutral.

That is a smaller and more obviously true statement than the transport it
replaces, but it is not free as the rules stand: `cn_Rel` and `cn_Const` would
have to record that the variable has no body and the constant no body, which
they do not today. Both are correct additions on their own terms, since
`cc_red` only ever hands weak head normal forms to `conv_whnf`, and both mirror
`whne_tRel` and `whne_tConst`. Left for the next round rather than folded in
here.

---

### 28. `HEAD`, `cumul_fix`'s relevance premise moved to the structural argument

Reading (a) of the OPEN entry above, as instructed. The relevance is now asked
of the type of the fixpoint's **structural argument**, not of the type of the
fixpoint application:

```
| cumul_fix : forall mfix idx args narg fn arg Targ T,
    typing Σ Γ (mkApps (tFix mfix idx) args) T ->
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg args = true ->
    nth_error args narg = Some arg ->
    typing Σ Γ arg Targ ->
    is_relevant typing Σ Γ Targ ->
    Σ ;;; Γ ⊢ mkApps (tFix mfix idx) args ≤s[pb] mkApps fn args : T
```

`red_fix` (`PCUICReduction.v`) and `wh_fix` (`Conversion/PCUICNormal.v`) are
moved in step. Everything downstream absorbed it: the three induction
principles, `cumulSpec0_size`, `typing_cumulSpec0_ind`, renaming,
instantiation, universe substitution, context conversion, weakening,
openness, and the milestone file. **Determinism, uniqueness of weak head normal
forms, progress and termination all survive unchanged.** Build green.

The premise it replaces is the one section 20 named as the third of the three
obstacles left in `whred1_cumulSpec`, and that obstacle is now a different
shape: the argument's type is fixed by the redex rather than re-indexed by the
induction. Whether it closes is the next thing to try.

### RESOLVED (see section 29): the matching `whne` case

Nicolas also asked for `whne` to be fixed. It does need a new case, and the
reason is exactly the change above: with the relevance on the argument, a
fixpoint applied to a **constructor of irrelevant type** no longer fires, so it
is a normal form the algorithm has to be able to reach. Without a case for it,
`cc_red` can never be built on such a term, which is a completeness hole.

**Three formulations, each costing a different theorem, which is why this is
put to you rather than decided here.**

1. **Positive**, carrying `typing Σ Γ a Targ` and `is_irrelevant Σ Γ Targ`.
   Then `whnf_whred1` (a normal form does not step) needs to rule out the
   fixpoint also firing, and `wh_fix` supplies relevance of a *possibly
   different* type of the same argument. So it needs
   `relevance_exclusive`, now stated in `Conversion/PCUICNormal.v`: a term
   cannot have both a relevant and an irrelevant type. That is uniqueness of
   the relevance of a term, which `PCUICSortRelevance.v` isolates and which is
   not available here.
2. **Negative**, carrying `forall T, typing Σ Γ a T -> is_relevant Σ Γ T -> False`.
   `whnf_whred1` is then immediate, but a negative premise does not transport
   along a context change, so `whne_ctx` and with it **O12** break.
3. **Do nothing**, leaving such terms classified as blocked by
   `whnf_or_step` rather than as normal forms. Everything stays proved, and
   the completeness hole stays open.

There is a fourth wrinkle whichever is chosen: the case must also require the
argument to be a normal form, since a *reducible* argument of irrelevant type
still steps by `wh_fix_arg`. Requiring `whnf Σ Γ a` makes `whne` and `whnf`
mutually inductive, which is a restructuring of both and of every proof that
inverts them.

My recommendation was (1) plus the mutual restructuring, and that is what was
chosen; section 29 records what it cost.

---

### 29. `HEAD`, the matching `whne` case, option (1)

Option (1) of the OPEN entry above, as instructed. `whne` gains a fourth
stuck-fixpoint case, and `whne` and `whnf` become **mutually inductive**.

```
| whne_tFix_irrel mfix idx args narg fn a Targ :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a ->
    whnf Γ a ->
    typing Σ Γ a Targ -> is_irrelevant typing Σ Γ Targ ->
    whne Γ (mkApps (tFix mfix idx) args)
```

The `whnf Γ a` premise is what makes it mutual, and it is not decoration: a
*reducible* argument of irrelevant type still steps, by `wh_fix_arg`. Both
premises are needed to rule out both fixpoint rules.

**The assumption this buys, and where it is confined.**
`relevance_exclusive Σ` says a term cannot have both a relevant and an
irrelevant type. It is stated in `Conversion/PCUICNormal.v` and taken as a
hypothesis by exactly the results that must rule out a fixpoint being at once
fireable and stuck: `whne_whred1`, `whnf_whred1`, `whnf_unique`, and their two
clients `red_typed_whnf_unique` and `conv_check_neutral_type_inv`. Nothing else
sees it. It is uniqueness of the relevance of a term, which
`Conversion/PCUICSortRelevance.v` isolates.

**What had to be restructured.**

- `whne_whred1` and `whnf_whred1` are now one mutual induction,
  `whne_whnf_whred1`, over `whne_whnf_mutrect`. The new case needs exactly the
  other half's conclusion for its argument, which is why they cannot be
  separated.
- `whne_ctx` and `whnf_ctx` likewise become one mutual lemma, and they now need
  the **decorated** `cumul_ctx` and `wf_local Σ Δ`, not only `ctx_bodies_eq`,
  because the new case carries a typing derivation. O12's `whne_cc` and
  `whnf_cc` pass the bundle they already had, so O12 itself is unchanged.
- `whred1_tFix_stuck`, the helper behind all the stuck cases, had its third
  hypothesis generalised from `isConstruct_app a = false` to "`wh_fix` cannot
  fire at this argument". A neutral argument discharges that because it is not
  constructor headed; an argument of irrelevant type discharges it by
  `relevance_exclusive`. One helper now serves both.
- `whne_tFix_inv` gains a fourth disjunct, and the fixpoint branch of
  `whnf_app_progress` a fourth case.

**Everything else survives**: determinism, uniqueness of weak head normal
forms, progress, termination and O12 are all still proved, admit-free, on the
two guard axioms. Note that `whnf_or_step` cannot itself produce the new case,
since irrelevance is not decidable from the syntax; such a term is still
reported as blocked there, which is correct, since progress is a statement
about what the strategy does rather than about which terms are normal.

---

### 30. `HEAD`, the fixpoint case of O2 closes, and what is left

**`whred1_cumulSpec_fix` is proved**, six lines. It is the `wh_fix` case of O2
and the payoff of section 28: both `cumul_fix` and `wh_fix` now speak of the
type of the **structural argument**, the same type, so there is nothing to
bridge. Before the move, one asked for relevance of the ambient type index and
the other supplied relevance of a possibly different type of the same term, and
bridging them was uniqueness of types.

**O2's list of hard cases is now two, and neither is about reduction**:
`wh_beta` needs inversion at `tLambda`, `wh_zeta` needs validity. Everything
else in that induction is a congruence or a rule whose `cumulSpec0` counterpart
concludes at a type supplied by a typing premise.

## What is next, in order

**1. O4's neutral case needs a decision, and it is the same shape as the last
two.** With `cd_ne_type` simplified (section 27),
`conv_whnf_neutral_type_inv` gives `Σ ;;; Γ ⊢ A ~W[Conv] C ▹ tSort S` and O4
needs `whne Σ Γ C`, because `ne-ins` requires its type to be neutral. I
investigated the obvious route, "a `conv_ne` relates neutrals", and **it is
false as the rules stand**:

- `cn_Rel` does not record that the variable has no body, and `cn_Const` does
  not record that the constant has none. Both are correct additions and mirror
  `whne_tRel` and `whne_tConst`.
- `cn_App` is the real obstruction. It compares `tApp t a` with `tApp t' a'`
  whenever the heads are related, including when the head is a fixpoint about
  to fire, in which case the application is not neutral at all. The weaker
  statement "`conv_ne` PRESERVES neutrality" fails at the same place, because
  the arguments are compared by the CHECKING judgement, which carries no
  neutrality.

  This is not unsoundness; it is `conv_ne` being larger than the neutrals, the
  safe direction for completeness. But it means O4 cannot read neutrality of
  the right-hand side off the comparison without a side condition on `cn_App`.

In logrel-mltt the corresponding step of `convConv` gets "a whnf convertible to
a neutral type is neutral" from the logical relation. **The cheapest analogue
here is to give `cn_App` the condition that keeps it inside the neutrals**, but
that is a rule change and belongs to you.

**2. O14**, principality of the inferred type of a neutral, which O3 has needed
since `cd_ne` took its `ne-ins` shape, and which O4 needs through O3.

**3. O4 itself**, once 1 and 2 are settled. Every other ingredient is proved:
injectivity of Pi and of applied inductives (section 22), O12 (section 25).

**4. The two remaining cases of O2**, inversion at `tLambda` and validity, and
`record_eta_spine`, which wants the spine machinery. These are the same cluster
the 15 remaining half-obligations of `PCUICCumulTyping.v` wait on.

---

### 31. `HEAD`, `cn_App` keeps the neutral judgement inside the neutrals

Nicolas's diagnosis, and his proposal to make it a side condition of `cn_App`
that the head is not a fixpoint about to fire. Two things came out of trying
it, one of them a correction to the proposal.

**The condition has to mention the ARGUMENT, not only the head.** A fixpoint
waiting for exactly one more argument does not fire on a NEUTRAL argument, so
excluding fix-headed heads outright would lose those comparisons, which are
legitimate. And it does not fire on a lambda either, but such a term is ill
typed and is not neutral, so no condition on the head alone separates the two
cases. Nicolas's own remark points at the fix: when the terms are in weak head
normal form the bad configuration cannot arise, and what is missing is that the
rule does not record it. So the rule records it:

```
| cn_App : forall t t' a a' na A B s,
    typing Σ Γ (tProd na A B) (tSort s) ->
    Σ ;;; Γ ⊢ t ~↓[Conv] t' ▹ tProd na A B ->
    Σ ;;; Γ ⊢ a ≤↑[Conv] a' : A ->
    whne Σ Γ (tApp t a) -> whne Σ Γ (tApp t' a') ->
    Σ ;;; Γ ⊢ tApp t a ~↑[pb] tApp t' a' ▹ B {0 := a}
```

It costs nothing where the rule is used: `cc_red` hands `conv_whnf` weak head
normal forms, and a normal form whose head is a fixpoint is already one of the
four stuck cases of `whne`.

**`conv_ne_neutral` is proved**, and it is a PRESERVATION statement, not
"`conv_ne` relates neutrals". The latter is false and will stay false:
`cn_Fix` compares two bare fixpoints, which are neutral, but `cn_CoFix`
compares two cofixpoints, which are values. Stated as
`t ~N u ▹ T -> whne Σ Γ t -> whne Σ Γ u`, the cofixpoint case is discharged by
the hypothesis being impossible, and `cn_Rel` and `cn_Const` need no new
premises, because the hypothesis already carries what they would have had to
record.

**`conv_whnf_neutral_type_inv` gives `whne Σ Γ C` again**, so **O4's `cd_ne`
case is unblocked**: moving `cd_ne` from `A` to a convertible `C` is re-typing
both sides by `type_Cumul` over O3, plus this. Four small `whne` inversions
landed in `Conversion/PCUICNormal.v` to support it (`whne_tConst_instance`,
`whne_tCase_inv`, `whne_tProj_inv`, `whne_tFix_bare`), each a `depelim` whose
fixpoint cases are discharged by a head clash.

---

### 32. `HEAD`, O14 was false as stated, and O4 is blocked at `cd_ne_type`

I went to prove O14 and it does not hold. The corrected statement is in place
and it does discharge what it was for, but the investigation turned up a
tension that is yours to resolve, so both findings are here rather than acted
on.

**O14 as stated was false.** It read "the inferred type of a neutral is below
every type the term has", i.e. principality. But `cn_Rel` takes an arbitrary
typing premise,

```
| cn_Rel : forall n A, typing Σ Γ (tRel n) A -> Σ ;;; Γ ⊢ tRel n ~↑[pb] tRel n ▹ A
```

so the inferred type of a variable is whatever type the derivation chose, not
the principal one. With `Γ = [x : Type0]` the rule infers `Type1` as readily as
`Type0`, and `Type1 ≤ Type0` is false. Making it principal would mean reading
the type off the context again, which is exactly what O12 needed removing. In
logrel-mltt the step is free because types there are unique; PCUIC has
cumulativity and they are not.

**O14 is now `ConvTypeIndependenceStatement`**: a conversion may be re-indexed
at any type both sides have,

```
Σ ;;; Γ ⊢ t ≤S[Conv] u : M -> Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
Σ ;;; Γ ⊢ t ≤S[Conv] u : A
```

This is a statement about the declarative relation alone, it is admissible
rather than derivable (`cumul_Cumul` moves the index only along a conversion
between the two types, and there is none between two arbitrary types of one
term), and **it closes O3's `cd_ne` case in one line**.

**O4 is blocked at `cd_ne_type`, and this is machine-checked.** After section
27 that rule reads `t ~↓[Conv] u ▹ tSort s -> t ≤↓[pb] u : tSort s`, so its
inferred type IS its conclusion type. O4 has to move the conclusion from
`tSort s` to a convertible `tSort s'` with `s ≤ s'`, and
`conv_whnf_neutral_at_sort_inv` (proved) says what is available at a sort type
with two neutral subjects: `cd_Refl`, `cd_ne_type` itself, or proof
irrelevance. `cd_Refl` needs the two terms equal; `cd_ne_type` would need the
comparison at `tSort s'` already, which determinism of the strategy forbids.
So under strict cumulativity of sorts the case cannot be closed.

**The fork, and my reading of it.** The two shapes trade the difficulty between
O3 and O4:

| `cd_ne_type` shape | O3 | O4 |
|---|---|---|
| `ne`, inferred = conclusion (section 27, current) | free | blocked, above |
| typing premises + carried `whne` (section 23) | needs O14 | free |

The argument I gave for the `ne` shape was that it made O3 free for these
rules. **That argument is now weaker than it looked**, because `cd_ne` needs
O14 regardless, and the *same* O14 discharges the typing-premise shape of
`cd_ne_type` and `cd_ne_ind` as well. So paying O14 once buys O3 for all three
neutral rules, and the typing-premise shape additionally unblocks O4.

**The same blockage at `cd_ne_ind`, with one escape.**
`conv_whnf_neutral_at_ind_inv` is also proved, and at an applied inductive type
with two neutral subjects the rules are `cd_Refl`, `cd_ne_ind` itself, proof
irrelevance, and, **only when the inductive is a record**, `cd_eta_record`,
which applies to any two terms. So the record case has a way out that the sort
case does not; for a non-record inductive the situation is exactly the sort
one.

**Scope of the proposed change.** Only `cd_ne_type` and `cd_ne_ind` are at
issue, the neutral rules at a SORT and at an INDUCTIVE type. `cd_ne`, the
neutral rule at a NEUTRAL type, is already in the `ne-ins` shape and would not
move. On the evidence I would put those two back to typing premises with
carried neutrality and pay O14 once, since `cd_ne` needs O14 regardless and the
same O14 discharges all three. But that reverses a deliberate choice, so it is
recorded rather than made.

---

### 33. `HEAD`, O14 is `neTypeEq`, `cn_Rel` keeps its typing premise

**The question.** Nicolas proposed inlining `type_Rel`'s premises into
`cn_Rel`, so that it concludes at `lift0 (S n) decl.(decl_type)` rather than at
a type an arbitrary typing premise supplies, on the ground that "if we want the
neutral infer principal type lemma, we need all `cn_XXX` rules to not rely on
typing premises".

**DECISION: keep `cn_Rel` as it is.** The premise of that reasoning does not
hold, and the reference settles it directly.

**What the reference does.** logrel-mltt's `var-refl`, in
`Definition/Conversion.agda`, is

    var-refl : Γ ⊢ var x ∷ A → x ≡ y → Γ ⊢ var x ~ var y ↑ A

a typing premise, exactly as here. Principality is recovered downstream, and
not from the conversion rules at all: `Definition/Typed/Consequences/NeTypeEq.agda`
proves

    neTypeEq : Neutral t → Γ ⊢ t ∷ A → Γ ⊢ t ∷ B → Γ ⊢ A ≡ B

by induction on the neutral with inversion of TYPING, its variable case being
`varTypeEq`, which reads `nth_error` off the two typing derivations. So
principality of a neutral's type is a property of typing, and the shape of the
`cn_XXX` rules does not have to secure it.

**This is exactly O14.** `Definition/Conversion/Soundness.agda` discharges
`ne-ins` with

    let whnfM , neA , neB = ne~↓! x₁
        X = soundness~↓! x₁
        _ , t∷M , _ = syntacticEqTerm X
        _ , M≡A' = neTypeEq neA t∷M t
    in conv X M≡A'

which is the `cd_ne` case of O3 line for line. Three things follow, all now in
the code:

- O14 splits into `NeTypeEqStatement`, the PCUIC analogue of `neTypeEq`, and
  `ConvTypeIndependenceStatement`, its consequence.
  `ne_type_eq_implies_type_independence` in `PCUICAlgoConvProps.v` derives the
  second from the first in four lines, via `cumulSpec0_typing` and
  `cumul_Cumul`. **Proved.**
- The re-indexing is restricted to a NEUTRAL subject. The unrestricted version
  recorded in section 32 was more than is needed and more than is true of the
  reference.
- Only the LEFT term's two typings are used, so O14's old `u : A` premise is
  gone.

**A correction to what section 32 recorded.** The note at O14 claimed
logrel-mltt gets this step for free because types are unique there. That is
wrong: `neTypeEq` is a real theorem, and its application case needs Pi
injectivity and substitution in a type equality. PCUIC needs the same two,
which are the standing hard lemmas of this branch. O14 is not free there
either, but it is no worse here.

**SPEC CHANGE: `cd_ne` gains `whne Σ Γ t` and `whne Σ Γ u`.** `neTypeEq` needs
neutrality of the subject, and logrel-mltt derives it by `ne~↑!` of
`Definition/Conversion/Whnf.agda`. That extraction fails here at three rules
whose subjects PCUIC does not consider neutral and logrel-mltt does not have:
`cn_Rel` at a let bound variable, which `wh_rel` unfolds; `cn_Const` at a
transparent constant, which `wh_delta` unfolds; and `cn_CoFix`, whose subject
is a value, a cofixpoint being unfolded only when a `tCase` or a `tProj`
demands it. So the neutrality is carried, exactly as `cn_App` already carries
its own for the analogous reason. Recovering the extraction instead would mean
constraining `cn_Rel` and `cn_Const` and moving `cn_CoFix` to the whnf layer;
recorded as an option, not taken.

**Consequences for the section 32 fork: it is closed, in favour of the
simplification.** Reading the type off the context would have made the inferred
type move under context conversion, so O12 could only have been stated
existentially at the two neutral layers, and `cd_ne_type` and `cd_ne_ind`,
which pin the inferred type to the conclusion type, would have stopped being
provable from it. Keeping `cn_Rel`'s typing premise keeps O12 as proved in
`PCUICAlgoConvCtx.v` and keeps those two rules in the `ne` / `ℕ-ins` shape the
reference uses. What section 32 called blocked is O4's neutral case, and that
is now the same obligation as everything else here: inversion.

**Build.** Green, PCUIC and SafeChecker. Every conversion file admit free
except the two standing `Admitted`s of `PCUICAlgoConvSound.v`.

---

### 34. `HEAD`, two pinned type indices refute O4, and both are unpinned

Walking O4's case analysis found two rules whose conclusion type is pinned
syntactically. A pinned index gives the comparison at one type and at no other,
which is exactly what type conversion has to move, so each is a counterexample
to O4. `cd_Sort` had already been unpinned for this reason (section 12); these
two were missed.

**SPEC CHANGE 1: `cd_ne_type` and `cd_ne_ind` leave the inferred type
existential.** This reverses the simplification of section 32 and adopts what
section 32 recommended, on evidence rather than on judgement. The
counterexample, with `Γ = [f : Nat -> Type0, n : Nat]`:

    t = f n                        u = f ((fun x : Nat => x) n)

Both are neutral, `cn_App` compares the arguments at the checking layer, which
reduces the redex away, and the inferred type is `tSort s0`. The pinned rule
gives `t ≤D[Conv] u : tSort s0`. Both terms also have type `tSort s1` for
`s0 < s1`, so O4 demands `t ≤D[Conv] u : tSort s1`, and nothing produces it:
`cd_Refl` needs `t = u`, `cd_PI` needs `tSort s1` irrelevant, `cd_ne` needs
`tSort s1` neutral, and the pinned rule needs the inferred type to BE
`tSort s1`, which it is not, the inferred type being the unique weak head
normal form of the type `cn_App` reads off. The same construction with
`list nat` against `list ((fun x => x) nat)` refutes the pinned `cd_ne_ind`,
where `cd_eta_record` is an escape only at record types.

Why logrel-mltt can pin `ne` and `ℕ-ins` and we cannot: `U≡A-whnf` and `ℕ≡A` of
`Definition/Typed/Consequences/Equality.agda` say a weak head normal form equal
to `U` IS `U`, syntactically, because there is one universe per level and one
inductive type. PCUIC has a lattice of sorts and `cd_Sort` relates
syntactically different ones.

The three neutral rules are now uniform, all in the `ne-ins` shape with typing
premises, carried neutrality of both subjects, and an existential inferred
type, and the single O14 of section 33 discharges all three in O3.

**SPEC CHANGE 2: `cd_Prod` concludes at `tSort S` under a universe bound**
rather than at the pinned `tSort (Sort.sort_of_product s1 s2)`. Two new
premises, `wf_sort Σ (Sort.sort_of_product s1 s2)` and `wf_sort Σ S`, plus
`compare_sort Σ Cumul (Sort.sort_of_product s1 s2) S`, exactly mirroring
`cd_Sort`. O3 closes it the way it closes `cd_Sort`: `cumul_Prod` at the pinned
sort, then `cumul_Cumul` over a `cumul_Sort`. `cumul_Prod` in the specification
stays pinned, and should: the specification has `cumul_Cumul` to re-index, and
the algorithmic system deliberately does not.

**Knock-on.** `conv_whnf_tProd_inv` and `conv_check_tProd_inv` in
`PCUICAlgoConvProps.v` returned `S = Sort.sort_of_product s1 s2` and now return
the bound. `conv_whnf_neutral_at_sort_inv` and `conv_whnf_neutral_at_ind_inv`
were written as evidence that O4 is blocked at the pinned neutral rules; they
now return the inferred type existentially and read as the positive case
analysis O4 performs.

**Build.** Green, PCUIC and SafeChecker, admits unchanged.

---

### 35. `HEAD`, O4 is proved, in `Conversion/PCUICAlgoConvType.v`

**O4 holds**, as `algo_type_conversion`, at the type of
`AlgoTypeConversionStatement`, admit free, under seven named hypotheses and
nothing else. The file is 300 lines.

**Why it is much smaller than logrel-mltt's.** The reference proves the same
thing in `Definition/Conversion/Conversion.agda` from a DECLARATIVE type
equality `Γ ⊢ A ≡ B`, so every case has to recover the shape of `B` from that
equality. That is what `Definition/Typed/Consequences/Equality.agda` is for
(`ℕ≡A`, `U≡A-whnf`, `ne≡A`, `Π≡A`), and the `η-eq` case additionally needs
`injectivity` to split `Π F ▹ G ≡ Π F′ ▹ G′`.

O4 here is stated over the ALGORITHMIC comparison `A ≤A[Cumul] B : tSort S`,
which is already syntax directed: casing on it hands over the shape of both
sides and the comparisons of their components in one step. So none of
`Consequences/Equality.agda` is needed, and **Pi injectivity is not needed
either**: what `injectivity` extracts there, `cd_Prod` simply carries here.
That is the payoff of not stating O4 over the declarative relation, and it is
worth keeping in mind for O5 and O8.

**Shape of the proof.** One lemma, `conv_whnf_type_shape`, does the eleven-way
case analysis once and returns the five ways two types can be related: equal,
both neutral, two sorts under a bound, two products with their components
compared, or two applied inductives. Six rules of `conv_whnf` cannot explain a
comparison whose type index is a sort; four fall to a syntactic clash, one to
`no_sort_at_sProp` and one to `hConstr`. The main result is then the four
judgement mutual induction, with the trivial motive on the two neutral layers,
since those INFER their type and there is nothing for type conversion to move.

**The seven hypotheses.**

1. `relevance_exclusive Σ`, already isolated in `Conversion/PCUICNormal.v`.
2. `no_sort_at_sProp`, already isolated in `Conversion/PCUICSortRelevance.v`: a
   sort is never itself of an irrelevant sort. Without it `cd_PI` could be why
   two TYPES are related, and then the relation between them carries nothing.
3. `hConstr`: a constructor spine is not a type. Same role, for `cd_Construct`
   read as a comparison of two types. OPEN, and it is typing inversion.
4. `hRelUniq`: the relevance of the sort a term inhabits does not depend on
   which typing derivation is used. This moves `cd_PI`'s `is_irrelevant` from
   the old type index to the new one. OPEN.
5. and 6. O3 at its two checking layers, which is where the `cumulSpec0`
   derivations `type_Cumul` consumes come from.
7. `hProjTypes`, the `cd_eta_record` case: moving that rule to a convertible
   inductive type means moving each projection comparison from
   `subst0 (t :: rev args) pd.(proj_type)@[univ]` to the same with `args'` and
   `univ'`, and `cd_Ind` relates `args` to `args'` but says nothing about the
   two substituted projection types. This is congruence of substitution for the
   algorithmic relation, which this branch does not have. OPEN.

`cumul_Sym`'s conclusion is at an arbitrary `pb`, so no separate `Conv` implies
`Cumul` for the specification was needed at `cd_eta_fun`; O3 followed by
`cumul_Sym` gives the context conversion O12 wants directly.

**Build.** Green, PCUIC and SafeChecker. The new file is admit free.

---

### 36. `HEAD`, O5's residual becomes algorithmic, and `red_typed_to_whnf`

**DECISION: `ConvNeSymStatement` returns the ALGORITHMIC comparison of the two
inferred types, not the declarative one.** It read

    ∑ B s, (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s)

and now reads `≤A` in place of `≤S`.

**Why.** logrel-mltt's `sym~↑` returns the declarative `Γ ⊢ A ≡ B`, and pays
for it in `app-cong`: the head's symmetric comparison then infers a type only
declaratively equal to `Π F ▹ G`, so recovering a product needs `Π≡A` of
`Consequences/Equality.agda` and then `injectivity`. `Symmetry.agda` imports
both. With the algorithmic residual, `cn_App` cases on
`tProd na A B ≤A[Conv] C : tSort s` with `conv_check_tProd_inv`, which is
already proved and hands over the shape of `C` and the comparisons of its
domain and codomain in one step. **This is the same move that made O4 free of
Pi injectivity, and it works here for the same reason.**

**What it costs, and why that is now affordable.** The `cn_Rel` and `cn_Const`
cases have to produce a reflexive `A ≤A[Conv] A : tSort s`, and `cc_red` can
only do that by exhibiting the weak head normal form of `A`. That cost is the
reason the statement previously said `≤S`; the note recorded it as pointing at
a lemma `conv_ne_sym_needs_whnf` in `PCUICAlgoConvProps.v`, which does not
exist and never did, so it was an observation rather than a machine-checked
obstruction. It is now paid for outright.

**New: `red_typed_to_whnf`** in `Conversion/PCUICWhnfProgress.v`.
`whred_whnf_or_blocked` there produces a bare `whred` sequence, which is all
progress and termination give on their own; what the algorithmic conversion
consumes is a `red_typed` sequence, since `cc_red` and `cnw_red` want a typing
derivation at every term. The only thing needed to upgrade one to the other is
subject reduction for a SINGLE strategy step, isolated as
`whred1_subject_reduction`, which is O1 restricted to `whred1` and at a fixed
type index. Proved by recursion on the accessibility witness, admit free. O8
has to build `cc_red` derivations anyway, so this is not work spent only on O5.

**Where O5 stands.** The four cases have been walked. `cc_red`, `cd_Refl`, the
three neutral rules, `cd_PI`, `cd_eta_fun`, `cd_Sort`, `cd_Prod`, `cd_Ind`,
`cd_Construct`, `cn_Rel`, `cn_Const`, `cn_Fix`, `cn_CoFix` and `cnw_red` are
mechanical given O3, O4, O6, O12 and `red_typed_to_whnf`. The three neutral
rules are trivial precisely because section 34 made their inferred type
existential; logrel-mltt needs `U≡A-whnf` and `ℕ≡A` at the corresponding `ne`
and `ℕ-ins` cases.

**One structural lemma is missing, and it is the same one three times over.**
`cn_App` must relate `B {0 := a}` to `B' {0 := a'}` from
`Γ ,, vass na A ⊢ B ≤A[Conv] B' : tSort s` and `a ≤A[Conv] a' : A`; `cn_Proj`
and `cn_Case` need the same on their substituted types; and `cd_eta_record`
needs the projection comparison moved from `subst0 (t :: rev args) ...` to
`subst0 (u :: rev args) ...`. This is **congruence of substitution for the
algorithmic relation**, which the branch does not have. It is also exactly
O4's parked `hProjTypes`. Worth proving once, as its own lemma, rather than
assumed four times.

**A second finding, and it is a SPEC gap: `cn_Case` cannot be symmetrized as
it stands.** Rebuilding that rule with the two sides swapped needs its typing
premises for the RIGHT predicate `p'`, namely
`typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps)`, `case_side_conditions` at
`p'` and `case_branch_typing` at `p'`, and the rule carries them only for `p`.
This is exactly the situation design note section 7 records for `cd_Prod`,
which carries the mirror premise `lift_typing typing Σ Γ (j_vass_s na' a' s1)`
precisely so that symmetry can rebuild it, and which `cd_Ind` and
`cd_Construct` also carry. `cn_Case` was left without one.

**PROPOSED, not yet made:** give `cn_Case` the mirror premises, quantifying a
second `indices'` and `predctx'` for `p'`. O3 discharges them by not using
them, as it already does for `cd_Prod`, `cd_Ind` and `cd_Construct`; O12
transports them with the `csc_ccx` and `cbt_ccx` it already has. The one part
that needs care is that symmetry's head comparison arrives via the inversion of
`mkApps (tInd ci p.(puinst)) (p.(pparams) ++ indices) ≤A[Conv] C`, and that
`C`'s spine has to be identified with `p'.(pparams) ++ indices'`, which is a
constraint between the inversion's output and `cumul_predicate`'s components
rather than something the mirror premises give on their own.

Everything else in O5 is mechanical. O5 is therefore blocked on exactly two
things, one lemma and one spec change, both named above.

---

### 37. `HEAD`, `cn_Case` gets its mirror premises, and O5 holds for 16 of 20 rules

**SPEC CHANGE: `cn_Case` now carries the mirror typing premises**, which
section 36 proposed and this section makes. It quantifies a second `indices'`
and `predctx'` and carries `typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps)`,
`case_side_conditions` at `p'` and `case_branch_typing` at `p'`. O3 discharges
them by not using them, exactly as it already does for `cd_Prod`, `cd_Ind` and
`cd_Construct`; O12 transports them with the `csc_ccx` and `cbt_ccx` it already
had.

**O5 is proved for 16 of the 20 rules**, in the new
`Conversion/PCUICAlgoConvSym.v`, admit free. `conv_sym_all` is the four
judgement mutual induction; `conv_check_sym` and `conv_ne_sym` are its
projections at the two statement types.

Proved outright: `cc_red`, `cd_Refl`, the three neutral rules, `cd_PI`,
`cd_eta_fun`, `cd_eta_record`, `cd_Sort`, `cd_Prod`, `cd_Ind`, `cd_Construct`,
`cn_Rel`, `cn_App`, `cn_Proj`, `cnw_red`.

Three things paid off here that were decided earlier:

- The three neutral rules are one line each, because section 34 made their
  inferred type existential. logrel-mltt's `Symmetry.agda` needs `U≡A-whnf`
  and `ℕ≡A` at the corresponding `ne` and `ℕ-ins` cases.
- `cn_App` and `cn_Proj` go through `conv_check_tProd_inv` and a new
  `conv_check_mkApps_tInd_inv`, with **no Pi injectivity anywhere**, where the
  reference imports `Consequences/Injectivity` for exactly this case. That is
  section 36's decision to make the residual comparison algorithmic.
- `cnw_red` normalises the swapped inferred type with `red_typed_to_whnf`, the
  cost that decision incurred, and reads the residual off the comparison the
  induction hypothesis already produced.

**The four parked rules, and what each is waiting for.** Each is stated as
exactly the motive at that head former, so nothing is hidden.

- `cn_Const`: a UNIVERSE INSTANCE congruence for the algorithmic relation.
  `Typing/PCUICUnivInstanceCongr.v` has it for the specification only.
- `cn_Fix` and `cn_CoFix`: their mirror premises are already there and
  `All2_nth_error` gives the swapped declaration and the residual `dtype`
  comparison straight off `cumul_mfixpoint`. What is missing is the BODY
  comparison, stated in `Γ ,,, fix_context mfix` at
  `lift0 #|fix_context mfix| d.(dtype)` and needed in `Γ ,,, fix_context mfix'`
  at `lift0 #|fix_context mfix'| d'.(dtype)`. That is **WEAKENING for the
  algorithmic relation**, a second structural lemma the branch does not have,
  in the same family as the substitution congruence.
- `cn_Case`: the last constraint, between the scrutinee's inverted spine and
  `cumul_predicate`'s components.

**So the structural gap is now two lemmas, not one:** congruence of
substitution (section 36, needed four times) and weakening, both for the
algorithmic relation. Everything else parked in O4 and O5 is a consequence of
those two plus the universe instance congruence.

---

### 38. `HEAD`, the true axiom surface, by `Print Assumptions`

Measured rather than asserted. Beyond Rocq's own primitive axioms (`Int63`,
`Float`, `PrimString`) and the two standing guard axioms
(`PCUICCumulativitySpec.guard_checking`,
`PCUICGuardCondition.guard_checking_correct`), here is what each result of the
conversion development actually rests on:

| result | project axioms |
| --- | --- |
| O12 `conv_ctx_change` | none |
| O6 `conv_implies_cumul` | none |
| O11 `whnf_or_step` | none |
| O2 `O2_whred1_cumulSpec` | `whred1_cumulSpec` |
| O10 `O10_eta_record_pairwise` | `record_eta_spine` |
| O14 `ne_type_eq_implies_type_independence` | `cumulSpec0_typing` |
| O4 `algo_type_conversion` | `cumulSpec0_typing` |
| O5 `conv_check_sym` | `cumulSpec0_typing` |

**So the entire conversion development turns on exactly three `Admitted`s**,
and nothing else: `cumulSpec0_typing` in `PCUICCumulTyping.v`, and
`whred1_cumulSpec` and `record_eta_spine` in `Conversion/PCUICAlgoConvSound.v`.
Every other obligation is an explicit `Context` hypothesis, visible in the type
of the theorem that uses it, rather than an axiom hiding behind a `Qed`.

Two things worth noting. O12, O6 and O11 are closed outright, which is stronger
than the score card elsewhere in this file suggests. And the parked obligations
of TO_REVIEW.md section 7, `PCUICRenameTyp.cumul_iota_irrel_rename` and
`PCUICInstTyp.cumul_iota_irrel_inst`, are NOT reached by any of these, so they
do not currently cost the conversion development anything.

---

### 39. `HEAD`, `cumulSpec0_typing` is proved: 58 of 58

**All 15 remaining `admit.`s in `PCUICCumulTyping.v` are gone and
`cumulSpec0_typing` ends in `Qed.`** `Print Assumptions` on it now lists only
the two guard axioms and the standard library's primitives. Section 38's table
therefore improves: O4 (`algo_type_conversion`) and O5 (`conv_check_sym`) also
now rest on nothing but the guard axioms, and **only two project `Admitted`s
remain in the whole development**, `whred1_cumulSpec` (O2) and
`record_eta_spine` (O10), both in `Conversion/PCUICAlgoConvSound.v`.

**Four halves were closed outright** from metatheory already on the branch:
10-right and 12-right are `cumul_Lambda_right_validity` and
`cumul_LetIn_right_validity`, which `PCUICValidity.v` already stated and proved
with exactly these rules' premises; 17-left is `type_App` over
`type_Prod`/`type_Lambda`; 18-left is `type_LetIn` retyped through
`cumul_zeta`, with `substitution_let` for the `type_Cumul` premise. The old
diagnosis for case 12 listed `wf_sort Σ s2` as a second missing ingredient; it
is not, `typing_wf_sort` supplies it from the sorting validity produces.

**The other eleven are reduced to named fields of one record**,
`cumul_typing_gaps Σ`, now an argument of the lemma, in the house style of
`PCUICValidity.validity_global`. The fields are `validity_global`; subject
reduction for `red1` (which alone closes 20, 22, 23, 24 and 26 on the right);
a substitution congruence for `cumulSpec0` at `subst0` and at a projection
type (9-right and 14-right); and the right halves of `cumul_Ind`,
`cumul_Construct` and `cumul_Case`, each stated with exactly its rule's
premises.

**A correction to an earlier diagnosis.** Case 26 (`cumul_proj`) was recorded
as needing inversion onto the constructor spine as well as subject reduction.
That is wrong: the rule's premises are `red_proj`'s verbatim, so subject
reduction alone does it. The same holds for 20, 22, 23 and 24.

**OPEN, and it is a spec question.** After the section 4 repair, the only thing
separating `cumul_iota_irrel` from `PCUICReduction.red_iota_irrel` is that the
specification rule carries its type comparison at the `pb` of its conclusion
while `red1` carries it at `Conv`. That gap is isolated as its own field rather
than folded into subject reduction, because at `Cumul` the branch type is only
a supertype and the two are not obviously interchangeable. Worth Nicolas's eye.

---

### 40. `HEAD`, O2 and O10 are proved, and `wh_iota` is repaired

**`whred1_cumulSpec` (O2) and `record_eta_spine` (O10) both end in `Qed.`**
`Conversion/PCUICAlgoConvSound.v` has no `Admitted` and no `admit` left, and
**neither does anything else in the conversion development.** `Print
Assumptions` on `O2_whred1_cumulSpec`, `O3_algo_impl_spec`,
`O10_eta_record_pairwise`, `algo_type_conversion` and `conv_check_sym` now
lists only the two guard axioms and the standard library's primitives.

O2 went through the way the note prescribed, by induction on the TYPING
derivation with the `whred1` step as a side hypothesis. Since `Σ` is an index
of that eliminator the work is done in `whred1_cumulSpec_gen`, stated with `Σ`
universally quantified. It rests on three named hypotheses: `validity_global`
for `wh_zeta` as predicted, `beta_obligation` for `wh_beta`, and the relevance
one below. Everything else went through unassisted, including `wh_case`, which
needed reflexive `cumul_predicate` and `cumul_branches` built out of the
`type_Case` premises.

O10 was split into its two genuine halves, `ind_spine_inversion` (which is
`typing_spine` of `PCUICSpine.v`, not in the build) and `record_eta_typing`
(`PCUICInductives.v`, likewise). The split is real: neither half is
`record_eta_spine`, and the first also supplies the parameter half of
`cumul_Construct`'s spine.

**SPEC CHANGE: `wh_iota` pins its typing and relevance premises.** It carried
`typing Σ Γ (mkApps (tConstruct ..) args) T` and `is_relevant .. T` for a type
`T` of its own choosing, while `cumul_iota_rel` asks for the type the scrutinee
has in `type_Case`, namely `mkApps (tInd ci p.(puinst)) (p.(pparams) ++ indices)`.
Bridging two arbitrary types of one term is uniqueness of types. Unlike
`cumul_fix` (section 28), the premise cannot simply be moved, since the type in
question is the one the rule concludes at. So `wh_iota` now pins both premises
to that shape, mirroring `cumul_iota_rel`, which is the standing rule for
repairs here. Nothing is lost: in a well typed `tCase` the scrutinee has
exactly that type, by `type_Case`. The whole build went green on the rule
change alone.

What remains after the repair is much narrower and is now stated as
`relevance_indices_independent`: the rule chooses its own `indices` and the
`type_Case` premise has its own, so the two types differ at most in the index
arguments of ONE inductive application. That is injectivity of an applied
inductive type restricted to what relevance can see, not uniqueness of types.

---

### 41. `HEAD`, O4's two typing side conditions, reduced but not closed

New file `Conversion/PCUICTypeShape.v`, admit free. **Neither of O4's two
typing side conditions is proved outright**, and that should be said plainly;
both are reduced, the first much further than the second.

**A constructor spine is not a type** (`hConstr`). The typing side is complete
and unconditional: `typing_ctor_spine_type` inducts over the 14 typing rules,
refutes 11 syntactically, and shows the 3 survivors (`type_Construct`,
`type_App`, `type_Cumul`) are exactly the constructors of a new inductive
closure `ctor_spine_type`. `no_constructor_at_sort_from` then has exactly
`hConstr`'s type from one hypothesis, `no_ctor_spine_type_at_sort`.

Proved outright underneath that: `type_of_constructor` is a telescope over an
inductive spine, that shape is never a sort, and it survives instantiating a
head `tProd`. `nth_error_inds` and `subst_inds_concl_head` had to be reproved,
since `PCUICInductives.v` is not in the build.

**A finding worth keeping:** `ind_arity` is NOT stable under `cumulSpec0`,
because `cumul_beta` read backwards through `cumul_Sym` puts a beta redex on
the other side. So the invariant has to be taken up to the `Chain` of
`PCUICSortRelevance.v`, and the residue is two hypotheses about `ind_arity_upto`,
whose empty-chain instances are the lemmas just proved. The second of them is a
form of `tProd` injectivity, which is the level section 8 of that file already
identifies.

**Relevance of the inhabited sort** (`hRelUniq`) reduces much less, to
`sort_types_join` (principality for sort types, up to chains) and
`chain_sorts_unique`. `sort_types_join` is proved only for `tSort` and `tRel`,
the two subjects whose rule leaves no choice; at `tLambda`, `tApp`, `tCase` and
`tProj` the two derivations end in the same rule but choose different types in
the premises, and relating those is the `isTermRel` development that recent
MetaCoq has and this base does not.

**Two consolidations.** `chain_sorts_unique` is not a new assumption: it
implies `no_sort_at_sProp`, so O4's `hSort` and `hRelUniq` collapse into one.
And `relevance_exclusive` of `PCUICNormal.v` turns out not to help here at all,
being vacuous when both types are sorts, since a sort is never irrelevant.

---

### 42. `HEAD`, weakening is free, and substitution is NOT a structural gap

Two new files, `Conversion/PCUICAlgoConvRename.v` (1161 lines) and
`Conversion/PCUICAlgoConvSubst.v` (394 lines), both admit free. **This section
corrects sections 36 and 37**, which called congruence of substitution for the
algorithmic relation a structural gap on a par with weakening. It is not.

**Weakening is proved OUTRIGHT**, over `wf Σ`, resting on no open statement.
`weakening_conv_check` and its three siblings, plus the four `lift0`
corollaries, follow from a twenty-case renaming lemma for the four judgements.
That it is unconditional matters for its client: O5 is an ingredient of O8, so
a weakening lemma resting on O8 would be circular inside the symmetry proof.

Renaming works where substitution does not, because a renaming sends a variable
to a variable and so preserves head formers. `urenaming` alone was not enough,
since its body condition is one sided (`Syntax/PCUICRenameDef.v` says outright
that a renaming may instantiate an assumption with a well typed body), so
`ren_bodies_eq Γ Δ f := forall i, body_shape Δ (f i) = body_shape Γ i` is added
and bundled with the renaming as `ren_change`. `whne_rename`, `whnf_rename`,
`whred1_rename` and `red_typed_rename` come first, all unconditional.

**Substitution is a different animal, and the correction is this: it is a
consequence of O8, not an independent gap.** Two reasons, both with a
counterexample.

1. **Weak head normal forms are not stable under substitution.** With
   `Γ' = [f : nat -> nat]`, the term `tApp (tRel 0) a` is a `whne`, hence a
   `whnf`; substituting a lambda for `f` makes it a beta redex, neither. So
   every rule carrying a normal-form premise (`cc_red`, `cnw_red`, `cd_ne`,
   `cd_ne_type`, `cd_ne_ind`, `cd_eta_fun`, `cd_eta_record`, `cn_App`) is
   unreplayable.
2. **The neutral layers are not even stable as STATEMENTS.** The same term is
   a counterexample: no rule of `conv_ne` has a beta redex as its subject, so
   there is no derivation to produce. The substitution lemma can only land in
   `conv_check`.

What is stable is the reduction data: a `whred1` step survives instantiation,
degenerating to zero steps in exactly `usubst`'s let-expanding disjunct. Only
the normal-form side breaks. Rebuilding a `cc_red` for terms whose normal forms
are not the source's, out of a declarative comparison, IS O8. logrel-mltt has
no substitution lemma for `_⊢_[conv↑]_∷_` either, and gets these facts from its
fundamental theorem.

**Proved unconditionally, on the declarative side**, and this is where the four
clients' side conditions actually live: `cumulSpec0_subst0_sort` and
`cumulSpec0_subst0`. No induction is needed: `substitution_cumulSpec0` moves
the same substitution on both sides, and `cumul_beta` with `cumul_App` moves
the substituted term alone through `tApp (tLambda na A B') a`.

**Proved conditionally, on the algorithmic side**, under O3 and O8, the latter
restricted at three of the four to comparisons of two TYPES (`hO8Ty`), which is
all the clients need since what they move is a type index:
`substitution_conv_check`, `substitution_conv_check_0`,
`conv_check_subst0_sort`, `conv_check_subst0`.

**A design consequence worth weighing.** Section 36 made O5's residual
comparison algorithmic to keep Pi injectivity out of `cn_App`. The price, now
visible, is that building that residual needs O8 restricted to types. The
declarative residual logrel-mltt uses has the opposite profile: building it is
free (the two lemmas above), and using it at `cn_App` costs Pi injectivity. So
the choice is Pi injectivity against O8-for-types, not against nothing. Left as
recorded rather than reversed, since O5 is currently proved at 16 of 20 rules
with the algorithmic residual and reversing it would reopen those.

### 43. `HEAD`, `cumul_iota_irrel` compares at `Conv`

**DECISION, and it resolves the open question of section 39.** The rule is a
REDUCTION rule: it says the match reduces to its single branch, and the premise
is the side condition that the return type and the branch type agree, not a
place where cumulativity is being used. It now carries that premise at `Conv`
rather than at the `pb` of its conclusion.

With both at `Conv`, `cumul_iota_irrel`'s premises coincide verbatim with
`PCUICReduction.red_iota_irrel`'s, so case 21 of `cumulSpec0_typing` closes
from that rule plus subject reduction alone. **The `(G3)` field of
`cumul_typing_gaps` is deleted**: the record is down from eight fields to seven.

Threaded through the three induction principles of `PCUICCumulativitySpec.v`,
`PCUICCumulSize.v`, and the `iota_irrel` helpers of `Typing/PCUICRenameTyp.v`,
`Typing/PCUICInstTyp.v` and `Typing/PCUICUnivSubstitutionTyp.v`.

---

### 44. `HEAD`, validity: three of the five global-head cases proved outright

`PCUICValidity.v` parked five cases behind `validity_global`, exactly the rules
whose conclusion type is read off a global declaration. Four new files close or
reduce them, and `PCUICValidityFull.v` assembles the result.

**The assembly.** `validity_global_of` discharges `validity_global` from the
five, by the induction `no_global_head_no_decls` already uses: on the typing
derivation with `head_global` as a side condition, so every rule with a non
global head former falls to `discriminate`. `type_Cumul` does not recurse, its
conclusion type being typed at a sort by its own premise. `validity_full` is
then `validity_mod` applied to it, and `validity_env_full` is upstream's
`env_prop` statement, whose global-environment component comes from
`on_global_env_impl` with validity for the term half and `typing_wf_sort` for
the sort half.

**Proved outright, no residual hypotheses at all:**

- `validity_Const` and `validity_Ind` (`PCUICValidityDecl.v`). The first is the
  `declared_constant_type_typing` chain repackaged as an `isType`; the second
  is the same chain with `onArity` of `on_ind_body` supplying the arity's sort
  in the empty context.
- `validity_Construct` (`PCUICValidityCtor.v`). This one had to supply two
  pieces of files not in the build: `subslet_inds` (upstream `PCUICArities.v`)
  and `instantiate_minductive` (upstream `PCUICContexts.v`). The `subslet`
  proof is shorter than upstream's, since it reads each `tInd`'s typing off
  `type_Ind` over the declaration rather than off `on_declared_minductive`, so
  it consumes no `on_inductive` data.

**Reduced, not proved:**

- `validity_Proj` (`PCUICValidityProj.v`) rests on two facts: upstream's
  `declared_projection_type` verbatim, and upstream's `isType_mkApps_Ind_inv`
  in the one form used, rephrased over the typing of the scrutinee since the
  rule carries no `isType` for it. Proved along the way, and NOT assumed:
  `projection_subslet` (which upstream imports from `PCUICInductives.v`),
  derived here from the fact that a smashed context has no let-in, plus the
  universe-instantiation, weakening and substitution layers.
- `validity_Case` (`PCUICValidityCase.v`) rests on ONE fact: the passage from
  the rule's `ctx_inst` premise to a `spine_subst` for the case predicate
  context. Everything above it is proved, and it collapses further than
  upstream's because `type_Case`'s telescope codomain is a SORT: no
  cumulativity step is needed at the end of the spine, so `typing_spine`,
  `wf_arity_spine_typing_spine`, `typing_spine_strengthen` and the whole
  `ws_cumul_pb` layer disappear. What survives is `type_it_mkProd_or_LetIn_sort`,
  `type_it_mkLambda_or_LetIn`, `arity_spine`, `spine_subst` and
  `arity_spine_it_mkProd_or_LetIn_sort`. Note `arity_spine` needed a sort
  witness in each binder case that upstream does not, because this branch's
  `type_App` carries the premise `Σ ;;; Γ |- tProd na A B : tSort s` and
  upstream obtains it from validity, which is what is being proved.

**So validity holds under three named hypotheses**, all about inductive
declarations, where before it held under one opaque `validity_global`. None of
`PCUICArities.v`, `PCUICSpine.v` or `PCUICInductives.v` was added to the build.

**A correction.** `PCUICValidity.v`'s header says `Typing/PCUICUnivSubstitutionTyp.v`
was deleted on this branch. It was not; it is in the build, just after
`PCUICValidity.v`. That is why the four new files sit where they do, and why
the universe-instantiation layer could be proved rather than assumed.

**Not discharged by this work:** `ind_spine_inversion` of
`Conversion/PCUICAlgoConvSound.v`. Its comment calls it `typing_spine` from
`PCUICSpine.v`, which names the right source file, but it is the INVERSION
half (invert a typing at an inductive application), whereas what is proved here
builds a typing from a spine.

### 45. `HEAD`, subject reduction was overkill: six narrow fields instead

`cumul_typing_gaps` had a field `gaps_subject_reduction`, subject reduction for
one step of `red1`, used to close six right halves. That is far more than any
of them needs: `red1` also has beta, zeta, delta, eta and every congruence, and
none of those arises. **Replaced by one field per rule**, each asking only that
THIS rule's right-hand side has the type its left-hand side has, under exactly
THIS rule's own premises:

| field | rule | what it asks |
| --- | --- | --- |
| `gaps_iota_rhs` | 20 `cumul_iota_rel` | the substituted branch body, at the case's own type |
| `gaps_iota_irrel_rhs` | 21 `cumul_iota_irrel` | the same at an irrelevant type |
| `gaps_fix_rhs` | 22 `cumul_fix` | fix unfolding, keeping all the guard premises |
| `gaps_cofix_case_rhs` | 23 `cumul_cofix_case` | cofix unfolding under a case |
| `gaps_cofix_proj_rhs` | 24 `cumul_cofix_proj` | cofix unfolding under a projection |
| `gaps_proj_rhs` | 26 `cumul_proj` | the projected argument, at the projection's type |

Two things this makes visible that the single field hid. **No conversion step is
involved in any of them**: the type index is literally the same on both sides,
so `cumul_Cumul` is of no use and the whole content is the retyping. And the
six are not the same kind of obligation: five are substitution and spine facts,
while `gaps_proj_rhs` alone is an INVERSION, since the argument's type has to be
read off the constructor spine.

Note also that `cumul_rel` (case 19) never needed this at all: its right half is
closed outright by local weakening, from `All_local_env_nth_error_weaken`.

The record is at eight fields again, but they are six narrow ones plus
validity and the substitution congruences, rather than one theorem standing in
for six unrelated facts.

---

### 46. `HEAD`, the validity residue, bundled, and its clients rewired

Three of validity's five global-head cases are proved (section 44), so the
places that assumed validity WHOLESALE were assuming more than is still open.
`validity_gaps Σ` in `PCUICValidityFull.v` bundles what is actually left:
`vg_case_spine`, `vg_proj_type` and `vg_ind_params`. **Every one is a statement
about INDUCTIVE DECLARATIONS**; nothing about conversion, reduction or the
algorithmic judgements survives in it. `validity_global_of_gaps`,
`validity_of_gaps` and `validity_sort_of_gaps` are the three shapes clients
want.

Rewired accordingly: `Conversion/PCUICAlgoConvSound.v` assumed
`validity_global Σ` for its `wh_zeta` case and now assumes `validity_gaps Σ`;
`Conversion/PCUICAlgoConvSym.v` assumed validity in sort form for `cn_Rel` and
now derives it from the same bundle. So O2, O3, O10 and O5 all now name the
same three inductive facts rather than an opaque validity hypothesis, which is
what makes the shared dependency visible.

### 47. `HEAD`, the spine keystone, record eta, and a convergence

Two of the five Phase 1 files are in, `PCUICIndSpine.v` and
`PCUICRecordEta.v`, both admit free and both adding no axiom.

**`ind_spine_inversion` is fully proved**, resting on nothing but
`validity_global` (which is now the bundle of section 46). That discharges
O10's `hIndSpine` in `Conversion/PCUICAlgoConvSound.v`. The device is
`typing_ind_app_type`: only `type_Ind`, `type_App` and `type_Cumul` can
conclude at a subject `mkApps (tInd ind u) args`, so one family reads that off
any derivation, keeping the spine and all three `type_App` premises. Same trick
as section 2 of `Conversion/PCUICTypeShape.v`.

Also proved outright, with nothing about inductives entering:
`arity_spine_subslet`, which is upstream's `ctx_inst_spine_subst` plus
`spine_subst_smash` collapsed into ONE induction on the telescope, over
`smash_context_app_def` and `smash_context_app_ass`.

`ind_params_subslet` (validity's `hIndParams`) follows, modulo one further
statement, `arity_spine_chain_app`.

**`record_eta_typing_of` discharges O10's other half**, `hRecordEta`, modulo
four named facts, two of which are `validity_global` and `ind_spine_inversion`
itself. It proves `prod_telescope`, a structural relation with a zeta
unfolding constructor so it follows an `it_mkProd_or_LetIn` over a parameter
context with let-ins, and `type_projections`. Two deliberate departures from
upstream's `typing_spine`: the argument typings live OUTSIDE the relation,
which is what let the projection half be proved rather than assumed, and there
is no cumulativity step, so the target is a function of the type and the
argument list.

**The O4 constructor-shape residue shrank rather than moved.** Section 41 left
two hypotheses about `ind_arity_upto`; they are replaced by ONE weaker
hypothesis, `arity_reach_not_sort`, with `arity_reach_not_sort_of` proving that
the old pair implies the new one, so the assumption is demonstrably weakened.
`ind_arity_upto` closes the telescopes under conversion chains only, so the
`type_App` move had to be done from outside by taking a `tProd` apart, which is
where injectivity entered; `arity_reach` closes them under BOTH moves the rules
make, so the three constructors of `ctor_spine_type` map one to one onto its
three and nothing is left to invert.

**The convergence worth recording.** `arity_spine_chain_app` (the spine file's
only new residue) and `ind_arity_upto_tProd_inv` (which the constructor-shape
work has now eliminated) are the SAME underlying fact: injectivity of `tProd`
for the typed conversion, carried over the `Chain` of
`Conversion/PCUICSortRelevance.v` because a syntactic invariant does not
survive `cumul_beta` read backwards. It is also what section 42 predicted would
be unavoidable at transitivity. So Pi injectivity is now isolated in one place
under one name, rather than appearing three times in different disguises.

**A structural note for whoever assembles this.** Both new files reference
their clients' statements verbatim by importing them (`PCUICIndSpine.v` and
`PCUICRecordEta.v` both import `Conversion/PCUICAlgoConvSound.v`), so the
discharges cannot be wired INSIDE the client; they belong in a file above it,
the way `PCUICValidityFull.v` assembles validity. Nothing is lost, but the
assembly point has to be built.

### 48. `HEAD`, the three iota and projection retypings, and a defect in my own field

`PCUICIotaTyping.v` discharges all three of `gaps_iota_rhs`, `gaps_proj_rhs`
and `gaps_iota_irrel_rhs`, each at the record field's statement VERBATIM,
checked by unifying the two types in a scratch file rather than by eye.

Proved, not assumed: the whole iota substitution layer.
`case_branch_context_eq` shows the branch context `case_branch_typing` uses and
the one `iota_red` expands lets in are EQUAL; `mk_ctx_subst` supplies the
`context_subst` from the arity equation alone; `context_subst_subst_expand_lets`
bridges `subst0 s t` and `subst0 (rev args) (expand_lets Δ t)`. Also
`inversion_Proj` and `inversion_Case`, full inversions of the two subjects,
returning the passage to the ambient type as a RETYPING FUNCTION rather than a
`cumulSpec0` derivation, which is what the clients want and which removes any
need for a reflexivity lemma for typed conversion.

The residues are `branch_spine_subst_stmt` (upstream's `Construct_Ind_ind_eq`),
`proj_arg_typing_stmt` (the same composed with `declared_projection_type` and
`projection_subslet`), and `iota_irrel_rhs_stmt`.

**A defect in how I stated `gaps_iota_irrel_rhs`, worth fixing.** That field is
phrased with strictly WEAKER premises than `cumul_iota_irrel` itself: the rule
carries `declared_inductive` and `case_branch_typing`, and my field replaced
all of them by the single typing of the left-hand side. Inverting that typing
returns `type_Case`'s premises, but for the `mdecl'` and `idecl'` that
derivation used, and nothing in the field identifies those with the field's own
`mdecl` and `idecl`: they occur in the field only inside `ptm` and `cbty`, and
a typing's type index pins neither, since `type_Cumul` can change it. That is
the whole reason component (i) of `iota_irrel_rhs_stmt` exists, and it is an
artefact of my phrasing, not content.

**ACTION, not yet taken:** restate `gaps_iota_irrel_rhs` carrying the rule's own
premises, as `gaps_iota_rhs` already does. Component (i) then disappears.
Component (ii) is the left half of `cumulSpec0_typing` applied to the field's
own conversion premise, so it is an induction hypothesis at the call site and
should be passed in there rather than assumed. Component (iii) is the genuine
content. Not done here because the discharging lemma matches the current
statement verbatim and changing the field means adapting that proof.

### 49. `HEAD`, the case predicate spine is proved, and `cumul_Ind` is UNSOUND

**`case_predicate_spine_subst` is fully proved**, in `PCUICCasePredicate.v`,
with no residual hypothesis at all. That was the single residue of validity at
`type_Case`. It is shorter than upstream's route because `PCUICValidityCase.v`
already turns a `spine_subst` on the UNSMASHED predicate context into the arity
spine it needs, so `spine_subst_smash` and `arity_spine_case_predicate` are not
needed. Binder names are handled by proving that `ctx_inst`, `context_subst`
and `to_extended_list` ignore them, rather than by transporting `wf_local`
along alpha, which would have needed `typing_alpha` and so something downstream
of renaming.

Wired in `PCUICValidityFull.v` as `validity_gaps_of_proj`, so **the validity
residue is now TWO facts, both about projections**, where section 46 had three.
It could not be wired inside `PCUICValidityCase.v`, which defines `spine_subst`
and is therefore imported by the file that proves the lemma.

### `cumul_Ind` and `cumul_Construct` are unsound, and this is the important part

Both rules index their conclusion at a type `A` pinned by typing the LEFT side
only. That is sound only if both sides live in the same type, which inductive
CUMULATIVITY does not give. Take a parameterless polymorphic `I` with arity
`tSort Type@{a}` and `ind_variance = Some [Covariant]`, and levels `u < v`.

- `cumul_Ind` at `Cumul` with `args = args' = []`: the arity's context has no
  assumptions, so `global_variance_gen` passes its `napp` test at 0 and answers
  `Variance [Covariant]`, which at `Cumul` is `leq_universe`; hence
  `cumul_Ind_univ Σ Cumul I 0 [u] [v]` holds. With `A` read off the left as
  `tSort Type@{u}`, the rule relates `tInd I [u]` to `tInd I [v]` at
  `tSort Type@{u}`, and `tInd I [v]` does not have that type.
- `cumul_Construct` with a nullary constructor: `global_variance_gen` answers
  `AllIrrelevant` for a fully applied constructor, so `u'` is unconstrained
  beyond being declared, while the conclusion is at `A = tInd I [u]` and the
  right side is typed at `tInd I [u']`.

This is the (S1)/(S2) family, and the `consistent_instance_ext ... u'` premise
those repairs added does NOT reach it: that makes `u'`'s levels declared, not
the two sorts comparable. Note also that nothing in `on_inductive` constrains
`ind_variance` on this branch, so `Irrelevant` is available too.

**Status: paper argument, not machine checked.** Building a well formed
environment with a cumulative inductive is a development of its own. What IS
machine checked is that `gaps_Ind_right` and `gaps_Construct_right` reduce to
exactly two spine hypotheses, and the counterexample instantiates those
directly, so the reduction is faithful rather than lossy.

**PROPOSED REPAIR, attempted and then withdrawn.** Give both rules the MIRROR
typing premise, `typing Σ Γ (mkApps (tInd i u') args') A`, which is exactly what
the algorithmic `cd_Ind` and `cd_Construct` have carried all along; the
specification is the one out of step. I carried this through the rule, the three
induction principles, the size measure and five of the transport lemmas, and
then withdrew it, because `Typing/PCUICUnivInstanceCongr.v` proves that
`type_Ind` and `type_Construct` at two instances are related by these very
rules, at `A = ind_type@[ui@[u]]` while the right side is typed at
`ind_type@[ui@[u']]`. So that file either needs a genuine sub-lemma relating the
two instantiated arities, or it is itself resting on the defect. **That is the
question to settle before repairing**, and it is a spec decision, so it is
recorded rather than taken. The alternative repair is to index the conclusion at
a sort typing both sides.

### 50. `HEAD`, DECISION: inductive cumulativity is ruled out

**Nicolas's decision, and it supersedes the two repairs section 49 proposed:**

> I think it is safer to rule out inductive cumulativity for the moment, this
> part is already out of the spec of Lean and is only available in Rocq

So neither repair is taken. Instead the four rules that compared universe
instances through the DECLARATION'S VARIANCE now compare them POSITIONWISE at
`Conv`, exactly as `cumul_Const` and `cn_Const` already do:

    cmp_universe_instance (compare_universe Σ Conv) u u'

in place of `cumul_Ind_univ` / `cumul_Construct_univ`, which are
`cmp_global_instance`. The four are `cumul_Ind` and `cumul_Construct` in
`PCUICCumulativitySpec.v`, and `cd_Ind` and `cd_Construct` in
`Conversion/PCUICAlgoConv.v`. Both relations change together, or the
specification and the algorithmic relation stop coinciding.

This removes the section 49 unsoundness at its root rather than patching around
it: with the instances equal up to universe equality, the two sides of the rule
inhabit the same type and reading the conclusion's type off the left is
legitimate again. It also closes the question section 49 left open about
`Typing/PCUICUnivInstanceCongr.v`, since that file's `type_Ind` and
`type_Construct` cases now go through `subst_equal_inst_inst`, which is what
its `type_Const` case already used.

**Worth generalising, and recorded as a standing scope note:** MetaLean targets
LEAN's type theory, so a PCUIC feature that Lean does not have is a candidate
for deletion rather than support. Before investing in repairing an expensive or
unsound rule, check whether Lean has the feature at all.

The refactor itself is mechanical but wide (four rules, three induction
principles, the size measure, five transport lemmas, and the intro patterns of
every client), and is being carried out on its own branch. A payoff to check
when it lands: with the instances now equal, `gaps_Ind_right` and
`gaps_Construct_right` of `cumul_typing_gaps` may become provable outright, in
which case both fields disappear.

### 51. `HEAD`, TWO OF MY OWN PARKED HYPOTHESES WERE WRONG

Both findings are about how obligations were PARKED in this development, not
about the mathematics, and both invalidate something recorded earlier as done.

#### (a) `hNoBlock` is FALSE, so O5 currently rests on a false hypothesis

O5 (`Conversion/PCUICAlgoConvSym.v`) assumes

    hNoBlock : forall Γ t A, Σ ;;; Γ |- t : A -> whblocked Σ Γ t -> False

**That is refutable, and the refutation is machine checked.**
`Conversion/PCUICNoBlock.v` derives from `hNoBlock` ALONE three theorems,
`no_block_refutes_iota`, `no_block_refutes_proj` and `no_block_refutes_cofix`,
saying that no well typed `tCase` on a constructor spine exists, and likewise
for `tProj` and for a cofixpoint spine. So `hNoBlock` cannot hold for any
environment declaring an inductive with a constructor.

The cause: `whblocked` is purely SYNTACTIC and carries no premise saying the
term does not step, so `whb_case`, `whb_proj` and `whb_fix` hold at genuine
redexes. `tCase ci p (mkApps (tConstruct ..) args) brs` is blocked whatever its
typing, a constructor application being a `whnf` and not a `whne`.

**Consequence: everything O5 concludes is currently vacuous.** That has to be
said plainly. What the clients actually need, and what is true, is that a well
typed blocked term STEPS, which is `whblocked_typed` in the new file.

**And a second, sharper correction.** Even "a well typed blocked term steps" is
false at one shape: `wh_iota` asks for a RELEVANT scrutinee type
(`red_iota_irrel` is deliberately not a strategy step), so a well typed `tCase`
or `tProj` on a constructor of IRRELEVANT type neither steps nor is a `whnf`,
since `whne` has no constructor for it. This is exactly the shape
`whne_tFix_irrel` was added for at the fixpoint (section 28), and `whne` is
missing the other two members of that family.

**ACTION: add two constructors to `whne` in `Conversion/PCUICNormal.v`**, for
`tCase` and `tProj` on a constructor spine of irrelevant type, mirroring
`whne_tFix_irrel`. `PCUICNoBlock.v` proves `ib_fix_whne`, that the fixpoint
leaf of its `irrel_block` IS already neutral, so those two are precisely what
is missing. With them, `red_typed_to_whnf_irrel` in that file becomes
`whnf_of` verbatim and `hNoBlock` can be dropped rather than assumed.

Also worth recording: the header of `Conversion/PCUICWhnfProgress.v` claims
`whb_app` falls to inversion of `type_App`. It does not; it reduces to "a sort
or a product is not a function", which is inversion of the typed conversion.

#### (b) `hFixSym` and `hCoFixSym` were parked in a form that discards the IH

Section 37 parked four O5 rules "each stated as exactly the motive at that head
former". For `cn_Fix` and `cn_CoFix` that phrasing throws away the induction
hypothesis: `conv_sym_all` applies the parked hypothesis to a REBUILT `cn_Fix`
and drops `IHcm`, so the swapped `cumul_mfixpoint` has to symmetrise the
`dtype` and `dbody` comparisons with nothing to symmetrise them from.
**Discharging the hypothesis at its stated type therefore proves symmetry from
symmetry and buys nothing.**

`Conversion/PCUICAlgoConvSymFix.v` confines that to two thin wrappers and
provides the usable form: `cn_Fix_sym` and `cn_CoFix_sym` take the rule's
premises plus a `fix_swap_data` record and assume NO symmetry, resting only on
`wfΣ`, the validity bundle, O3 and O4. **The correct rewire is to delete the
two parked hypotheses, keep the cases inside the induction, and close them with
those, building `fix_swap_data` from `hcm` and `IHcm`.**

Genuinely proved there, and reusable: `cumul_ctx_fix_context` builds the
`cumul_ctx` between two fixpoint contexts from the `All2` of `dtype`
comparisons, and `conv_check_move_body` does the two transports in order, O12
for the context and O4 against `weakening_conv_check_0` for the type.

#### The lesson

Parking a case as "the motive at that head former" is only sound when the case
needs no induction hypothesis. Where it does, the parked statement is either
circular or unusable, and neither shows up as a build failure. **Every parked
hypothesis in this development should be checked against that.**

### 52. `HEAD`, (O1) at `whred1` is proved, and it is NOT new debt

`Conversion/PCUICWhredSR.v` proves `whred1_subject_reduction` of
`Conversion/PCUICWhnfProgress.v`, the hypothesis `red_typed_to_whnf` needs and
through it O5. Two forms: `whred1_sr` from a record `whred_sr_gaps` of eleven
fields, and `whred1_sr_from_named_debt`, which builds that record from three
bundles the branch ALREADY assumes. **So (O1) at the strategy costs nothing
new.**

It is the direct proof the note prescribed: induction on the TYPING derivation
with the `whred1` step as a side hypothesis, fourteen cases, `depelim` on the
step in each.

Discharged outright, needing nothing: `wh_rel` (local weakening), `wh_zeta`
(`substitution_let` with `cumul_zeta` and validity), `wh_delta`, `wh_app` (the
one congruence whose type index does not move), the eight typing rules whose
subject cannot step, and `type_Cumul`.

Of the eleven parked fields, **eight are fields of `cumul_typing_gaps`
verbatim**: validity, the three fix and cofix retypings, the iota and
projection retypings, and the two substitution congruences, plus
`gaps_Case_right` at its `p' = p`, `brs' = brs` instance only. The iota and
projection ones go further down: `wsr_iota_of_spine` and `wsr_proj_of_spine`
build them from `PCUICIotaTyping.v`, so they reduce to `branch_spine_subst_stmt`
and `proj_arg_typing_stmt`, which are about the constructor spine and nothing
else. The remaining three are (O2) at `whred1`, which
`PCUICAlgoConvSound.whred1_cumulSpec_gen` supplies, and `beta_obligation` in
retyping form.

**What the direct proof buys** over the one line
`cumulSpec0_typing ∘ whred1_cumulSpec`: it deliberately does not touch
`gaps_iota_irrel_rhs`, `gaps_Ind_right` or `gaps_Construct_right`, because no
strategy step can reach them. That keeps (O1) off the three fields most
entangled with inductive declarations, and off the two that section 50's
decision is removing.

### 53. `HEAD`, inductive cumulativity is removed, and what it did NOT buy

Section 50's decision is carried out. The four rules now compare universe
instances positionwise at `Conv` with
`cmp_universe_instance (compare_universe Σ Conv) u u'`, exactly as
`cumul_Const` and `cn_Const` do: `cumul_Ind` and `cumul_Construct` in
`PCUICCumulativitySpec.v` with its three induction principles, and `cd_Ind` and
`cd_Construct` in `Conversion/PCUICAlgoConv.v`. Fourteen files touched, build
green, no new named hypothesis anywhere, and `PCUICCongrRight.v` still declares
exactly the same nine residues it did before.

`cumul_Ind_univ` and `cumul_Construct_univ` are kept, since other code and
prose refer to them; `cmp_global_instance_pb_le` in
`Conversion/PCUICAlgoConvProps.v` is now unused and marked so. `pb` became
genuinely unused in `gaps_Ind_right`, `gaps_Construct_right`,
`ind_spine_instance` and `construct_spine_instance`, and was dropped from those
four statements rather than annotated as a dead binder.

**The payoff I predicted did NOT materialise, and that is worth recording.**
`gaps_Ind_right` and `gaps_Construct_right` are still not proved and both
fields remain. The universe instance was never the only obstacle: the spine
still has to move from `args` to `args'`, and `typs` is tied to the inductive
telescope by no premise, so typing `args'` at the telescope's types would need
uniqueness of types, and through it the very mutual theorem being proved.

What DID change is the status of the two spine hypotheses those fields reduce
to. `ind_spine_instance` and `construct_spine_instance` are **no longer known
to be false**: section 49's counterexample rested entirely on the variance
comparison and no longer applies. Their remaining universe content, that
`ind_type@[u]` is convertible to `ind_type@[u']`, is now within reach of
`typing_univ_instance_congr_decl`, but wiring that in needs validity of a
declared inductive's type and local weakening of `cumulSpec0`, which
`PCUICCongrRight.v` deliberately does not import, so it is left.

The counterexample prose is kept in section 5 of `PCUICCongrRight.v`, restated
in the past tense, with a paragraph recording that the repair taken was to rule
out cumulativity on the Lean-specification grounds, and that the mirror-premise
and common-sort repairs were considered and not taken. Parallel notes are in
the `(S1)/(S2)` header and cases 5 and 6 of `PCUICCumulTyping.v`, and in
section 5 of the `PCUICAlgoConv.v` design notes.

### 54. `HEAD`, CORRECTION: `iota_irrel` IS a reduction, and my repair was backwards

**Nicolas's correction, and it reverses section 51's proposed action:**

> iota_irrel is a reduction in case the scrutinee is irrelevant, but the tCase
> is relevant

Section 51 recorded a hole in the classification: a well typed `tCase` on a
constructor spine of IRRELEVANT type neither steps (since `wh_iota` demands a
relevant scrutinee type) nor is a `whnf` (since `whne` has no constructor for
it), which is what made `hNoBlock` refutable. I proposed to close it by adding
two `whne` constructors, making such terms NEUTRAL, by analogy with
`whne_tFix_irrel`. **That is the wrong repair.**

The reasoning I inherited and repeated, in the "What `whred1` deliberately
omits" paragraph of `Conversion/PCUICNormal.v`'s header, is that proof
irrelevance "is not a reduction in the operational sense" because the
algorithmic conversion handles it at the comparison layer in `cd_PI`. **That
half of the argument is false, and the reason is a confusion between two
different types:**

- `cd_PI` requires the type OF THE COMPARISON to be irrelevant.
- `cumul_iota_irrel` requires the type OF THE SCRUTINEE to be irrelevant, and
  constrains the match's own type not at all.

So when the scrutinee is irrelevant and the `tCase` is RELEVANT, `cd_PI` does
not apply, and the match genuinely has to compute: it projects the single
constructor's fields out of the scrutinee, which is sound exactly because a
proposition has one constructor and no case analysis is needed. Such a term is
a redex, not a normal form, and classifying it as neutral would be wrong.

**ACTION, replacing section 51's:** add a `wh_iota_irrel` step to `whred1`,
modelled on `cumul_iota_irrel` and `PCUICReduction.red_iota_irrel`. The other
half of the header's argument still stands and dictates the shape: the rule
applies to an arbitrary scrutinee, so it overlaps with the `wh_case`
congruence, and determinism requires restricting it. Following the file's own
discipline (redex rules require a VALUE head, congruences require the head to
STEP), the step should require the scrutinee to be in weak head normal form.
Disjointness from `wh_iota` comes from `relevance_exclusive`, already a section
hypothesis there. Whether relevance of the `tCase`'s own type is needed as a
premise is to be settled rather than assumed, as is whether the `tProj` leaf of
`PCUICNoBlock.v`'s `irrel_block` needs an analogous step or is genuinely
neutral.

The payoff is unchanged: `hNoBlock` becomes provable and can be deleted, since
the shape that refuted it now steps.

**The general lesson, worth more than this instance:** when reasoning about
irrelevance here, always ask WHICH type a rule constrains the relevance of. The
scrutinee's and the conclusion's are different, rules mentioning one say
nothing about the other, and any argument that slides between them is wrong.
This is the same distinction behind section 28's repair of `cumul_fix`, which
had to ask relevance of the structural argument's type rather than of the
fixpoint application's.

### 55. `HEAD`, the assembly is finished: the true surface, machine checked

`Conversion/PCUICConvAssembly.v` now assembles six statements, and their
hypothesis lists are by construction exactly what the development still
assumes. **`Print Assumptions` on all six reports no axiom beyond
`guard_checking`, `guard_checking_correct` and Rocq's primitives**, and no
`Section Variables` block, so every remaining assumption really is an argument
of the theorem rather than an axiom hiding behind a `Qed`.

| theorem | statement | hypotheses |
| --- | --- | --- |
| `assembled_eta_record_pairwise` | O10 | `vgp`, `hCtorParams`, `hRecordProj` |
| `assembled_whred1_cumulSpec` | O2 | `vgp`, `hbeta`, `hrelidx` |
| `assembled_algo_impl_spec` | O3 | those plus `hCtorParams`, `hRecordProj`, `gaps`, `hNeTypeEq` |
| `assembled_neutral_impl_spec` | O3 neutral | the same seven |
| `assembled_whred1_sr` | O1 at `whred1` | `hbeta`, `hrelidx`, `gaps` |
| `assembled_algo_type_conversion` | O4 | the seven plus `hRelExcl`, `hNoSortSProp`, `hArityReach`, `hRelUniq`, `hProjTypes` |

**Twelve distinct open hypotheses in the whole conversion development.** Two
points of care in how they are counted. O14 is NOT assumed directly: the
section takes `NeTypeEqStatement` and derives O14 through
`ne_type_eq_implies_type_independence`, so the debt recorded is the finer one.
And O4's `hConstr` is not assumed either; it comes from
`no_constructor_at_sort_from_reach` applied to `hArityReach`.

**A redundancy worth closing.** `gaps : forall Σ, wf Σ -> cumul_typing_gaps Σ`
is not independent of `vgp`: its `gaps_validity` field IS `validity_global`,
which `assembled_validity_global` already builds from `vgp`. And no builder for
`cumul_typing_gaps` exists anywhere in the tree, even though `PCUICIotaTyping.v`
and `PCUICCongrRight.v` reduce several of its fields further. Writing that
builder would both remove the overlap and pull those reductions into the
assembled surface. That is a separate, well defined job.

Prerequisite done along the way: `PCUICRecordEta.v`'s two telescope facts are
now named `ctor_param_telescope` and `record_proj_telescope`. They sit INSIDE
the section rather than above it, deliberately: `prod_telescope` is a section
local inductive, and hoisting the statements would need it hoisted too, after
which its `Σ` becomes an implicit that no application argument determines. A
`Definition` inside a section is exported generalised over `cf` and `Σ`, which
is exactly the visibility needed.

### 56. `HEAD`, the O5 audit: `hConstSym` is sound, `hCaseSym` is not, and `cn_Case`'s mirror premises are INCOMPLETE

`Conversion/PCUICSymAudit.v`, 516 lines, sixteen `Qed`, no assumption beyond
the development's baseline axioms. Section 51 asked for two questions per
parked hypothesis; here are the answers for O5's remaining two.

**`hConstSym` is SOUND**, and the audit says why rather than merely failing to
break it. `cn_Const_swap` proves the `~N` half of the swap UNCONDITIONALLY:
every premise of `cn_Const` is either symmetric in the two instances or does
not mention them, and its universe comparison is at `Conv` whatever `pb` is.
`hConstSym` is then proved EQUIVALENT to `const_univ_congr`, a universe
instance congruence for the algorithmic relation at the constant's type, a
statement mentioning no symmetry, so the parking is honest. Two positive
results: it holds OUTRIGHT for any environment whose declared constants are
monomorphic, and in general it follows from completeness of the checking layer
at a type comparison, the converse of O3. **So the real debt at `cn_Const` is
completeness, not symmetry.** No induction hypothesis is discarded either:
`cn_Const` has no conversion premise, so the case binds none.

**`hCaseSym` is DEFECTIVE, with the `hFixSym` defect**, and this is machine
checked rather than argued: `hCaseSym_entails_predicate_swap`,
`hCaseSym_entails_branches_swap` and `hCaseSym_entails_scrutinee_swap` derive
the swapped `cumul_predicate`, `cumul_branches` and scrutinee comparison from
`hCaseSym` and a `cn_Case` derivation alone, while `cn_Case_inv` shows
inversion returns only the forward versions. The call site binds
`hp IHp hc IHc hbrs IHbrs` and drops all three induction hypotheses.

**SPEC FINDING, and it corrects section 37: `cn_Case`'s mirror premises are
incomplete.** That section added mirrors for the return type judgement,
`case_side_conditions` and `case_branch_typing` at `p'`. It did NOT mirror the
SCRUTINEE premise, which is the only premise mentioning both the scrutinee and
the indices, so **nothing ties `indices'` to `c'`**. The swapped rule's
scrutinee premise therefore cannot be built even with all three induction
hypotheses in hand, since `IHc` delivers the swapped comparison at whatever
type it infers. `hCaseSym_entails_scrutinee_swap` is exactly that missing
mirror, in machine checked form.

Not refuted, and the file says so plainly: refuting would need a `cn_Case`
derivation with no swap, hence a complete inductive declaration in the
environment. The unconstrained `indices'` is grounds for suspicion, not a
proof.

**The usable replacement**, mirroring `PCUICAlgoConvSymFix.v`: `case_swap_data`
holds exactly what the three induction hypotheses give, in the LEFT hand
contexts where the motive puts them, plus two `ctx_change`s and the missing
scrutinee mirror; `cumul_predicate_swap` and `cumul_branches_swap` do the work,
moving the return type and each branch body to the `p'` contexts by O12; and
`cn_Case_sym` concludes the motive **assuming no symmetry**.

**Two actions.** Add the missing scrutinee mirror premise to `cn_Case`, and
rewire the case with `cn_Case_sym`. Neither is done here, because another agent
holds `Conversion/PCUICAlgoConvSym.v` at the moment.

### 57. `HEAD`, `Construct_Ind_ind_eq` is proved, and three obligations fall out

`PCUICConstructSpine.v`, 673 lines, proves upstream's `Construct_Ind_ind_eq`:

    construct_ind_ind_eq : Σ ;;; Γ |- mkApps (tConstruct ind k u) args
                                   : mkApps (tInd ind' u') args' ->
                           (ind = ind') × constructor_spine Σ Γ ind k u args #|args'|

where `constructor_spine` carries the declaration, the instance's consistency,
the telescope decomposition of `type_of_constructor`, the three length
equations, and the `subslet` for the reversed arguments.

The route reuses the device that worked at `tInd`: a family
`construct_app_type` with `typing_construct_app_type`, an UNCONDITIONAL
inversion keeping the spine, then a replay of the derivation over the declared
type keeping the conversion chain, a sharpening of
`PCUICTypeShape.ind_arity_type_of_constructor` that identifies the inductive
and counts both sides, and finally `PCUICIndSpine.arity_spine_subslet`.

**Three of the five obligations it was meant to unify are discharged**, each
stated verbatim at its assumption site: `case_ctor_fires`, `proj_ctor_fires`
and `fix_fires` of `Conversion/PCUICNoBlock.v`.

**The other two are not, and the reason for one of them is a circularity worth
recording.** `branch_spine_subst_stmt` needs the passage from smashed to
unsmashed plus the parameter split. `proj_arg_typing_stmt` is more
interesting: `on_projection` expresses `proj_type` under the preceding
PROJECTIONS while the subslet gives it under the preceding ARGUMENTS, and the
bridge upstream uses precisely the rule `cumul_proj`, which is the rule being
retyped here. So that one has to come from record eta instead, not from the
spine.

**Residual hypotheses.** `arity_spine_chain_app` (the isolated `tProd`
injectivity, unchanged), `validity_global` (used only for the
relevant/irrelevant dichotomy), and one new statement,
`ind_telescope_chain_ind`: a `Chain` from `it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)`
to `mkApps (tInd ind' u') l'` gives `context_assumptions Δ = 0`, `ind = ind'`
and `#|l| = #|l'|`. It is deliberately weak, asserting nothing about the spine
entries or the instances, and its empty chain instance is proved. It is the
inductive analogue of the `tProd` injectivity already isolated, so **the two
together are now the whole no-confusion debt of the branch.**

`fix_fires` alone needs three more, none about the constructor spine: that the
structural argument of a well typed fixpoint spine has an inductive type,
`PCUICNoBlock.no_junk_at_ind`, and that a cofixpoint spine is not at an
inductive type (the fixpoint rule having no cofix escape, unlike
`wh_cofix_case` and `wh_cofix_proj`).

### 58. `HEAD`, THE AUDIT'S VERDICT: O4 AND O5 ARE BOTH VACUOUS

This is the most important section in this file. Section 51 asked for every
parked hypothesis to be checked for two defects. The audit is done, and the
result is worse than the two cases that prompted it. **Read this before
believing any earlier "PROVED" in sections 33 to 57.**

#### Refuted outright, each with a machine checked proof

| hypothesis | where | consequence |
| --- | --- | --- |
| `hNoBlock` | O5, `PCUICAlgoConvSym.v` | **O5 is vacuous** (section 51) |
| `hProjTypes` | O4, `PCUICAlgoConvType.v` | **O4 is vacuous** |
| `hProjTy` | O5, `cn_Proj` | O5 again |
| `arity_spine_chain_app` | `PCUICIndSpine.v` | `ind_params_subslet` had an unreachable residue, and `PCUICConstructSpine.v` (section 57) is vacuous |

**So both O4 and O5, reported as proved earlier today, currently conclude
nothing.** So does section 57's `Construct_Ind_ind_eq` and the three
obligations discharged from it.

The common cause in the three conversion cases is one omission: each drops the
pointwise relation between the two substitutions that the DECLARATIVE
congruence of section 42 requires. `hProjTypes` quantifies over `args'`,
`univ'` and the whole `projection_body` with nothing relating them to `args`
and `univ`, so it moves a projection comparison to an index not closed in its
own context, which `cc_red`'s own typing premise contradicts through
`subject_closed`. Its consequence `proj_types_kills_eta_record` is the exact
analogue of `no_block_refutes_iota`: under it, **no `cd_eta_record` derivation
exists at all** for a record with a projection. `hProjTy` fails the same way
with `pd` free.

`arity_spine_chain_app` fails differently and its refutation is unconditional:
its source `T0` is universally quantified, so it may be a BETA REDEX whose
contractum is the product, and `arity_spine` cannot start at a redex.

#### Circular: parked in a form that discards the induction hypothesis

`hFixSym`, `hCoFixSym` (section 51), `hCaseSym` (section 56), and `hProjTypes`
again, whose call site drops `IHa`. Usable non circular replacements exist for
all of them: `cn_Fix_sym`, `cn_CoFix_sym`, `cn_Case_sym`,
`alli_proj_types_move`.

#### Sound

`hConstSym` (section 56), and `hAppTy`, which is not merely sound but
**DERIVABLE**: `app_ty_derivable` proves it from validity, O3, O8 restricted to
types and `no_sort_at_sProp`. It is the one of the four that KEEPS the
pointwise relation, its product premise carrying the codomain comparison, which
is exactly why it goes through. `hEtaRecordSym` is neither refuted nor
derivable, and the file says why: refuting it would need inversion of typing.

#### A correction to section 47

Section 47 claimed `arity_spine_chain_app` and `ind_arity_upto_tProd_inv` are
"the same underlying fact in two disguises". **That is wrong.** The second
constrains its chain's source to a telescope over an inductive spine, so it is
never a redex; the first had lost that constraint. One is false and the other
is not known to be. They were never one fact.

#### What is proved, and it is the useful part

- The REPAIR: `arity_chain_app` restricts the source to `it_mkProd_or_LetIn Δ (tSort ps)`,
  which is what every use actually supplies, and `ind_params_subslet_from_arity`
  has the right type. Checked not to be a sideways trade: the empty chain
  instance is PROVED, and the hypothesis is shown to contain "a sort does not
  chain-convert to a product" and injectivity of `tProd` on both components.
- WHERE THE INDUCTION BREAKS, proved rather than asserted.
  `cumulSpec0_tProd_left_inv` kills 21 of the 29 rules on the left hand side's
  shape alone and three more by no confusion facts reduced to a chain out of a
  sort. Five survive, and **`cumul_Sym` is the residue**:
  `step_into_tProd_absurd` and `step_out_of_tProd_absurd` show the invariant
  "is syntactically a `tProd`" fails on BOTH sides of a single step, and the
  two orientations imply each other through `cumul_Sym`, so no choice of
  direction avoids it. The invariant that could work is "weak head reduces to a
  `tProd`", and carrying it through `cumul_App`, `cumul_Case` and `cumul_Proj`
  needs the same statement at every head former at once, which is O8.

#### The actions, in order

1. Restate `hProjTypes`, `hProjTy` and `hEtaRecordSym` in their repaired forms
   (`alli_proj_types_move`, `ProjTySafeStatement`, `eta_record_sym_usable`),
   and rewire O4 and O5 to them. Until this is done neither statement means
   anything.
2. Replace `hAppTy` by `app_ty_derivable`; it is not an open statement.
3. Rewire `arity_spine_chain_app` to `arity_chain_app` in `PCUICIndSpine.v`,
   and give `PCUICConstructSpine.v` the analogous restriction, whose source is
   a telescope over an INDUCTIVE spine rather than over a sort.
4. Rewire the four circular cases to their usable replacements.

#### The lesson, sharper than section 51's

A parked hypothesis that quantifies over the pieces of its conclusion without a
premise tying them to the pieces of its premises is almost certainly false, and
the refutation is usually `subject_closed` on a de Bruijn index. **That test is
cheap and should be run on every new parked statement before it is committed**,
not months later.

### 59. `HEAD`, `wh_iota_irrel` is added, `hNoBlock` is gone, O5 is at 18 of 20

Section 54's action is carried out. **`wh_iota_irrel` is now a step of
`whred1`**, and the two payoffs landed.

**The rule fires on a CONSTRUCTOR SPINE, not merely on a weak head normal
form**, and my suggestion of the latter was wrong. A whnf premise does not keep
the rule disjoint: a NEUTRAL scrutinee of irrelevant type makes the whole match
neutral by `whne_tCase`, so the rule would apply to a normal form; and a
COFIXPOINT spine of irrelevant type is a whnf too, so it would overlap
`wh_cofix_case`. A constructor spine is the least restriction that works, and
it is exactly the shape that was unclassified. Disjointness: from `wh_case`
because a constructor spine does not step, from `wh_cofix_case` by the head,
from `wh_iota` by `relevance_exclusive`, now a hypothesis of the determinism
section too.

**Relevance of the `tCase`'s own type is NOT a premise, and must not be.**
`red_iota_irrel` has none, and requiring it would defeat the purpose: the point
is that such a match ALWAYS steps, whatever the match's own relevance.

**The `tProj` side needs nothing.** `wh_proj` carries no relevance premise, so a
well typed projection on a constructor spine fires whether the record's type is
relevant or not, and a `whne_tProj_irrel` would have been REFUTABLE against
`whne_whred1`. There was never an unclassified shape at `tProj`.

**Payoffs.** `hNoBlock` is DELETED from O5, which now takes the five named
residues of `PCUICNoBlock.v` instead, and `whnf_of` is proved outright. So O5
is no longer vacuous on that count. And `cn_Fix`/`cn_CoFix` are rewired
non circularly inside `conv_sym_all` using `cn_Fix_sym`: **O5 is at 18 of 20
rules**, with only `hConstSym` (sound, section 56) and `hCaseSym` (circular)
parked.

**The price, named honestly.** Two new obligations: `iota_irrel_indices_independent`
(the `wh_iota_irrel` analogue of `relevance_indices_independent`, since the rule
chooses its own index list and `type_Case` has its own) and
`whred1_rename_iota_irrel`, the renaming case of the new step, which
`Conversion/PCUICAlgoConvRename.v` previously did not need, that file having
assumed nothing before.

**Integration note.** `case_ctor_fires` and `proj_ctor_fires` lost their
irrelevant escape, since the redex now simply steps. `PCUICConstructSpine.v`
(section 57) was written against the old statements, so its `case_ctor_fires_from`
gains a named `hIrrelFires` for the irrelevant half: building `wh_iota_irrel`
needs the rule's conversion premise between the lifted case type and the branch
type, which `inversion_Case` does not supply. `proj_ctor_fires_from` simply
lost a dead branch.

**O5's remaining vacuity.** `hNoBlock` is gone, but `hProjTy` was refuted in
section 58 and is still assumed, so **O5 is still vacuous until section 58's
first action is done.** The same holds for O4 through `hProjTypes`.

---

### 60. `HEAD`, the refuted spine hypothesis is replaced by a restricted one

Section 58's third action is done. `arity_spine_chain_app` of `PCUICIndSpine.v`
was refuted in section 47: it let the source of the conversion chain be an
arbitrary term, so it applied to a beta redex `tApp (tLambda na A t) a`, which
`cumul_beta` converts to a product for free, and from that the statement derives
`False` (`arity_spine_chain_app_absurd` in `PCUICPiInjectivity.v`). Every
consumer of it in `PCUICIndSpine.v` and `PCUICConstructSpine.v` was therefore
concluding nothing.

**DECISION.** The two files now assume one statement instead, parameterised by
the codomain of the telescope:

```coq
Definition rigid_concl (C : term) : Type :=
  (∑ ps, C = tSort ps) + (∑ ind u l, C = mkApps (tInd ind u) l).

Definition telescope_chain_app {cf} (Σ : global_env_ext) : Type :=
  forall Γ Δ C na A B s a,
    rigid_concl C ->
    Chain Σ Γ (it_mkProd_or_LetIn Δ C) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ T1, arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) [a] T1
          × Chain Σ Γ T1 (B {0 := a}).
```

The source is now a telescope over a rigid codomain, a sort or an applied
inductive, which is exactly the shape both call sites actually feed it: an
inductive arity on the `PCUICIndSpine.v` side, a constructor type on the
`PCUICConstructSpine.v` side. One statement covers both because `rigid_concl`
is the disjunction of the two codomains; there is no second hypothesis.

**Why this is not a sideways trade.** The refutation was re-run against the new
statement and does not reach it, machine checked as
`telescope_source_not_beta_redex`: a source of this shape that is an
application at all has `tInd` under its function part, never `tLambda`, and
with a non-empty telescope it is not an application at all. Three further
checks say the statement has content rather than being vacuous:
`telescope_chain_app_refl` proves the empty-chain instance outright,
`telescope_chain_app_ind_not_prod` and `telescope_chain_app_ind_tProd_inv`
carry the injectivity content at the inductive codomain. The statement itself
is still assumed, not proved; it needs injectivity of the conversion chain,
which is the same debt as everywhere else in this file.

`arity_spine_chain_app` is kept in `PCUICIndSpine.v` only as the subject of its
refutation, marked `REFUTED. DO NOT ASSUME THIS AGAIN` with a pointer to
`arity_spine_chain_app_absurd`. The vacuous `ind_app_arity_spine_from` is
deleted. Downstream, `ind_app_arity_spine` and `ind_params_subslet` now come
through `ind_app_arity_spine_from_telescope`, and `construct_ind_ind_eq`,
`case_ctor_fires_from`, `proj_ctor_fires_from` and `fix_fires_from` rest on
`telescope_chain_app` plus `ind_telescope_chain_ind` as before.

`make pcuic` and `make safechecker` both exit 0. No `admit`, no `Admitted`, no
new axioms.

**Still open from section 58.** The first, second and fourth actions:
`hProjTypes` (O4), `hProjTy` and `hEtaRecordSym` (O5), `hAppTy`, and `hCaseSym`
with the scrutinee mirror premise on `cn_Case`. O4 and O5 stay vacuous until
those land.

---

### 61. `HEAD`, section 58's list is finished: no refuted hypothesis survives

The first, second and fourth actions of section 58 are done, alongside the
third recorded in section 60. What follows is the merged result, checked
against the tree rather than taken from the report that produced it.

**`hProjTypes` (O4) is gone.** `conv_whnf_type_shape` used to read only
`#|args| = #|args'|` off a `cd_Ind`, which is why the eta-record case had
nothing to hold onto and reached for a hypothesis that turned out to be
refutable. It now keeps `cd_Ind`'s own data: the declaration, both consistent
instances, the `cmp_universe_instance`, the `All3` of argument comparisons and
both spine typings. The `cd_eta_record` case then closes from its own induction
hypothesis through `alli_proj_types_move`. The residue is `hProjIndices`, a
comparison of the two type indices for exactly the spines and instances
`cd_Ind` relates, with no projection comparison in it.

**`hAppTy` (O5) is proved, not assumed.** `app_ty_derivable` of
`PCUICSubstAudit.v` derives it from the validity residue, O3, `hO8Ty` and
`no_sort_at_sProp`. Of the four substitution residues it is the one that keeps
the relation between the two substituted terms, its product premise carrying
the codomain comparison, which is why it goes through and the others do not.

**`hProjTy` is repaired.** The projection body used to be universally
quantified and to occur in the conclusion alone, which is what
`proj_ty_refutes` exploited by choosing a de Bruijn index past the head of the
substitution. It is now tied to the environment by a `declared_projection`
premise and the two spine lengths, so that index does not exist.

**DECISION, and a caveat stated plainly.** `ProjTySafeStatement` was not wired
in literally. It is stated at one universe instance and over two `subslet`s at
the same projection context, while `cn_Proj`'s second branch has two different
instances and no `All3` at the projection context's declared types. Bridging
that is new work rather than rewiring, so what is assumed is the tied statement
above. The refutation no longer applies to it, which was the point of the
action.

**`hEtaRecordSym` is deleted outright**, not replaced: the case closes by
`eta_record_sym_usable` with both premises supplied on the spot,
`eta_record_conv_check` for the conversion premise and
`proj_type_under_record_binder` for the typing under the record binder. The
latter is a new lemma of `PCUICValidityProj.v`, proved from two existing
`validity_gaps` fields, filling a substitution `validity_Proj` stopped short
of.

**SPEC CHANGE: `cn_Case` gains a fourth mirror premise.** The scrutinee one, in
the swapped orientation, `c' ~↓[Conv] c ▹ mkApps (tInd ci) (p'.pparams ++
indices')`. `hCaseSym_entails_scrutinee_swap` shows it is needed: without it
the swapped rule cannot be rebuilt at all. This is the same repair the other
three mirror premises received in section 56, and it is the fourth and last.
`hCaseSym`, which was circular, is deleted; the case closes by `cn_Case_sym`.
Fallout: O3 drops the premise, O12 and renaming transport it,
`conv_ne_neutral` now selects the scrutinee premise by the subject the goal
asks about rather than by `match goal`'s search order, and `cn_Case_inv` and
`cn_Case_sym` carry it. Two residues remain, `hCaseTy` and `hCaseCtx`, both
stated over a `cn_Case` derivation so that every piece of their conclusions is
tied to the rule's own data, and neither mentioning symmetry.

**The hypothesis lists, after.** O4 (`algo_type_conversion`): `wfΣ`, `hrel`,
`gaps`, `hSort`, `hConstr`, `hRelUniq`, `hO3A`, `hO3D`, `hProjIndices`. O5
(`conv_check_sym`, `conv_ne_sym`): `wfΣ`, `normΣ`, `hrel`, `hSR`, `hProd`,
`hInd`, `hCase`, `hProj`, `hFix`, `gaps`, `hO3A`, `hSort`, `vg`,
`hIotaIrrelRen`, `hO4`, `hO8Ty`, `hProjTy`, `hConstSym`, `hCaseTy`, `hCaseCtx`.

**Verified here, not taken on report.** `make pcuic` and `make safechecker`
both exit 0 on the merged tree. `Print Assumptions` on `algo_type_conversion`,
`conv_check_sym` and `whred1_algo` lists only
`PCUICCumulativitySpec.guard_checking`,
`PCUICGuardCondition.guard_checking_correct` and Rocq's primitive integer,
float and string axioms. A grep for `hNoBlock`, `hProjTypes`, `hEtaRecordSym`
and `hCaseSym` finds them only inside comments that record their refutation.
So section 58's verdict, that O4 and O5 concluded nothing, is lifted: neither
statement now rests on a refuted hypothesis.

---

### 62. `HEAD`, (O8) is started: a strategy step is an algorithmic conversion

New file `Conversion/PCUICAlgoConvComplete.v`. The point of departure is that
every algorithmic derivation ends in `cc_red`, so every case of (O8) has to
produce weak head normal forms of the type and of both terms before it can say
anything. Weak head normalisation is therefore an input to the whole file; it
is taken as `hWhnfOf`, which is not a gap, being `whnf_of` of
`Conversion/PCUICAlgoConvSym.v`, restated so that this file does not inherit
that one's context. The same is done for `hSpecTyped` (`cumulSpec0_typing`) and
`hValid` (validity).

**The one new idea.** If a well typed `t` takes one deterministic weak head
step to `v`, then `t` and `v` have the SAME weak head normal form, so `cc_red`
can send both sides to it and `cd_Refl` closes without comparing anything. That
is `whred1_algo`, and it holds before transitivity is available, which is what
makes it usable. `whred_algo` is the same at a whole sequence, again not a
corollary of transitivity.

**Nine of the ten reduction rules are strategy steps.** Eight are literally one
head rule of `whred1` modulo the shape of a side condition. `cumul_fix` needs a
spine lemma: `wh_fix` fires at the exact arity of the fixpoint, so that it does
not overlap `wh_app`, while the specification rule fires at any spine long
enough to expose the recursive argument; `fix_whred1` puts the extra arguments
back on with `whred1_mkApps`. All nine close, each stated in the shape
`cumulSpec0_ind_all` presents it, so assembling the induction later is
mechanical.

**OPEN: a dependency to untangle before the induction is assembled.** O5 now
assumes `hO8Ty`, which is (O8) restricted to two types compared at a sort, and
the `cumul_Sym` case of (O8) needs O5. As stated the two are mutually
dependent, because `hO8Ty` is quantified over all derivations rather than over
smaller ones. This is not obviously vicious: the reference stratifies type
conversion below term conversion, and an induction on the specification
derivation would let O5 appeal to (O8) at a strictly smaller derivation. But
the stratification has to be made explicit before the `cumul_Sym` case can be
closed, and it is recorded now rather than discovered later.

**What (O8) still costs.** Section 4 of the new file lists the twenty remaining
cases grouped by what each needs. In short: transitivity of the algorithmic
relation is the one genuinely hard input and eight congruence cases wait on it,
because `cn_App`, `cn_Case`, `cn_Proj`, `cn_Fix`, `cn_CoFix` and `cn_Const` all
demand neutral subjects and a specification congruence carries no such premise;
`cumul_Ind` and `cumul_Construct` conclude at an arbitrary type where the
algorithmic rules conclude at a sort, which is O4 plus the two right-hand
typing gaps already recorded; `cumul_iota_irrel` is the one reduction rule that
is not a strategy step, for the reason section 59 records; and `cumul_Sort`,
`cumul_Prod`, `cumul_Refl`, `cumul_Cumul`, `cumul_Sym` and `cumul_PI` need
nothing new beyond the dependency above.

---

### 63. `HEAD`, transitivity of the algorithm needs no confluence

The header of `PCUICAlgoConv.v` puts (O8) out of scope on the grounds that it
needs transitivity of the algorithmic relation, hence confluence of `red1`,
hence local confluence plus `PCUICSN.NormalizationIn` through Newman's lemma.
**That is true of an algorithm whose reduction is an arbitrary `red1`. It is
not true of this one, and the difference is the whole reason the deterministic
strategy was worth having.**

`cc_red` is the ONLY rule of the checking layer. So two composable derivations
`t ≤A[pb] u : A` and `u ≤A[pb] v : A` both reduce the same type `A` and the
same middle term `u` to weak head normal form. `whnf_unique` of
`Conversion/PCUICNormal.v`, which rests on `whred1_det` and nothing else, makes
those two normal forms equal. The two derivations therefore meet, and
transitivity of the checking layer follows from transitivity at the whnf layer
alone. This is `conv_check_trans` of `Conversion/PCUICAlgoConvComplete.v`,
proved, with `wfΣ` and `relevance_exclusive` its only inputs: no confluence, no
normalisation, no `NormalizationIn` anywhere in the argument.

**DECISION.** What is left is stated as `ConvWhnfTransStatement`: two
composable comparisons between weak head normal forms, at a weak head normal
type, compose. That is a mutual induction over `conv_mutrect` comparing two
derivations rule by rule, the same shape as O4 and O5, and it is a much
smaller thing to owe than confluence. The eight congruence cases of (O8) that
were waiting on transitivity now wait on this instead.

The claim in `PCUICAlgoConv.v`'s (O8) comment is therefore too pessimistic and
should be read as superseded. It is left in place for now, since rewording it
touches the file every other conversion file depends on.

### 64. `HEAD`, (O8) stands at fifteen of twenty nine cases

`complete_Refl`, `complete_Cumul`, `complete_PI`, `complete_Sort`,
`complete_Prod` and `complete_Trans` join the nine reduction rules of section
62. None of them needs anything the branch does not already have.

`cumul_PI` transports the irrelevance along the type's own reduction, which is
immediate because `is_irrelevant` is a typing at a sort and the sort does not
move. `cumul_Prod` derives the mirror binder judgement `cd_Prod` asks for from
the rule's own domain premise, exactly the derivation `cumulSpec0_typing` makes
at that rule, so the missing mirror premise is bookkeeping there rather than
debt.

**A question decided along the way.** `cd_Ind` concludes at `tSort s` while
`cd_Construct` concludes at an arbitrary type read off its typing premises, and
`cumul_Ind` concludes at an arbitrary type too. The asymmetry looks like a
defect: a PARTIALLY applied inductive, `list` at `Type -> Type` say, is not
typed at a sort, so `cd_Ind` cannot relate two of them with different universe
instances, and no other whnf rule obviously can either, `tInd` not being
neutral. **DECISION: this is not a defect and `cd_Ind` is not changed.** At a
product type the escape is `cd_eta_fun`, whose two subjects are required to be
weak head normal forms and NOT to be lambdas; eta expansion adds one argument
at a time until the spine is complete, and `cd_Ind` then applies at the sort.
This is why `cd_eta_fun` is stated with `whnf` guards rather than at two
lambdas. The `cumul_Ind` and `cumul_Construct` cases of (O8) accordingly need a
case analysis on the weak head normal form of the conclusion type, sort against
product, and an induction on the arguments still to come in the product case.
They are open for that reason, not because a rule is missing.

---

### 65. `HEAD`, a real gap in the rules: two cofixpoints are related by nothing

Found while working the `cumul_CoFix` case of (O8), and machine checked against
the definitions rather than argued from the comments.

A cofixpoint spine is a weak head normal form, `whnf_tCoFix` of
`Conversion/PCUICNormal.v`, and it never takes a strategy step,
`whred1_tCoFix` proves exactly that. It is also NOT neutral: `whne` has no
`tCoFix` rule, deliberately, since a cofixpoint is unfolded only when a `tCase`
or a `tProj` demands it, which is `wh_cofix_case` and `wh_cofix_proj` and not a
step of the cofixpoint itself.

Put those together and consider two DISTINCT cofixpoints with convertible
bodies at an ordinary coinductive type. `cc_red` cannot reduce either away,
since neither steps. Of the eleven `conv_whnf` rules, `cd_ne`, `cd_ne_type` and
`cd_ne_ind` all require both subjects to be `whne`, which a cofixpoint is not;
`cd_Sort`, `cd_Prod`, `cd_Ind`, `cd_Construct` and `cd_eta_fun` are at the
wrong head or the wrong type; `cd_Refl` needs the two cofixpoints to be equal,
`cd_PI` needs the type irrelevant, and `cd_eta_record` needs it to be a record.
**No rule relates them.** The specification, by contrast, relates them through
`cumul_CoFix`, so (O8) fails at that rule and (O9) fails with it.

`cn_CoFix` is stated in `conv_ne` but is UNREACHABLE. Its conclusion can only
be consumed by the three `cd_ne*` rules, which demand a neutrality its subject
does not have, or by `cn_App`, which demands the same of its head. So the rule
that was meant to cover cofixpoints covers nothing.

**DECISION.** The repair is the one `PCUICAlgoConv.v` already records as an
option at (O14), and this makes it not optional: move `cn_CoFix` out of
`conv_ne` and into `conv_whnf` as a `cd_CoFix` concluding at an ARBITRARY type
read off two typing premises, exactly as `cd_Construct` does, and with
otherwise the premises `cn_CoFix` already has (the guard conditions, the two
`on_def_type` and `on_def_body` families, `wf_cofixpoint` on both sides and the
`cumul_mfixpoint` comparison at the checking layer). Concluding at an arbitrary
type rather than at `dtype decl` is what `cumul_CoFix` itself does, and it is
what lets the case of (O8) close without an appeal to (O4).

This is not done yet: it is a change to `PCUICAlgoConv.v`, which every other
conversion file depends on, so it means replaying O3, O4, O5, O12, weakening
and renaming at the new rule. It is recorded here as the next spec change to
make, with the argument above as its justification.

### 66. `HEAD`, the neutral cases of (O8), isolated to one statement

Six cases of (O8) build a neutral comparison and then have to inject it at the
type the specification rule concludes at. The algorithm has three injection
rules, `cd_ne` at a neutral type, `cd_ne_type` at a sort and `cd_ne_ind` at an
applied inductive, and a weak head normal TYPE has exactly one further shape, a
PRODUCT. There is no neutral rule there, deliberately: at a product type the
only rule is `cd_eta_fun`, and two neutrals of function type are compared by
eta expanding both.

`Conversion/PCUICAlgoConvComplete.v` section 5 isolates all of this into
`neutral_at_any_type`, proved, whose only two inputs are
`NeutralAtProdStatement` (the eta case) and `WhnfTypeShapeStatement` (a weak
head normal type is a sort, a product, an applied inductive or a neutral, which
is inversion of typing at a sort and says nothing about conversion, the same
species as the already parked `no_type_former_at_prod` and `no_junk_at_ind`).
`ne_to_check` packages it for the six cases.

`NeutralAtProdStatement` is not proved and the reason is recorded on the spot:
eta expanding a neutral at a function type produces a comparison at the
codomain whose subjects are one application longer, so the recursion terminates
on the remaining arity of the type and not on either derivation, and it needs a
measure the file does not have. The refutation shape that caught `hProjTy` and
`hProjTypes`, a variable quantified but occurring only in the conclusion, does
not apply: the only such variable is the inferred type `M`, and it occurs in
the rule's own `~W` premise.

`complete_Const_opaque` is the first client, closing `cumul_Const` at an opaque
constant. A transparent one is not neutral, `wh_delta` unfolds it, so that half
of the rule is a reduction case whose remaining content is congruence of the
algorithm under universe instance substitution.

---

### 67. `HEAD`, the spine hypotheses cannot be imported, only proved

Several of the branch's parked hypotheses are, word for word, statements that
upstream MetaRocq proves in `PCUICSpine.v` and `PCUICInductives.v`:
`vg_proj_type` and `vg_ind_params` of `PCUICValidityFull.v`,
`telescope_chain_app` and `ind_telescope_chain_ind` of `PCUICIndSpine.v`, and
the `hProjType` and `hIndParams` of `PCUICValidityProj.v` that name their
upstream counterparts explicitly. (The third field of `validity_gaps`,
`vg_case_spine`, is NOT among them: it is PROVED on this branch, by
`case_predicate_spine_subst` of `PCUICCasePredicate.v`, whose type is
`vg_case_spine`'s on the nose, which is why `PCUICConvAssembly.v` carries only
the other two.) The obvious question is whether they could be
discharged simply by adding those upstream files to the build. **They cannot,
and the reason is structural rather than incidental.**

`pcuic/theories/PCUICSpine.v` and `pcuic/theories/PCUICInversion.v` are still
present in the tree but are absent from `_RocqProject.in`, so neither is
compiled. Their import lists were checked directly. `PCUICSpine.v` requires
`PCUICConfluence`, `PCUICParallelReductionConfluence`, `PCUICArities`,
`PCUICConversion`, `PCUICContextConversion`, `PCUICGeneration`, `PCUICContexts`
and `PCUICWellScopedCumulativity`; `PCUICInversion.v` requires
`PCUICConfluence`, `PCUICConversion` and `PCUICWellScopedCumulativity`. **Every
one of those files has been DELETED from this branch**, not merely dropped from
the build: only `PCUICSubstitution.v` and `PCUICContextSubst.v` among their
dependencies survive, and both of those are already in the build.

That is not an accident of packaging. Those are the untyped conversion stack,
and this branch replaces untyped conversion with typed conversion; confluence
of `red1` and the well-scoped cumulativity relation are precisely what it does
not have and does not want. So `PCUICSpine.v` and `PCUICInversion.v` are dead
files here, and no amount of `_RocqProject.in` editing will revive them.

**DECISION, recorded so that it is not attempted again.** The spine
hypotheses have to be PROVED from the typed system, from `type_Ind`,
`type_Construct`, `on_declared_inductive` and the declaration invariants of
`common/theories/EnvironmentTyping.v` (`on_projection`, `on_projections`,
`sorts_local_ctx`), not imported. `PCUICIndSpine.v`, `PCUICConstructSpine.v`,
`PCUICValidityCtor.v` and `PCUICValidityProj.v` are already doing exactly that,
which is why they are structured as thin layers over a small number of named
residues. The residues are the part of `PCUICSpine.v` that has to be
reconstructed, and reconstructing them is a substantial piece of work in its
own right, not a packaging step.

One consequence worth stating: `vg_proj_type` is upstream's
`declared_projection_type`, proved there by an `Alli` induction over
`ind_projs` that rebuilds the single constructor's argument context one
projection at a time. The invariant it needs, `on_proj_type` of
`common/theories/EnvironmentTyping.v`, is available here and gives the
projection type as an explicit double substitution into a declaration of the
smashed argument context. So the route exists; what it costs is the
substitution and `subslet` lemmas that `PCUICSpine.v` would have supplied.

---

### 68. `HEAD`, the whnf type-shape statement, down to two residues

`WhnfTypeShapeStatement` is one of the two inputs to `neutral_at_any_type`, so
six cases of (O8) pass through it: a weak head normal form typed at a sort is a
sort, a product, an applied inductive, or a neutral. It says nothing about
conversion; it is inversion of typing at a sort.

`Conversion/PCUICWhnfTypeShape.v` proves it, `whnf_type_shape`. `whnf` has
eight rules, four of which give the four shapes the conclusion offers, so all
the content is that the other four are not types. Of those four:

- the CONSTRUCTOR spine is `no_ctor_spine_type_at_sort` of
  `Conversion/PCUICTypeShape.v`, which already exists and is already reduced
  there to two statements about inductive arities;
- the PRIMITIVE is **proved outright**, `no_prim_typed`, and for a reason
  particular to this branch: `type_Prim` is commented out in `PCUICTyping.v`,
  the comment there explaining that `cumulSpec0` has no congruence for
  primitives so `type_Prim` would be the one typing rule with no matching
  conversion rule. A primitive therefore has no typing rule at all, and the
  only derivation that could give it a type is `type_Cumul`, which needs one
  already, so the induction closes on every rule. The lemma proved is stronger
  than the statement needed: a primitive has no type whatsoever;
- the LAMBDA and the COFIXPOINT spine are parked, as `no_lambda_at_sort` and
  `no_cofix_spine_at_sort`.

**DECISION on how the two residues are stated.** Each names the term whose
typing is to be refuted, so the subject is quantified in the PREMISE and never
in the conclusion alone. That is the shape of hypothesis this development has
been burned by four times (sections 47, 56, 58), and stating them this way is
deliberate. Both are true for the same reason and neither is about conversion:
a lambda's type is a product up to a conversion chain and a cofixpoint's is its
declared `dtype` up to one, so reaching a sort means a chain from a non-sort to
a sort, which is the vocabulary of sections 7 and 8 of
`Conversion/PCUICSortRelevance.v` and of the `ind_arity_upto` argument of
`Conversion/PCUICTypeShape.v`. Reconstructing them is the same work as
`no_ctor_spine_type_at_sort_from`, once per head.

---

### 69. `HEAD`, (O6) was already proved, and the lambda residue splits in two

**(O6) is proved and has been for some time.** `conv_implies_cumul` of
`Conversion/PCUICAlgoConvProps.v` line 120 is `@ConvImpliesCumulStatement cf`
verbatim, ending in `Qed.`, under no hypothesis beyond `cf` and `Σ`. It goes
through `conv_pb_le_all`, a mutual induction over `conv_mutrect` generalised to
a relation `pb_le`, with `compare_sort_pb_le` (from `compare_sort_subrel` of
`common/theories/Universes.v`) at `cd_Sort` and the codomain induction
hypothesis at `cd_Prod`; the two neutral judgements need no side condition at
all. `Print Assumptions` gives only `guard_checking` and three Rocq primitive
sorts, not even `guard_checking_correct`.

This was rediscovered the hard way, by dispatching work to prove it. Two
comments are stale and caused that: the `(O6)` note in `PCUICAlgoConv.v`'s
`OpenStatements` section describes what the proof should be but, unlike the
`(O4)` note, never records that it exists; and
`Conversion/PCUICAlgoConvComplete.v` says "not proved yet" at its `hO6`
hypothesis. **DECISION: `hO6` in that file is to be discharged by
`conv_implies_cumul`, which is already imported there, and both comments
corrected.** Recorded here rather than done immediately because that file is
being edited concurrently.

**The lambda residue of section 68 now splits the way the constructor one
does.** `Conversion/PCUICTypeShape.v` splits `no_ctor_spine_type_at_sort` into
a typing part, one induction over the typing derivation collecting what the
type of a constructor spine can be, and a conversion part, the refutation of
the resulting chain. `Conversion/PCUICWhnfTypeShape.v` now does the same for
the lambda: `typing_lam_type` is proved, and `no_lambda_at_sort` reduces to
`no_prod_chain_to_sort`, which says that no chain of `Cumul` steps takes a
PRODUCT to a SORT. Nothing about typing survives in it.

A detail worth recording, since it cost time: `lam_type` and `typing_lam_type`
are stated OUTSIDE the file's section with `Σ` explicit. The constructors of
`typing` quantify over the environment, so an induction on a typing derivation
generalises it, and a motive mentioning a fixed section variable cannot be
formed. `Conversion/PCUICTypeShape.v` states `ctor_spine_type` the same way,
for the same reason.

---

### 70. `HEAD`, (O8) at eighteen of twenty nine, and `hO6` discharged

**`cumul_Lambda` (goal 10) is closed.** The conclusion is at a product type, so
the rule is `cd_eta_fun`, whose two subjects are the two lambdas and are
already weak head normal forms. Its premise compares the two eta expansions,
which are BETA REDEXES, so prepending one strategy step to each side of the
induction hypothesis closes it. That move, `cc_red_prepend`, is proved and
needs no transitivity: `cc_red` is the only rule of the checking layer, so
`depelim` exposes its reductions and one step goes in front of each.

The syntactic identity this needs, `subst [tRel 0] 0 (lift 1 1 t) = t`, is not
in the built subset under that name, and none of `simpl_subst_rec`,
`simpl_subst_k` or `subst_app_simpl` composes, since they all match a lift at
the SAME cut as the substitution while here the lift is at cut 1 and the
substitution at 0. What does serve is `subst_reli_lift_id` of
`pcuic/theories/PCUICSigmaCalculus.v`, which is in the build; at `i = n = 0`
with `lift0_id` it is exactly the identity. **DECISION: this is the right way
to get such identities here**, consistent with the standing preference against
building any further substitution abstraction, the sigma calculus already being
there.

**`cumul_LetIn` (goal 12) is closed down to one hypothesis.** Both subjects and
the conclusion type `tLetIn na t ty codom` are zeta redexes, so
`cc_red_prepend` and a new `cc_red_type_prepend` absorb all three steps, and
the residue is exactly the missing substitution, `ConvCheckSubstLetStatement`:
substituting a `vdef` binder's definition into a conversion under it.

`Conversion/PCUICAlgoConvSubst.v` cannot supply it. Its declarative lemmas
(`cumulSpec0_subst0_sort`, `cumulSpec0_subst0`) are unconditional but at a
`vass` binder; its algorithmic ones all live in a section assuming `hO8` and
`hO8Ty`, that is (O8) itself, so using them inside (O8)'s own induction would
be circular. Its header also argues no structural proof exists, weak head
normal forms not being stable under substitution.

The parked statement was checked rather than trusted. Every one of its
variables occurs in a premise, so the refutation shape that caught `hProjTy`
and `hProjTypes` has nothing to attack. At `t' := t, u' := u` it degenerates to
reflexivity, which `complete_Refl` proves; at `u := u' := tRel 0` and
`codom := lift0 1 ty` it gives back its own premise. Its right-hand side is
well typed for the usual reason, `u'` being typed at `codom` in
`Γ ,, vdef na t' ty` by context conversion. And its declarative counterpart is
derivable, so it is a consequence of (O9) rather than an independent
assumption.

**`hO6` is no longer assumed.** See section 69: `conv_implies_cumul` is (O6)
verbatim. The `Context` is now a `Definition` discharging it, and the (O6) note
in `PCUICAlgoConv.v` records the proof the way the (O4) note does.

**`WhnfTypeShapeStatement` is no longer a new species of debt.**
`whnf_type_shape_of` bridges section 5 of the (O8) file to
`Conversion/PCUICWhnfTypeShape.v`, so that statement now rests on
`no_ctor_spine_type_at_sort` (which O4 already assumes as `hConstr`) plus the
two chain residues of section 68.

**Where (O8) stands.** Eighteen of twenty nine closed: goals 1, 3, 4, 6, 7, 10,
11, 12, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27. Two closed in part: goal 5
(`cumul_Ind`) at a sort, goal 8 (`cumul_Const`) at an opaque constant. Nine
open: goal 2 (`cumul_Sym`, waiting on the `hO8Ty` stratification of section
62), goals 9, 13, 14, 15 (`cumul_App`, `cumul_Case`, `cumul_Proj`,
`cumul_Fix`, each splitting into a neutral half that `ne_to_check` closes and a
stepping half waiting on `ConvWhnfTransStatement`), goal 16 (`cumul_CoFix`,
blocked by the rule gap of section 65), goal 21 (`cumul_iota_irrel`, the one
reduction rule that is not a strategy step), and goals 28 and 29 (the two eta
rules).

---

### 71. `HEAD`, `cumul_Fix` closes outright, and why the other three do not

`complete_Fix` closes goal 15 of (O8) with no residue, which brings the count
to nineteen of twenty nine. The reason it closes while `cumul_App`,
`cumul_Case` and `cumul_Proj` do not is worth recording, because it is not
obvious from the rules.

A BARE fixpoint is always neutral. `whne_tFix_short` fires whenever the
fixpoint unfolds, since with no arguments the recursive one is never reached
(`nth_error [] narg = None` for every `narg`), and `whne_tFix_undef` fires when
it does not unfold. So `tFix mfix idx` can never be a redex, and there is no
stepping branch to split off. That is `whne_tFix_bare`.

The other three each have a subject that CAN be a redex: an application whose
head is a lambda, a case on a constructor spine, a projection on one. Those
split, and the stepping branch waits on `ConvWhnfTransStatement`.

**But the neutral branch of those three is not free either, and this is the
part worth writing down.** `cn_App`, `cn_Case` and `cn_Proj` each want their
head or scrutinee compared at the NEUTRAL layer, `~W`, while the induction
hypothesis supplies only a CHECKING comparison, `≤A`. Recovering one from the
other is not mere inversion. A checking comparison between two neutrals can
come from `cd_Refl` (the two terms equal), from `cd_PI` (the type irrelevant),
from `cd_eta_fun` or from `cd_eta_record`, as well as from the three `cd_ne`
rules, and only the last three hand back a `~W`. So those three cases need the
neutral completeness of the algorithm and not just a case split.

`cumul_Fix` avoids all of this because its comparison premise is a
`cumul_mfixpoint`, a comparison of the two definition blocks, and not a
comparison of a scrutinee that has to be re-read at another layer.

---

### 72. `HEAD`, eta for functions closes, and the strategy is peelable both ways

`complete_eta_fun` closes goal 28 of (O8), bringing the count to twenty of
twenty nine. It needed a lemma that turns out to be generally useful and is the
mirror of `cc_red_prepend`.

`cd_eta_fun` demands that both subjects be weak head normal forms and
`cumul_η_fun` carries no such premise, so the case has to normalise both sides
and carry the rule's eta premise along with them. The premise compares two
APPLICATIONS of the lifted subjects, so a step of a subject becomes a step of
the application by `wh_app`, and the premise for the normal forms is the given
premise with those steps **peeled off**.

**Peeling is sound, and this is where determinism pays a second time.**
`cc_red_strip_l` and `cc_red_strip_r`: `cc_red` is the only rule of the
checking layer, so a derivation reduces its subject to a weak head normal form;
if that subject takes a step it is not one already, so the reduction is not
empty; and its first step is the given one by `whred1_det`. Removing it leaves
the rest of the same sequence. No transitivity and no normalisation are used,
exactly as in `conv_check_trans` of section 63. So the strategy can be extended
in front of a derivation (`cc_red_prepend`, section 70) and shortened from in
front of one (`cc_red_strip_*`), which between them handle every case where the
specification and the algorithm disagree about how far a term has been reduced.

The one new hypothesis this case brings in is `whred1_rename_iota_irrel`, the
single case `Conversion/PCUICAlgoConvRename.v` parks, reached through
`whred1_lift1`: weakening a strategy step by one assumption, which is
`whred1_rename` at the one renaming that matters. It is already assumed
elsewhere in the development, so it is not a new species of debt.

**Goal 29, `cumul_η_record`, is the same shape and is not done.** (O10) already
supplies the passage between the specification's single comparison of two
rebuilt records and `cd_eta_record`'s `Alli` of projection comparisons; what is
missing is the normalisation and stripping, which needs the projections of the
two subjects walked in step rather than one application peeled at a time.

**Where (O8) stands.** Twenty of twenty nine closed: goals 1, 3, 4, 6, 7, 10,
11, 12, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28. Two in part: goal 5 at
a sort, goal 8 at an opaque constant. Seven open: goal 2 (`cumul_Sym`, the
`hO8Ty` stratification of section 62), goals 9, 13, 14 (`cumul_App`,
`cumul_Case`, `cumul_Proj`, each needing both `ConvWhnfTransStatement` and the
neutral completeness described in section 71), goal 16 (`cumul_CoFix`, blocked
by the rule gap of section 65), goal 21 (`cumul_iota_irrel`), and goal 29.

---

### 73. `HEAD`, transitivity at the whnf layer, and an honest verdict on two of its hypotheses

`Conversion/PCUICAlgoConvTrans.v` proves `conv_whnf_trans :
ConvWhnfTransStatement`, the obligation section 63 reduced transitivity to, by
one mutual induction `conv_trans_all` over `conv_mutrect` on the LEFT
derivation, casing on the right one, over all four judgements. It also gives
`conv_check_trans_direct`, the checking-layer instance, which is what
`complete_Trans` of the (O8) file needs.

**The design decision that made it work** is worth recording: the motive at the
two neutral layers is that the composite infers the LEFT derivation's type
UNCHANGED. An existential motive fails at `cn_App`, which needs the composite
head comparison to infer a product before it can rebuild the application.

**What collapsed.** `cc_red` (two uses of the weak head normal form being
unique, no confluence and no normalisation, exactly as in section 63);
`cd_Refl` and `cd_PI` on either side; the three `cd_ne` rules against
themselves; `cd_eta_fun` against itself, where the type index pins binder,
domain and codomain so the two body premises are literally in the same context
at the same type; `cd_Sort` against itself; `cn_Rel`, `cn_Proj`, `cnw_red`; and
every type or subject clash.

**Eight hypotheses are parked, and they are not all of the same quality.** Six
are statements about re-indexing or alignment, each stated over the two
derivations so that their premises pin what would otherwise be free:
`hProdTrans`, `hArgsAlign`, `hConstructMid`, `hEtaProjsMove`, `hNeEtaRecord`,
`hAppArg`. Each carries the refutation that was tried against it. One of those
refutations is itself a useful result and is recorded here: **the general
principle "a comparison may be taken at any type index" is FALSE at `Cumul`**.
`tSort Type0 ≤A[Cumul] tSort Type1 : tSort Type2` holds by `cd_Sort`, whose
bound is `super Type1 ≤ Type2`; the same comparison at `tSort Type1` would need
`super Type1 ≤ Type1`, and no rule produces it. That is why these hypotheses
are stated over derivations rather than over a comparison and a free sort.

**The other two, `hCaseTrans` and `hMfixTrans`, are NOT progress, and should
be counted as open cases rather than as hypotheses.** `hCaseTrans` is
transitivity of `~N` restricted to a `tCase` subject; `hMfixTrans` is
transitivity of `cumul_mfixpoint` under the algorithmic relation. Both discard
the induction hypotheses the rule they serve carries, which is exactly the
defect section 58 found in `hCaseSym`, `hFixSym` and `hCoFixSym` and removed
them for. The agent that wrote them flagged them as the weakest part of the
result rather than dressing them up, which is the right call, but the
conclusion follows: **`cn_Case`, `cn_Fix` and `cn_CoFix` are not proved
transitive, they are assumed transitive.**

**They can be demoted, though not simply discharged, and the difference
matters.** The induction hypotheses ARE available: printing the type of the one
the `cn_Fix` case receives shows, for each pair of definitions `d`, `d'`, an
`All2_all` carrying exactly

```
forall v, dtype d' ≤A[Conv] v : tSort s -> dtype d ≤A[Conv] v : tSort s
```

and the matching clause for the bodies, wrapped in `sigT_all` and `prod_all`,
which is the parametricity shape the `conv_mutrect` note in `PCUICAlgoConv.v`
warns about. So the transitivity content is there for the taking.

What is NOT free is the alignment. The two hypotheses compose only after two
re-indexings: the left comparison of the `dtype`s is at a sort `s` and the
right one at some other sort `s'`, and the left comparison of the `dbody`s is
in `Γ ,,, fix_context mfix` at `lift0 #|fix_context mfix| (dtype d)` while the
right one is in `Γ ,,, fix_context mfix'` at the primed type. So the induction
hypothesis applies only once the second comparison has been moved to the first
one's sort, context and type.

**DECISION: `hMfixTrans` and `hCaseTrans` are to be REPLACED by those alignment
statements, not assumed as transitivity.** That demotes them to the species of
the other six, which are alignment statements stated over two derivations, and
it is a genuine improvement rather than bookkeeping: after it, no hypothesis of
this file assumes what the file is proving. This is the next thing to do on
transitivity, before any of the six is attacked.

---

### 74. `HEAD`, `cumul_Const` closes in both halves, and where a measure is missing

`complete_Const` closes goal 8 of (O8) outright, bringing the count to twenty
one of twenty nine. The rule splits cleanly and the split is the interesting
part. An OPAQUE constant is neutral (`whne_tConst`), so it goes through
`ne_to_check`. A TRANSPARENT one is not, `wh_delta` unfolding it, so both sides
take one strategy step and `cc_red_prepend` reduces the case to comparing the
two instantiated bodies.

What is left there is `ConstBodyInstanceStatement`: two instantiations of the
same constant body are convertible when the two instances are positionwise
equal. That is congruence of the algorithm under universe instance
substitution, and it is not derivable from the rules, the two bodies being
arbitrary terms differing only in their instances while no rule of `conv_whnf`
relates two such terms without descending into them. Every variable of its
conclusion is pinned by a premise, and at `u' := u` it degenerates to
reflexivity, which `complete_Refl` proves.

**Where the eta recursion's missing measure would have to come from.** This is
the sharpest statement of the remaining structural boundary, and it was worth
chasing down. `NormalizationIn` on this branch is `Acc (cored Σ Γ)` on well
typed terms, that is STRONG normalisation of `red1`. So a measure for the eta
recursion exists in principle: the number of products in a normal form of the
type. What is missing is a way to speak of THE normal form. This development
has a deterministic WEAK HEAD strategy and deliberately no confluence, so a
term has exactly one weak head normal form (`whnf_unique`) but no canonical
full normal form, and the natural measure is not definable without either
confluence or a deterministic full reduction.

**That appears to be the only place in the development where one of those two
is actually needed.** Everywhere else `whred1_det` and `whnf_unique` have been
enough, including for transitivity, which section 63 showed needs no confluence
at all. So the picture is not "the algorithm needs confluence" but "one
recursion, eta expansion at an arbitrary function type, needs a canonical
normal form, and nothing else does".

Note the contrast with `cumul_Ind` at a product type, which is a partially
applied inductive. There the number of eta steps is the remaining arity of the
inductive, a natural number read off the declaration, so no such measure is
needed: that case is blocked by the spine machinery of section 67, not by
termination.

**Where (O8) stands.** Twenty one of twenty nine closed: goals 1, 3, 4, 6, 7,
8, 10, 11, 12, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28. One in part:
goal 5 at a sort. Seven open: goal 2 (`cumul_Sym`), goals 9, 13, 14
(`cumul_App`, `cumul_Case`, `cumul_Proj`), goal 16 (`cumul_CoFix`, the rule gap
of section 65), goal 21 (`cumul_iota_irrel`), goal 29 (`cumul_η_record`).

---

### 75. `HEAD`, `hMfixTrans` is demoted, `hCaseTrans` resists, and why

Section 73's decision is carried out for one of the two. `hMfixTrans`, which
assumed transitivity of `cumul_mfixpoint` and threw away the induction
hypotheses `cn_Fix` and `cn_CoFix` carry, is **deleted**. In its place are two
alignment statements of the same species as the other six:

```coq
Context (hMfixSortAlign : forall Γ A B C s s',
            Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s ->
            Σ ;;; Γ ⊢ B ≤A[Conv] C : tSort s' ->
            Σ ;;; Γ ⊢ B ≤A[Conv] C : tSort s).
```

plus `hMfixBodyAlign`, which reads the right derivation's body comparison in
the LEFT fixpoint context at the LEFT type. The transitivity itself now comes
from the induction hypotheses, consumed through `All2_all_impl` and a new
`All2_chain`, the same recipe the `cn_Fix` case of
`Conversion/PCUICAlgoConvSound.v` already uses for the parametricity encoding;
`rarg` and the binder annotation compose by transitivity of equality.

**Both are the right shape for a further reason:** the comment on
`hMfixBodyAlign` names the machinery that would prove it, and it is machinery
this branch has. The context move is (O12), fed with the `cumul_ctx` that
`cumul_ctx_fix_context` builds out of the WHOLE `cumul_mfixpoint` premise, and
the type move is (O4) at the weakened `dtype` comparison. Both are exactly what
`conv_check_move_body` of `Conversion/PCUICAlgoConvSymFix.v` already performs
in the other direction for symmetry. That is why the hypothesis takes the whole
`cumul_mfixpoint` premise rather than one pair of definitions: one pair does not
relate the two fixpoint contexts.

**`hCaseTrans` resists, and the account of why is a finding in its own right.**
Of `cn_Case`'s eleven premises, seven cost nothing new: the declared inductive
by injectivity, the three typings at the left predicate and branches verbatim,
and `cumul_predicate`, `cumul_branches` and the forward scrutinee through their
own induction hypotheses after three alignments of the acceptable species. Four
do not:

- The three typing premises at the third predicate and branch list arrive from
  the right derivation at ITS sort `ps'`, while the composite is built at the
  left `ps`. Nothing forces `ps = ps'`, the conclusion `mkApps ptm (indices ++
  [c])` not mentioning the sort, and building at `ps'` only moves the problem
  to the left triple. Re-indexing a TYPING at another sort of the same term is
  uniqueness of types, not the re-indexing of a comparison that the other
  hypotheses are.
- The MIRROR scrutinee premise needs `c'' ~↓ c`. What is in hand is the right
  derivation's mirror, from `c''` to `c'`, and the left's, from `c'` to `c`, so
  composing them means composing on the LEFT of `c'`, while the available
  induction hypothesis runs the other way and the right derivation's premises
  carry no induction hypothesis at all.

**A design tension worth naming.** That mirror premise is the fourth one
`cn_Case` gained in section 61, and it was added because symmetry could not
rebuild the swapped rule without it. It now turns out to cost transitivity: a
premise stated in the swapped orientation composes in the swapped order, which
is not the order the induction supplies. So the mirror premises are not free,
and this is the first place that has shown. It does not argue for removing
them, symmetry genuinely needs them, but it does mean `cn_Case` is the rule
where symmetry and transitivity pull against each other, and any future repair
of one should be checked against the other.

**DECISION.** `hCaseTrans` stays as it is for now, with the account above
recorded on it in the file, rather than being traded for the six-or-more
hypotheses that stating each of the four residues separately would cost. It is
the last hypothesis in the development that assumes what is being proved, and
it is confined to one rule.

---

### 76. `HEAD`, `gaps_conv_subst0` is redundant, and the record can lose a field

`cumul_typing_gaps` has twelve fields. One of them, `gaps_conv_subst0`, is not
independent of the others.

`cumulSpec0_subst0_sort` of `Conversion/PCUICAlgoConvSubst.v` proves

```coq
Σ ;;; Γ ,, vass na A ⊢ B ≤S[pb] B' : tSort s ->
Σ ;;; Γ ⊢ a ≤S[Conv] a' : A ->
Σ ;;; Γ ⊢ B {0 := a} ≤S[pb] B' {0 := a'} : tSort s
```

and instantiating it at `pb := Conv`, `B' := B` and `hB := cumul_Refl` gives
`gaps_conv_subst0` exactly. So the field follows from the substitution
machinery plus the rest of the record.

**It cannot simply be deleted, and the reason is a build-order cycle rather
than a mathematical one.** `cumulSpec0_subst0_sort` is proved `Proof using wfΣ
gaps`, taking the WHOLE record in order to type both sides of its premises
through `cumulSpec0_typing`. So discharging `gaps_conv_subst0` from it would
use the record that field belongs to. `PCUICAlgoConvSubst.v` also sits well
after `PCUICCumulTyping.v` in the build, so the field cannot be filled where it
is declared.

**DECISION, recorded as a cleanup rather than done now.** Removing the field
means stratifying: proving `cumulSpec0_subst0_sort` from only the fields it
actually needs, which are the ones `cumulSpec0_typing` uses on its two premises
and not the substitution field itself, and then filling `gaps_conv_subst0` in a
file after `PCUICAlgoConvSubst.v`, the way `PCUICConvAssembly.v` already fills
`vg_case_spine` for `validity_gaps`. It is worth doing because a redundant
field overstates the debt: a reader counting the record's fields counts one
obligation that is not really open.

The other substitution field, `gaps_conv_subst_proj`, is NOT in this position.
It is a multi-substitution over the projection context, and
`Conversion/PCUICAlgoConvSubst.v` has nothing general enough: its declarative
lemmas are all at a single `vass` binder.

---

### 77. `HEAD`, what the `hO8Ty` cycle actually is, and why reordering will not remove it

Section 62 recorded that (O5) assumes `hO8Ty`, which is (O8) restricted to two
types compared at a sort, while (O8)'s `cumul_Sym` case needs (O5), and left
the question of whether the two can be stratified. Tracing the actual use
answers it, and the answer is more interesting than a reordering.

**Where `hO8Ty` enters (O5), exactly.** Through `app_ty_derivable` of
`Conversion/PCUICSubstAudit.v`, which discharges the `cn_App` residue. It uses
`hO8Ty` twice, and BOTH uses have the same shape: it takes an algorithmic
codomain comparison (from `cd_Prod`, or reflexivity when the two products
coincide) and an algorithmic argument comparison, maps both DOWN to the
specification by (O3), substitutes there with `cumulSpec0_subst0_sort`, and
maps the result back UP with `hO8Ty`. The general power of (O8) is not used:
the specification derivation handed to `hO8Ty` is never arbitrary, it is always
one substitution step applied to derivations that were already algorithmic.

**So what (O5) actually needs is not (O8) at types.** It is

```coq
Σ ;;; Γ ,, vass na A ⊢ B ≤A[pb] B' : tSort s ->
Σ ;;; Γ ⊢ a ≤A[Conv] a' : A ->
Σ ;;; Γ ⊢ B {0 := a} ≤A[pb] B' {0 := a'} : tSort s
```

which is `conv_check_subst0_sort` of `Conversion/PCUICAlgoConvSubst.v`:
congruence of the ALGORITHMIC relation under substitution at a sort. That is
neither implied by nor implying (O8). **DECISION: `app_ty_derivable` should
take that statement instead of `hO8Ty`.** It states the dependency accurately,
it makes (O5)'s hypothesis list say what (O5) is really waiting for, and it
removes (O8) from (O5)'s stated dependencies.

**But it does not remove the difficulty, and this is the part worth being
clear about.** `conv_check_subst0_sort` is itself proved in that file by the
same detour, down by (O3), substitute declaratively, back up by `hO8Ty`; and
the header of `Conversion/PCUICAlgoConvSubst.v` argues that no structural proof
is available, because weak head normal forms are not stable under substitution,
so every `conv_whnf` rule with a normal form premise is unreplayable and the
two neutral judgements are not even stable as statements. So the only known
route to the algorithmic substitution congruence runs through completeness.
Renaming the hypothesis relocates the cycle; it does not break it.

**The shape of the remaining difficulty.** Two things now resist, and they
resist in the same way:

- congruence of the algorithmic relation under substitution, which section 70
  also met at `cumul_LetIn` as `ConvCheckSubstLetStatement`, and which
  `Conversion/PCUICAlgoConvSubst.v` argues has no structural proof;
- the eta recursion of section 74, whose measure needs a canonical normal form
  this branch deliberately does not have.

Both are places where a purely syntactic argument runs out. In the reference
development the corresponding facts are consequences of the logical relation
and its fundamental theorem, not of an induction on derivations, so they come
out together with completeness rather than before it. **That suggests the
remaining gap is architectural rather than a matter of proving more lemmas in
this order**, and it is recorded here as the question to put to the reference
rather than as a settled conclusion: whether logrel-mltt derives substitution
congruence and the eta recursion from its logical relation, and if so what the
corresponding construction would be here.

Nothing about the twenty one closed cases of (O8) depends on this. It bears on
`cumul_Sym`, on `cumul_LetIn`'s residue and on the eta recursion, and on
nothing else.

---

### 78. `HEAD`, what the cited paper says about the architecture, and it answers section 77

Section 77 ended by asking whether the remaining circularities are
architectural, and said it should be put to the reference rather than settled
by assertion. The paper this branch ALREADY cites answers it. `cumul_iota_irrel`
in `PCUICCumulativitySpec.v` points at
`https://nantes-universite.hal.science/hal-05688985/`, which is Felicissimo,
Bocquet, Maillard, Tabareau, Tanter and Winterhalter, *Consolidating Equality
in a Proof Irrelevant Universe*. A copy is on this machine and what follows is
quoted from it, not reconstructed.

**Their architecture is a logical relation, and completeness comes out of its
fundamental lemma.** They prove decidability of conversion "by characterizing
it as equi-normalization: two terms are convertible iff they have the same
normal forms, which can be computed by interleaving weak-head reduction with
eta-expansion". And: "The heart of the proof is establishing that every well
typed term has a normal form, a result that, as usual, follows by setting up a
logical relation", building on "Poiret et al. [2026]'s recent improvement of
Abel et al. [2018]'s seminal logical relation for decidability of conversion".
Completeness of equi-normalization is then used as a lemma, and they note it
"can only be shown after proving the fundamental lemma".

Two things follow for this branch.

**First, the design is right.** Their normal forms are computed "by
interleaving weak-head reduction with eta-expansion", which is exactly what
`whred1` plus `cd_eta_fun` do here. So the deterministic weak head strategy and
the eta rules are the reference's own procedure, not a local invention, and the
places where this development has found the strategy sufficient (transitivity,
section 63; peeling, section 72) are genuine economies rather than luck.

**Second, section 77's suspicion is confirmed, and they hit the same
circularity.** They write that "the property that `Γ ⊢ C : σ` implies
`Γ ⊢ C : τ` whenever `σ` and `τ` are convertible can usually only be shown
AFTER proving the fundamental lemma, yet, because of the conversion hypothesis
in TranspMotive, we now need this property DURING the proof of the fundamental
lemma". That is the same shape as `hO8Ty`: a property that belongs after
completeness, needed before it.

**Their fix has a name and it is worth recording.** "The main insight of our
proof technique is that, by taking inspiration from the work on observational
type theory, we can introduce a middleman between `Γ ⊢ C : σ` and `Γ ⊢ C : τ`
sufficient to finish the proof." Concretely they extend the theory with a
silent operator `convert` with rules

```
Convert     Γ ⊢ σ ≅ τ : U    Γ ⊢ C : σ    =>  Γ ⊢ convert(σ, τ, C) : τ
ConvertId   Γ ⊢ σ ≅ τ : U    Γ ⊢ C : σ    =>  Γ ⊢ convert(σ, τ, C) ≅ C : τ
```

which reduces away at universes, at neutral types and by eta-expansion at
product types, so that "conversion can be used as a proxy for equi-normalization
before we proved completeness"; when it does not reduce away it is "a stuck
term witnessing the fact that we reached an impossible case, that we cannot
refute yet".

**DECISION, in the sense of a direction rather than a change made today.** The
remaining obstacles of sections 74 and 77, the eta measure and the algorithmic
substitution congruence, are not lemmas waiting to be proved in the present
order. Reaching them means either building the logical relation and its
fundamental lemma, which is what the reference does and what the (O8) note in
`PCUICAlgoConv.v` was gesturing at when it called (O8) out of scope, or
adopting the `convert` middleman to get past the specific ordering problem. The
twenty one closed cases of (O8) are unaffected either way: they are the cases a
syntactic argument does reach, and it is now clear which ones those are and
why.

This should be checked against the accompanying Agda development,
`logrel-mltt` on the `impredicativity-cast-compute-refl` branch, which is the
standing reference for the rules and is not on this machine.

---

### 79. `HEAD`, the cofixpoint gap of section 65 is repaired

`cd_CoFix` is added to `conv_whnf`, with the design section 65 proposed and in
the shape recorded there: `cn_CoFix`'s own premises, plus the two that make it
usable, `typing Σ Γ A (tSort s)` and `Σ ;;; Γ ⊢ decl.(dtype) ≤↑[Cumul] A :
tSort s`, concluding at `A`. The re-indexing premise is the point: `cumul_CoFix`
in the specification concludes at `decl.(dtype)`, so a rule concluding at an
arbitrary type with only two typing premises would not map onto it and would
leave (O3) needing uniqueness of types. Carrying the re-indexing
algorithmically is the same move `cd_Sort` makes with its `compare_sort Σ Cumul
(Sort.super s') S` premise.

(O3) closed exactly as predicted, in three lines: `cumul_Cumul` with `A :=
decl.(dtype)`, its first argument `cumul_CoFix` from the unchanged premises and
its third the rule's own re-indexing premise through the induction hypothesis.
No new gap. (O8)'s goal 16 closed too, as `complete_CoFix`, though by a slightly
longer route than reflexivity at `decl.(dtype)`: `cc_red` puts the whnf layer
at the NORMAL FORM of `decl.(dtype)`, so the last premise is the type's own
reduction read as a conversion by `whred_algo` and (O6).

`cn_CoFix` is left in place with a comment recording that it is unreachable and
why. Removing it is a separate, purely subtractive change.

**The design is not free, and the cost is worth recording.** At `cd_Sort` and
`cd_Prod` the analogous premise is a `compare_sort` and both (O4) and (O5)
close it with `etransitivity`. Here it is a full algorithmic conversion, so
(O4) must compose `dtype decl ≤A[Cumul] A` with the `A ≤D[Cumul] B` it is
handed, and (O5) must compose the backward `dtype d' ≤A[Conv] dtype decl` from
`cumul_mfixpoint` with `dtype decl ≤A[Cumul] A`. Both are parked, as
`hCoFixReindex` and `hCoFixSymReindex`, each stated over the derivations. The
escapes were checked before parking: making the premise declarative does not
help, because `cumul_Trans` needs the two derivations to share a type index and
these two do not; importing `conv_whnf_trans` is a build cycle; and pinning the
conclusion to `decl.(dtype)` kills (O4), which is why it was unpinned.
`hCoFixMid` is the third, the overlap with `cd_eta_fun` and `cd_eta_record`,
stated exactly as the existing `hConstructMid`. **So unpinning the index buys
(O4) at the price of a transitivity obligation in (O4) and (O5).** That trade
is recorded rather than hidden; it is the same trade `cd_Sort` makes, and it is
cheap there only because a sort comparison is decidable outright.

**One side condition was proved rather than parked, and it pays twice.**
`cd_CoFix` needs "a cofixpoint is not a type", the analogue of the existing
`hConstr`. `Conversion/PCUICTypeShape.v` gains `cofix_type`, `typing_cofix_type`
and `wf_cofixpoint_ind_arity`, the last reading the `ind_arity` shape of a
cofixpoint's declared type straight off `check_one_cofix`. That is the exact
analogue at the other head of `ind_arity_type_of_constructor`. Two consequences:
the assembly gains only ONE entry rather than two, and `no_cofix_spine_at_sort`
of `Conversion/PCUICWhnfTypeShape.v`, one of the two residues section 68 left,
is now discharged too, by `no_cofix_chain_to_sort_from`, which mirrors
`no_ctor_spine_type_at_sort_from` line for line and rests on the same two
hypotheses that file already parks for the constructor. **So the whnf type
shape statement, through which six cases of (O8) pass, now adds exactly one
residue of its own, the LAMBDA one.**

Files that needed a case: `PCUICAlgoConvProps.v`, `PCUICAlgoConvCtx.v`,
`PCUICAlgoConvType.v`, `PCUICAlgoConvRename.v`, `PCUICAlgoConvSound.v`,
`PCUICAlgoConvSym.v`, `PCUICAlgoConvTrans.v`, `PCUICAlgoConvComplete.v`.
Files that did not break: `PCUICAlgoConvSubst.v`, `PCUICAlgoConvSymFix.v`,
`PCUICSymAudit.v`, `PCUICSubstAudit.v`, `PCUICNoBlock.v`, `PCUICNormal.v` (which
already had `whne_tCoFix_False`), and the whole of `safechecker`. Three existing
proofs changed beyond gaining a case, all mechanical: a goal selector in
`PCUICAlgoConvSound.v` that addresses `cnw_red` by number, and two closing
tactics in `PCUICAlgoConvTrans.v` that now face two overlap goals instead of
one.

**(O8) is at twenty two of twenty nine.** Goal 16 is closed.

---

### 80. `HEAD`, record eta closes, and (O8) is at twenty three of twenty nine

`complete_eta_record` closes goal 29, down to one named statement,
`EtaRecordConverseStatement`. That statement is not new debt discovered here:
it is the CONVERSE of (O10), and (O10)'s own comment in `PCUICAlgoConv.v`
already says "Stated in the direction the easy direction needs; the converse is
what the hard direction will need." This is the hard direction, so the converse
is exactly what it needs, and it is now stated rather than left implicit.

**Why the residue carries the normalisation.** `cd_eta_record` demands both
subjects be weak head normal forms and `cumul_η_record` carries no such
premise, so the case has to normalise, and here the peeling of section 5b does
NOT help. The two terms being compared in the specification's premise are
REBUILT RECORDS, `mkApps (tConstruct ind 0 univ) (args ++ projections)`, which
are constructor spines: already weak head normal, and they never step. So no
strategy step relates the record built over a subject to the one built over its
normal form. That passage is a congruence, not a reduction, and it is inside
the residue rather than outside it. This is the first case where peeling was
tried and did not apply, which is worth recording alongside the four cases
where it did (sections 70 and 72).

The residue also RETURNS `#|args| = ind_npars mdecl` rather than assuming it,
because that equation is not available at this rule: `cumul_η_record` does not
carry it while `cd_eta_record` needs it, and it is a fact about the inductive's
arity rather than about conversion.

**Where (O8) stands.** Twenty three of twenty nine closed: goals 1, 3, 4, 6, 7,
8, 10, 11, 12, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29. One in
part: goal 5, `cumul_Ind`, at a sort. Five open: goal 2 (`cumul_Sym`, the
architectural obstacle of sections 77 and 78), goals 9, 13 and 14
(`cumul_App`, `cumul_Case`, `cumul_Proj`, each needing the neutral completeness
of section 71), and goal 21 (`cumul_iota_irrel`, the one reduction rule that is
not a strategy step).

Of the five, four are of the same character: they need a comparison read back
at a layer the induction hypothesis does not supply it at. Only goal 2 is
blocked by the ordering problem that section 78 shows the reference solves with
a logical relation.

---

### 81. `HEAD`, a fifth refutable hypothesis, caught before it was parked

Section 71 recorded that `cumul_App`, `cumul_Case` and `cumul_Proj` each want
their head or scrutinee compared at the NEUTRAL layer while the induction
hypothesis supplies only a CHECKING comparison, and that recovering one from
the other is not mere inversion. The obvious thing to park is

```coq
forall Γ t u A,
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ ⊢ t ≤A[Conv] u : A ->
  ∑ M, Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M
```

**That statement is FALSE, and it is worth recording before someone parks it.**
Take two distinct variables of an IRRELEVANT inductive type. Both are neutral,
and `cd_PI` relates them at that type with no neutral comparison anywhere in
the derivation. There need be no `~W` between them at all: `cn_Rel` compares a
variable only with itself, and nothing else applies. So the hypothesis asserts
the existence of a derivation that does not exist.

This is the fifth statement of this shape the project has met, after the four
refuted in sections 47, 56 and 58, and the first one caught BEFORE being
written down rather than after. The pattern that catches them all is the same:
a conclusion asserting something exists, with the premises not constraining
enough to build it.

**What the three cases must do instead** is case on the scrutinee's own
derivation rather than convert it. A comparison at an applied inductive type is
a `cc_red` ending in one of six `conv_whnf` rules, and each is a different
branch: `cd_ne_ind` hands the neutral comparison over directly, which is the
branch `cn_Proj` and `cn_Case` were written for; `cd_Refl` makes the two
projections or cases equal; `cd_Construct` makes both of them REDEXES, so
`wh_proj` or `wh_iota` fires and the case reduces to the comparison of the
fields, which `cd_Construct`'s own `All3` premise carries; `cd_eta_record`
supplies an `Alli` of projection comparisons, which is what the projection case
wants; `cd_CoFix` makes both step by `wh_cofix_proj` or `wh_cofix_case`; and
`cd_PI` is the branch with no neutral comparison, where whether the two
projections are still related depends on whether the PROJECTION's type is
irrelevant too, which does not follow from the scrutinee's type being
irrelevant.

So the honest shape of these cases is a six-way case analysis, five branches of
which should close outright, and the debt if any is confined to the irrelevant
one. That is being done now.

---

### 92. `HEAD`, the cofixpoint spine reduces to the same residue as the constructor one

A three line induction, and it changes whether discharging
`WhnfTypeShapeStatement` is worth doing at all.

`cofix_spine_type_arity_reach` of `Conversion/PCUICWhnfTypeShape.v` maps the
three constructors of `cofix_spine_type` one to one onto the three of
`arity_reach` of `PCUICRecordEta.v`, exactly as `ctor_spine_type_arity_reach`
already did for constructors, with the base case going through
`wf_cofixpoint_ind_arity` where the constructor case goes through
`ind_arity_type_of_constructor`. `no_cofix_spine_at_sort_from_reach` follows.

**Why it matters.** `whnf_type_shape` takes three inputs, and the statement it
proves is consumed by six cases of (O8) through `neutral_at_any_type`. Before
this, discharging it was one assumption out and THREE in: the constructor half
was already free, since every consumer takes `arity_reach_not_sort`, but the
cofixpoint half went through `ind_arity_upto_not_sort` and
`ind_arity_upto_tProd_inv`, which nothing else assumed, and the lambda half
through `no_prod_chain_to_sort`. So the discharge would have moved the global
count UP by two, which is why the previous phase correctly declined it.

Now the cofixpoint half reduces to `arity_reach_not_sort`, the same single
residue the constructor half reduces to, and
`whnf_type_shape_of_reach` states the result in that form: two inputs, one of
which everything already assumes. **The discharge is now one out and one in,
and the one is the LAMBDA residue**, which is genuinely open and genuinely
smaller than what it serves.

The general point is worth keeping. A restatement is only worth discharging
when the discharge does not import more than it removes, and that is a property
of the PROOF, not of the statement. Here a three line induction changed the
answer from no to yes without touching either statement.

---

### 93. `HEAD`, (O3) is discharged, and the census was incomplete

**The two (O3) statements are discharged.** `Conversion/PCUICSoundnessOf.v`
proves them before `AlgoConvSubst`, applying `algo_impl_spec_all` of
`PCUICAlgoConvSound.v` directly, since that file and the three others it needs
depend on none of the consumers, checked against `rocq dep` rather than by
grepping file heads. `PCUICConvAssembly.v` really is out of reach, as suspected.
No `Context` on either statement survives anywhere.

Individual hypotheses were used, as chosen, and no record was needed: the
cross-file cascade measured eleven application sites, which is manageable. The
per-file cost is five to seven new hypotheses in each of seven files, and
`algo_type_conversion` went from nine parameters to fifteen. None of them is
new to the development.

**Two corrections to my own brief.** The statements were assumed in SEVEN files,
not the five I listed: I missed `AlgoConvComplete` and `AlgoConvEta`. And
`AlgoConvEta` was assuming the checking-layer form **INLINE**, unfolded, rather
than by name, so the table's consumer column said five where the truth was six.
That is the THIRD instance of this error class, after `hO3A` being formally
stronger than the (O3) meant to discharge it and `Eta` assuming three other
statements inline. The lesson is now unambiguous: a hand-maintained consumer
column cannot be trusted, and the table must be regenerated from every binder
in the tree.

**And the census itself was incomplete, which matters more.** The point of the
cleaning phase was one place that answers "what does this development assume".
The table answered a narrower question: what does this FILE hold. A mechanical
count of every name bound by a `Context` anywhere in `pcuic/theories` gives
sixty two distinct entries, against the table's forty four, and the twenty one
missing ones are not small: they include `cumul_typing_gaps` (ten fields),
`validity_gaps`, `validity_global`, `relevance_exclusive`, (O1), (O2), (O14),
the progress residues, and every spine hypothesis.

They were omitted for an understandable reason and it is not a good one. Each is
already a named `Definition` or `Record` in the file that introduces it, so
there was nothing to CONSOLIDATE, and the phase was scoped to consolidation. But
they are assumed, and a census that omits them understates the assumption set by
a third. **A second table has been added** listing all twenty one with where
each is defined, so the file now answers the whole question. The header records
how the list was produced, by collecting every `Context` binder mechanically,
so it can be reproduced rather than trusted.

**The count, stated the way it should have been from the start.** Distinct
things assumed anywhere: 62. Of those, two are placeholders, one is refuted, and
the rest divide into the honest debt and the handful of remaining restatements
(`WhnfTypeShapeStatement`, now worth discharging after section 92, and
`ProjTypeStatement`). The earlier figures of 65, 55 and 44 were all counting the
statements file's own rows at different moments, which is a smaller denominator
than the question deserves.

**One strengthening to note.** `AlgoConvComplete` and `AlgoConvEta` assumed
`validity_global` and now assume `validity_gaps` instead, not as well, because
(O3) needs the stronger one and carrying both would be assuming one thing twice.
Neither is a table row of the first kind, so no count moved, but two files'
hypotheses are genuinely stronger than before.

---

### 94. `HEAD`, reflexivity at a sort, and an eighth refutation

Work on `AlgoReflStatement`'s remaining branches, with the MCP server usable
for the first time, which made the exploration cheap enough to find the
refutation below instead of parking it.

**The typing half is proved.** `sort_type` of
`Conversion/PCUICWhnfTypeShape.v` is the family of types a SORT can have,
`tSort (Sort.super s0)` followed by any number of `type_Cumul` steps, and
`typing_sort_type` reads it off any derivation. Same shape as `typing_lam_type`
and `typing_cofix_spine_type`: only `type_Sort` and `type_Cumul` can conclude at
a sort. It took two attempts through the MCP server rather than two full
rebuilds.

**The obvious conversion half is FALSE, and so is its two-sided version.** This
is the eighth statement of the refutable kind this project has met, and the
second caught before being written down. The counterexample is one instance of
`cumul_beta` with its body instantiated to a sort, so that the contractum IS
the sort:

```
tApp (tLambda na A (tSort s0)) a  ≤s[pb]  tSort s0
```

All three premises of the rule are satisfiable, so this is not vacuous. It
refutes "the right side is a sort implies the left side is", the left being an
application. And `cumul_Sym`, whose conclusion is at `pb` while its premise is
at `Conv`, turns it round and refutes the other direction. **A sort is related
to every redex that contracts to it, in both directions.** I had started from
the one-sided version, found through the induction that `cumul_Sym`'s premise
being at `Conv` made the induction hypothesis point the wrong way, generalised
to the two-sided version to fix that, and only then saw that beta refutes both.
Worth recording in that order, because the first symptom looked like a proof
engineering problem and was in fact the statement being wrong.

**What is actually needed** is stated at the END of the chain rather than step
by step: `sort_chain_leq`, that WHEN a chain out of `tSort (Sort.super s0)`
ends at a sort, the universes are ordered. The detour through a redex does not
disturb it, because returning to a sort requires a genuine `cumul_Sort` step and
that step carries the order. It is the same species as
`ind_arity_upto_not_sort` and `no_prod_chain_to_sort`: a no-confusion fact about
`Cumul` chains, which is the cluster everything else in this development is
blocked on too.

**So the `cd_Sort` branch of reflexivity costs one named chain statement**, not
"inversion of typing at a weak head normal form" in the vague sense section 87
recorded. The remaining branches (`cd_Prod`, `cd_Ind`, `cd_Construct`,
`cd_CoFix`, and the `cd_ne` family beyond its `cn_Rel` base case) should each
reduce the same way, to a chain statement at their own head, and the cofixpoint
one already has its family (`cofix_spine_type`) and its typing half.

A note on method, since it paid for itself immediately: a statement that looks
obvious should be attacked rather than parked, because the attack is what finds
the counterexample. Parking this one would have put a false statement in the
open set, where it would have made everything downstream of it vacuous.

---

### 95. `HEAD`, the comments are cleaned, and fourteen of them were FALSE

At the owner's request the comments in `pcuic/theories` were cut back to what
describes the code as it is. The history stays here and in git, so nothing is
lost by removing it from the source. 48 files, about 570 comment lines net,
concentrated in `PCUICCumulTyping.v`, whose running "Update: X landed"
chronology with scores from 36/58 to 43/58 accounted for 204 of them.

**The edit is verified to be comment-only, not asserted to be.** A stripper
removes every comment and normalises whitespace; the hash of each of the 112
files in `pcuic/theories` is byte-identical before and after. Both builds exit
0.

**What was deliberately kept**, because it reads like history and is not: every
refutation, rephrased from "this slot used to hold X, which was refuted" into
"the looser shape X is REFUTABLE, by this lemma; this statement escapes it
because of this premise". Those notes are the evidence a parked statement is
not false, and without them someone re-introduces one that already was. Also
kept: the measures and termination arguments in full, the reasons a tempting
simplification is wrong, the build facts about which upstream files are
unusable here, and the census tables. One sentence about a generic reflexivity
rule destroying syntax-directedness survives in `PCUICAlgoConv.v` alone, cut
from eight other files.

**Fourteen classes of comment were FALSE about the current code.** This is the
part worth having done the pass for, and several of them were understating what
is proved:

- `PCUICAlgoConvProps.v` headed three boxes "NOT PROVED" for (O4), (O6) and
  (O12). All three are proved.
- `PCUICCumulTyping.v` case 8, `cumul_Const` on the right, was labelled "Still
  open" while the code below it closes it, and named four gap fields that do
  not exist.
- `PCUICConvAssembly.v`'s "true surface" table was stale in EVERY row, omitting
  `hiotaidx` from four entries, `hCtorSpine` from three and
  `hConstructReindex` from the (O4) entry. Rebuilt from the `Proof using`
  clauses.
- `PCUICOpenStatements.v` contradicted itself about `WhnfTypeShapeStatement`,
  the table saying DISCHARGED and the annotation saying RESTATEMENT. The table
  was right: both consumers bind it as a `Let`. The kind counts are corrected
  to 40 reduction, 2 placeholder, 1 refuted, 13 discharged, and no restatement
  held in that file.
- Five comments said `cn_Case` does NOT carry its scrutinee mirror premise and
  concluded that nothing ties `indices'` to `c'`. It does carry it, and
  symmetry passes it. The circularity claim is narrowed to the predicate and
  branch swaps, which genuinely do not follow.
- `PCUICValidity.v` and `PCUICValidityProj.v` claimed to inherit parked
  obligations from two `Typing/` files that have none.
- `PCUICWhnfProgress.v` said the relevance premises still needed revising; that
  revision landed, and `cumul_fix` asks relevance of the structural argument's
  type.
- Plus stale record sizes, hypotheses referenced by names that no longer exist,
  two inductions described as having 44 cases when they have 43, and a handful
  of orphaned or misplaced comment blocks.

The lesson for this record is not about comments. **A stale comment is worse
than a historical one**: three separate places were telling a reader that
results already proved were open, which is the opposite of the error this
project has been guarding against. The census tables are hand-maintained and
have now been found stale three times, so they should be regenerated
mechanically rather than edited.

Two items were left for a code pass, since they are code and not comments:
`All3_chain` of `PCUICAlgoConvTrans.v` appears dead now that the comment
mentioning it is gone, and `PCUICAlgoConvComplete.v` binds four derived
statements it never uses.

### 96. `HEAD`, the code pass, and what "dead" has to mean before deleting

Section 95 left two items for a code pass because they are code. Both are done,
and the pass was widened to look for the same thing everywhere rather than only
where a comment had pointed at it.

**Five helper lemmas are deleted, all of them genuinely unreferenced**:
`All3_chain` (`PCUICAlgoConvTrans.v`), `All3_length`
(`PCUICAlgoConvType.v`), `All3_app` (`PCUICAlgoConvSound.v`), `All3_len`
(`PCUICAlgoConvSym.v`), `All3_forallb_mid` (`PCUICOnFreeVarsSpec.v`). Four of
the five were about `All3` and three of those were the same statement written
three times, which is what happens when each file grows its own list
combinators. `PCUICAlgoConvComplete.v` also bound four derived statements it
never used, `hConstr`, `hCoFixTy`, `hO3A` and `hO3D`; each was a `Let` with one
definition and no occurrence.

**Evidence, not grep.** Deadness was decided from the `.glob` files, which
record every reference Rocq resolved, so they answer "is this name used" without
the false positives of a text search. This matters here because the previous
pass was burnt by exactly that: a claim about the dependency graph had been made
by grepping a file head, which matched a comment.

**What was deliberately NOT deleted.** `Alli_mapi_rec_All3`
(`PCUICAlgoConvSound.v`) has no references either, but a comment names it as the
mechanism for the still-parked `record_eta_ctor_spine` bridge. It is
anticipated, not dead, and an unreferenced lemma that a parked obligation is
waiting on is worth the line.

**The safety check that actually says something.** Deleting a lemma cannot
change a theorem's statement, but it can change which section variables a
`Proof using` clause generalises, and that does move types. So the seven
headline theorems, `cumulSpec0_typing`, `conv_type_conv`, `conv_check_sym`,
`neutral_at_prod`, `conv_whnf_trans`, `complete_Proj` and
`assembled_algo_impl_spec`, were printed in full before and after and compared:
215 lines, byte-identical. Both builds exit 0.

One methodological note worth keeping, since it cost a wasted build. The first
attempt deleted each lemma with a regex ending at `^Qed\.`, which is
line-anchored, and four of the five proofs are one-liners of the form
`Proof. ... Qed.`, so the match ran past the lemma to the next standalone `Qed.`
and swallowed 100 to 300 lines, including `beta_obligation`. **Print and measure
every match before deleting it.** After the fix each match was 8 lines or fewer.

The probe file used for the type comparison, `pcuic/theories/ZZTypes.v`, is
removed along with its `_RocqProject` entry. Its first run reported "up to
date", which would have made the comparison vacuous; the lesson is that a probe
has to be forced to rebuild, since `make` has no way to know its content is
meant to be a question.

### 97. `HEAD`, the gap records stop stating anything, and the census gets an upstream half

The owner asked why `cumul_typing_gaps` was still being used in
`PCUICCumulTyping.v` when those assumptions should come from
`PCUICOpenStatements.v`. The answer to the "why" is build order, and the answer
to the instruction is a second statements file, not the status quo.

**Why it could not already be done.** `coqdep` puts
`Conversion/PCUICOpenStatements.vo` downstream of `theories/PCUICCumulTyping.vo`,
which is forced: the statements file mentions the four algorithmic judgements,
`whnf` and `whred1`, so it cannot sit before the typing layer. Importing it from
`PCUICCumulTyping.v` is a cycle. That is a reason to add a file, not a licence to
keep the statements inline, and the original instruction already allowed "several
if needed for dependencies".

**`pcuic/theories/PCUICOpenStatementsCore.v` is that file**, ten statements,
placed between `PCUICValidity.v` and `PCUICIotaTyping.v`: `IotaRhsStatement`,
`IotaIrrelRhsStatement`, `FixRhsStatement`, `CoFixCaseRhsStatement`,
`CoFixProjRhsStatement`, `ProjRhsStatement`, `ConvSubst0Statement`,
`ConvSubstProjStatement`, `CaseRightStatement`, `BetaRhsStatement`. It requires
only `PCUICAst`, `PCUICAstUtils`, `PCUICEquality`, `PCUICCumulativitySpec`,
`PCUICTyping`, `PCUICLiftSubst`, `PCUICCases` and `PCUICValidity`, which is a
subset of what every consumer already has. (G1) needs nothing new: validity
already has a name, `validity_global`.

**Two records now state nothing of their own.** `cumul_typing_gaps` (ten fields)
and `whred_sr_gaps` (thirteen) are bundles of those named statements. Nothing
about the theory changed, and that is checkable rather than assertable: the seven
headline theorems, `cumulSpec0_typing`, `conv_type_conv`, `conv_check_sym`,
`neutral_at_prod`, `conv_whnf_trans`, `complete_Proj` and
`assembled_algo_impl_spec`, print byte-identically to the baseline taken before
the change, 213 lines. Both builds exit 0.

**What the duplication actually was, and it was worse than the owner's question
implied.** `PCUICWhredSR.v` carried NINE of the ten statements as hand copies,
each annotated "verbatim", and `wsr_iota_of_spine` and `wsr_proj_of_spine` each
carried a tenth and eleventh. A script checked every one of them against the
record field it claimed to copy before substituting the name: all were
byte-for-byte identical, so the comments were true. They were also unverifiable,
which is the point. `PCUICIotaTyping.v`'s three lemmas, which PROVE (G2a),
(G2a') and (G2e), were stated with explicit binders and a comment saying "the
statement is `cumul_typing_gaps.gaps_iota_rhs`, verbatim"; they now conclude at
`IotaRhsStatement Σ`, `IotaIrrelRhsStatement Σ` and `ProjRhsStatement Σ`, so that
claim is type checked.

**The lesson, and it is not about this record.** The rule "state every
assumption once" had been read as applying to `Context` lines in the
`Conversion/` layer. A record of open obligations is a local restatement of
assumptions just as much as a list of `Context` lines is, and it is worse in one
way: its fields are not named statements, so a second file that needs the same
obligation cannot refer to it and writes it out again instead. That is precisely
what happened, twice. Apply the rule to every shape an assumption takes.

Two incidental fixes found on the way. `pcuic/_RocqProject` is GENERATED from
`_RocqProject.in` plus `metarocq-config`, so editing the generated file does
nothing that survives the next `make`; section 96's probe removal happened to be
harmless only because the probe had never reached `.in`. And
`PCUICAlgoConvType.v` had a comment with a quoted phrase split across the box
border, which put the `*)` inside an unterminated string and made Rocq warn that
it was not reading it as the comment terminator. The comment boxes in
`PCUICOpenStatements.v` are also realigned: its rules were 80 columns and its
content lines 79 or 81.

### 98. `HEAD`, `validity_gaps` too, and two "verbatim" claims that were discharges

The owner pointed out the same defect in `validity_gaps`, and the lesson is the
scope rather than the record: there are exactly three records of this shape in
`pcuic/theories`, a grep for top-level `Record` finds all of them, and section 97
should have swept rather than fixing the one that was named.

**`validity_gaps` now names its three fields**, and all three already had names,
which is what makes this the clearest case of the defect: `CaseSpineStatement`
(PCUICValidityCase.v), `ProjTypeStatement` and `IndParamsStatement`
(PCUICValidityProj.v). `PCUICValidityFull.v` was already using those names in its
own two sections, at lines 46 to 52 and 95 to 97, while the record twenty lines
below restated all three inline.

**Two of the three are not debt at all, and the files that discharge them were
also restating them.** `projection_type_valid` of PCUICProjTypeValid.v and
`case_predicate_spine_subst` of PCUICCasePredicate.v each proved one of these
unconditionally and each wrote the statement out again, under a banner saying it
was the record field "verbatim". Both now conclude at `@ProjTypeStatement cf Σ`
and `@CaseSpineStatement cf Σ`, so the two are DISCHARGED in the census with the
discharge type checked. That settles the open question left over from section 95
about whether `ProjTypeStatement`'s RESTATEMENT label could be trusted: it could
not, and the right label is DISCHARGED.

**Validity's debt is therefore exactly one fact**, `IndParamsStatement`: the
parameter spine of an inductive application is a substitution for the smashed
parameter context. `IndParamsEnvStatement` of Conversion/PCUICOpenStatements.v is
now written as `forall Σ, wf Σ -> @IndParamsStatement cf Σ` rather than as a copy
under a comment claiming that equality.

**`whred_sr_gaps`' last inline field is named too.** `wsr_step_conv` was (O2) at
a fixed environment, written out because the only name for it,
`Whred1CumulSpecStatement`, is quantified over Σ with `wf Σ` after the whole
binder list. PCUICAlgoConv.v now defines `Whred1CumulSpecAtStatement Σ` and keeps
the environment-quantified form beside it, documented the way the five
`*EnvStatement`s of the statements file already are.

**The sweep, so this does not need a third message.** All three obligation
records now state nothing of their own. Every `Context` declaration in
`pcuic/theories` whose type is a bare `forall` was collected by script: sixteen,
of which eleven are `forall Σ, wf Σ -> <named statement> Σ` lifts and five are
genuine parameters of a construction (`typing`, `P`, `tsize`, `f`) rather than
open assumptions. So no open assumption in the library is stated anonymously any
more.

The seven headline theorems print byte-identically to the baseline, 213 lines,
for the third time. Both builds exit 0.

What is NOT single-sourced, deliberately: the five `*EnvStatement`s other than
`IndParamsEnvStatement`, and `Whred1CumulSpecStatement`, duplicate their
at-one-environment bodies because they put `wf Σ` after the binder list instead of
before it. Rewriting them as lifts would change their types and so would change
the types of the theorems that take them, including the seven above. That is a
separate change and wants its own decision.

### 99. `HEAD`, the environment-quantified statements become lifts, and 99 lines go

The owner asked for the duplication section 98 left on purpose to be removed, so
every environment-quantified statement is now written as the lift of its
at-one-environment counterpart. Two corrections to what section 98 said about
this. There were FOUR such statements left, not five: `IndParamsEnvStatement`,
`ConstructReindexEnvStatement`, `CoFixReindexEnvStatement`,
`RelSortUniqueEnvStatement` and `ProjIndicesEnvStatement` are five in total and
the first was already a lift. And the change does NOT move the seven headline
theorems' printed types, contrary to the warning: they take these statements BY
NAME, so the printed signature is the name and is unaffected. The bodies did
change, so anything consuming one now asks for the reordered form, and what
certifies that every consumer was updated is that both builds exit 0, not the
printed diff.

**What the duplication was costing.** `algo_type_conversion` of
Conversion/PCUICAlgoConvType.v restated all four of those statements inline in
its own signature, which is where the binder order came from, and then paid for
it in its body with four eta-expansions whose only job was to move `wf Σ` from
the end of the binder list to the front:

    (fun Γ' T' A' B' s1 S' => hConstructReindex Σ Γ' T' A' B' s1 S' wfΣ)

Those are now `hConstructReindex Σ wfΣ`. The file is 46 lines shorter and the
theorem takes its hypotheses by name.

**(O2) as well.** `Whred1CumulSpecStatement` of Conversion/PCUICAlgoConv.v is
now `forall Σ, wf Σ -> Whred1CumulSpecAtStatement Σ`. Most of its two dozen uses
pass it wholesale to `retype_along_red` or `conv_check_red_l` and were
unaffected; three applied it directly and needed `wf Σ` moved.

**The sweep found five more restatements of the at-one-environment forms**, none
of them in a record, which is why section 98's sweep over records did not see
them:

- `ind_params_subslet` (PCUICIndSpine.v) and `ind_params_subslet_from_arity`
  (PCUICPiInjectivity.v) each concluded at a hand copy of `IndParamsStatement`;
- `validity_gaps_of` and `validity_gaps_of_ind_params` (PCUICValidityFull.v)
  took it, and `ProjTypeStatement`, as inline hypotheses;
- `whred1_cumulSpec` (Conversion/PCUICAlgoConvSound.v) concluded at a copy of
  `Whred1CumulSpecAtStatement`, and `sort_relevance_unique_from`
  (Conversion/PCUICTypeShape.v) at a copy of `RelSortUniqueStatement`.

All six now conclude at or take the named statement. Three files gained a
require to see the name, `PCUICValidityProj` in PCUICIndSpine.v and
PCUICPiInjectivity.v and `PCUICOpenStatements` in PCUICTypeShape.v, and all
three additions were checked for acyclicity against the TRANSITIVE closure of
`coqdep`'s output rather than its direct edges, which is the only check that
answers the question.

Net effect across eleven files: 43 lines added, 142 removed. Both builds exit 0.

**The general lesson, which is the one worth keeping.** A statement needed at two
quantifications should be written once and lifted, even when the lift forces
`wf Σ` to a different position than the hand-written version had. The position
was never load bearing; it was an artefact of whoever wrote the second copy, and
keeping it cost four eta-expansions, five more copies elsewhere, and a comment
asserting an equality no reader could check.

### 100. `HEAD`, the `cd_Sort` branch of reflexivity is discharged, and it costs one hypothesis

`sort_chain_leq` had been stated in Conversion/PCUICWhnfTypeShape.v with no
consumer, so the branch was prepared and not wired. It is wired now, and the
branch is the cheapest of the six: ONE hypothesis and nothing else.

**`refl_at_sort`** (Conversion/PCUICAlgoConvComplete.v) gives
`Σ ;;; Γ ⊢ tSort s0 ≤D[Conv] tSort s0 : tSort S` from
`Σ ;;; Γ |- tSort s0 : tSort S`. Its closed type asks for `wf Σ` and
`sort_chain_leq` and for nothing else. The six premises of `cd_Sort` come out
as follows, and it is worth recording that none of them needed inversion:

- `All_local_env (lift_typing1 (typing Σ)) Γ` is `typing_wf_local`;
- the two `wf_sort Σ s0` are a new `typing_sort_wf`, the same two case
  induction as `typing_sort_type` beside it, since only `type_Sort` and
  `type_Cumul` can conclude at a sort and the first carries `wf_sort` as a
  premise;
- `wf_sort Σ S` is `typing_wf_sort` of PCUICWfUniverses.v;
- `compare_sort Σ Conv s0 s0` is `compare_sort_refl`;
- `compare_sort Σ Cumul (Sort.super s0) S` is `sort_chain_leq` applied to the
  chain `typing_sort_type` reads off the derivation.

**`refl_at_sort_check`** lifts it to the checking layer, which is where
`AlgoReflStatement` lives, through `cc_red`: the type reduces to its weak head
normal form and neither side reduces at all, a sort being normal already. The
reduction of the type is an INPUT, because it is the eventual reflexivity
theorem's case analysis that produces it; what the lemma adds is that nothing
else is needed, `retype_along_red` moving the subject's typing along that
reduction. Its cost is `wf Σ`, (O2) and `sort_chain_leq`.

So four of reflexivity's branches are now discharged, not three:
`refl_at_sort`, `refl_at_tRel`, `refl_eta_lambda` and `refl_at_prod_neutral`.
The note above `AlgoReflStatement` is corrected: the `cd_Sort` line is removed
from the list of branches waiting on inversion of typing at a weak head normal
form, since it no longer waits on it.

What is left of reflexivity is `cd_Prod`, `cd_Ind`, `cd_Construct`, `cd_CoFix`
and the `cn_*` family past `cn_Rel`, and all five want the same thing: the
premises of their rule read off the typing derivation of a weak head normal
form. The pattern `refl_at_sort` sets is the one to repeat: find the no
confusion fact about `Cumul` chains that the branch actually needs, state it at
the END of the chain so that the detour through a redex cannot refute it, and
take the rest off the typing derivation directly.

The seven headline theorems print byte-identically to the baseline. Both builds
exit 0. `sort_chain_leq` is now listed in the census's second part with its
consumer named.

### 101. `HEAD`, the `cd_Prod` branch, and one residue now serves two branches

`cd_Prod` is discharged, and it costs NOTHING that `cd_Sort` did not already
cost. That is the useful finding, and it came from generalising a statement
rather than from adding one.

**What had to change first.** `sort_chain_leq` was stated over the chain from
`tSort (Sort.super s0)`, which is the type `type_Sort` gives a sort. `cd_Prod`
needs the same fact about the chain from `tSort (Sort.sort_of_product s1 s2)`,
which is the type `type_Prod` gives a product. The base sort was incidental, so
the chain inductive is now `sort_chain Σ Γ s0` over an ARBITRARY base and
`sort_chain_leq` reads

    forall Γ s0 S, sort_chain Σ Γ s0 (tSort S) -> compare_sort Σ Cumul s0 S

with `typing_sort_type` concluding at `sort_chain Σ Γ (Sort.super s0) T`. One
residue, two branches. The refutation recorded at the original statement is
untouched by the generalisation: what makes the phrasing survive is that it
speaks only about the END of the chain, and that is unchanged.

**The branch itself is short because the two systems mirror each other.**
`cd_Prod`'s premise block IS `type_Prod`'s, so `prod_type` carries exactly those
premises at the base of its chain and `prod_type_chain` hands them back, paired
with a `sort_chain` from `Sort.sort_of_product s1 s2` for everything after the
base. Nothing is reconstructed, only carried. The remaining premises:
`eq_binder_annot na na` is `reflexivity`; the two `wf_sort`s are
`wf_sort_product` of the domain's and codomain's, each by `typing_wf_sort`, and
`typing_wf_sort` again for the type index; the bound is `sort_chain_leq`; and the
two comparison premises are the recursion at the domain and at the codomain, the
second under the product's own binder, which the measure allows.

This is the first branch where the mirroring rule paid off as a proof technique
rather than as a statement hygiene rule, and it is worth saying why: because
`cd_Prod` asks for `lift_typing typing Σ Γ (j_vass_s na a s1)` and not for some
repackaging of it, the chain can carry the hypothesis untouched and hand it
straight to the rule.

**The two checking-layer corollaries now share a wrapper.** `refl_check_of_whnf`
does the `cc_red` step once, for any subject that is already a weak head normal
form and any type whose reduction to a sort is supplied: the type's reduction is
an input, because it is the eventual reflexivity theorem's case analysis that
produces it, and `retype_along_red` moves the subject's typing along it.
`refl_at_sort_check` and `refl_at_prod_check` are four lines each on top of it.

Closed costs, from `Check`: `refl_at_prod` asks for `wf Σ`, `sort_chain_leq` and
`AlgoReflStatement` itself, the last being the recursion at strict subterms;
`refl_at_prod_check` adds (O2) for the retyping. So five of reflexivity's
branches are discharged and the count of its residues is still ONE.

What is left is `cd_Ind`, `cd_Construct`, `cd_CoFix` and the `cn_*` family past
`cn_Rel`. The first three are a different species from the two just done: their
rules ask for a type for every argument of a spine, which is a `typing_spine`
this build does not have, so the chain trick will hand back the declaration's
own type and the spine will still have to be walked. The `cn_*` family is a
second mutual induction and is probably the right next target, since `cn_App` is
the only one of those that wants anything beyond its own premises.

The seven headline theorems print byte-identically to the baseline. Both builds
exit 0.

### 102. `HEAD`, five of the seven `cn_*` branches, and one of them is free

Reflexivity's neutral half is a second mutual induction, seven cases. Five are
discharged now. The split between them is sharp and worth recording, because it
is the same split that made `cd_Sort` and `cd_Prod` cheap.

**Three rules conclude at the DECLARATION's own type**, exactly where their
`type_*` counterpart concludes: `cn_Const` at `cst_type@[u]`, `cn_Fix` and
`cn_CoFix` at `decl.(dtype)`. So they need the BASE of the typing chain and
nothing whatever about its endpoint, unlike `cd_Sort` and `cd_Prod`, whose rules
conclude at an arbitrary sort under a bound and therefore needed a residue about
the chain. `typing_const_base`, `typing_fix_base` and `typing_cofix_base` of
Conversion/PCUICWhnfTypeShape.v are that extraction, each the same two case
induction as `typing_prod_type`.

The closed costs say it plainly. `refl_ne_const` asks for NOTHING: not the
recursion, not even `wf Σ`. `refl_ne_fix` and `refl_ne_cofix` ask for
`AlgoReflStatement` alone, through `refl_mfixpoint`, which builds
`cumul_mfixpoint`'s reflexivity out of the two `All`s that `type_Fix` already
carries. `cn_CoFix` is proved although the rule is UNREACHABLE, a bare `tCoFix`
not being `whne`, so that the case analysis is total without a separate
unreachability argument.

**`cn_Proj` needed one new piece of plumbing and no new assumption.**
`ne_to_ne_whnf` turns a `~N` derivation into a `~W` one:
`conv_ne_subject_typed` types the subject at the inferred type, `hValid` gives
that type a sort, `hWhnfOf` reduces it, and `cnw_red` is the rule. Then
`NeutralIndTypeStatement`, which `complete_Proj` already takes for (O8)'s own
projection case, turns the inferred type into the inductive application the rule
wants. So the branch costs the recursion and nothing that was not already on the
bill.

**The recursion is named rather than written out.** `AlgoReflNeStatement` is the
neutral half of the statement, with the inferred type EXISTENTIAL because the
neutral judgement computes it rather than receiving it. It is assumed nowhere;
the branch lemmas that need it take it as an explicit parameter, so it adds no
global debt, and naming it keeps the three consumers from drifting apart.

**The two that are left, and what each actually wants.** `cn_App` wants the
head's inferred type exposed as a `tProd` and then the argument's reflexivity
moved from the type inversion at `tApp` gives to the one that product carries.
That second step is injectivity of `tProd` for the algorithmic comparison, which
is the same fact (O4) is down to, so `cn_App` is not independent work. `cn_Case`
wants the scrutinee's `~W` premise in BOTH directions and reflexivity of
`cumul_predicate` and `cumul_branches`; it is the largest of the seven and is
blocked on nothing the others are not.

Counting both halves, reflexivity now has ten of its thirteen cases exhibited.
The seven headline theorems print byte-identically to the baseline. Both builds
exit 0.

### 103. `IotaRhsStatement` is already PROVED, and its residue is one injectivity fact

The owner asked whether `IotaRhsStatement`, being a statement about typing and
not about conversion, is provable directly. It is already proved, and the
machine-checked answer to what it rests on is this, from `Check`:

    @iota_rhs_typing : forall cf Σ, wf Σ ->
      PCUICValidity.validity_global Σ ->
      branch_spine_subst_stmt Σ ->
      IotaRhsStatement Σ

`Print Assumptions` on it lists only Rocq's primitive-integer, float and string
axioms plus MetaRocq's own two guard-checking parameters. Nothing is admitted.
So the question is not whether (G2a) is proved but whether its second hypothesis
can go, and `validity_global` is not at issue, being a gap the whole development
already carries and itself down to `IndParamsStatement` alone.

**`branch_spine_subst_stmt` is not directly provable, and the reason is not the
spine machinery.** I checked each step the note at the end of PCUICConstructSpine.v
lists, against what is actually in this build:

| step | needs | in the build? |
|---|---|---|
| commute `smash_context` past the split | `smash_context_subst` | yes, Syntax/PCUICClosed.v |
| | `expand_lets_smash_context`, `smash_context_app` | yes, PCUICProjTypeValid.v |
| split the substitution at the parameters | `subslet_app_inv`, `subslet_app` | yes, PCUICSubslet.v |
| | `spine_subst_smash_app_inv` | only in the DEAD PCUICSpine.v |
| unsmash | `ctx_inst_spine_subst` | yes, ported in PCUICCasePredicate.v |

PCUICCasePredicate.v even records how it avoided needing
`spine_subst_smash_app_inv`. So the bookkeeping is mechanical here rather than
missing.

**What is genuinely absent is one fact**: the strengthening of
`ind_telescope_chain_ind` from the LENGTHS of the two spines to their ENTRIES.
Section 5 of PCUICConstructSpine.v states it at lengths deliberately, because
that is all section 6 needed. `branch_spine_subst_stmt` needs more: it has to
identify the constructor application's own parameters with `p.(pparams)`, and
its universe instance with `p.(puinst)`, and neither follows from a count.

**It cannot be routed around by staying inside typing.** A well typed
constructor application reaches its ambient type through `type_Cumul` steps, so
the conclusion type is only CONVERTIBLE to the one the declaration computes,
never equal to it. And since `cumul_Ind` is now stated at a BARE head, following
section 5 of the design notes, the relation between the two spines has to be
recovered by inverting a chain of `cumul_App` congruences. That is exactly the
inversion this branch parks, and it is the same fact `telescope_chain_app` and
`ind_arity_upto_tProd_inv` are instances of. So (G2a) is not an isolated
obligation that was overlooked; it is another consumer of the one inversion
statement, and it will close when that does.

The note at the end of PCUICConstructSpine.v is sharpened to say this, since it
previously listed three missing steps without distinguishing the two that are
mechanical from the one that is open.

### 104. `HEAD`, files stop assuming what the tree already proves

The owner pointed at `PCUICValidityFull.v`, which took `hCaseSpine :
CaseSpineStatement` although `PCUICCasePredicate.case_predicate_spine_subst`
proves it and that file was already required, and asked for the pattern to be
fixed everywhere: a theorem's printed type is how they see what is totally
closed, so a discharged statement left in a `Context` makes a finished result
look conditional.

**`PCUICValidityFull.v` now applies both proofs.** `validity_global_of` takes
ONE hypothesis, `IndParamsStatement`; `type_Case` goes through
`case_predicate_spine_subst` and `type_Proj` through
`PCUICProjTypeValid.projection_type_valid`, both applied rather than assumed.

**The `validity_gaps` record is gone.** Two of its three fields had been proved
since it was written, and a bundle whose fields are discharged makes a closed
result look open in every type that mentions it. Its fourteen consumers now take
`@IndParamsStatement cf Σ` directly, and `validity_global_of_gaps` and its two
companions are `validity_global_of_ind_params`, `validity_of_ind_params`,
`validity_sort_of_ind_params`. `IndParamsEnvStatement` moved to
PCUICValidityProj.v, beside the statement it lifts, since PCUICValidityFull.v
needs it upstream of the algorithmic statements file.

**(O1) is derived rather than assumed in the three files that can.**
`whred1_sr_from_named_debt` of Conversion/PCUICWhredSR.v proves
`whred1_subject_reduction` from `cumul_typing_gaps`, `beta_obligation`,
`relevance_indices_independent` and `iota_irrel_indices_independent`, and
`PCUICAlgoConvComplete.v`, `PCUICAlgoConvEta.v` and `PCUICAlgoConvSym.v` already
assume all four. Each now declares those four first and binds `hSR` as a `Let`.
That required moving section variables, which changed `neutral_at_prod`'s
positional argument order; the compiler caught it and the application was
rewritten against the new signature.

`PCUICNoBlock.v` still assumes (O1) on purpose: it has none of the four, so
deriving it there would mean adding four hypotheses to remove one.

**What the headline types say now.** `conv_check_sym` lost two hypotheses:
`whred1_subject_reduction` is gone outright, and `validity_gaps Σ`, a three field
record, became `PCUICValidityProj.IndParamsStatement`, one fact. The same holds
for `complete_Proj` and `assembled_algo_impl_spec`. This is the first change in
this run that deliberately MOVES those types rather than preserving them, and
that is the point of it.

**The sweep, so this does not need a second message.** A script collected every
`Definition X : Type` in `pcuic/theories`, every place one is concluded by a
`Theorem`/`Lemma`, and every place one is taken by a `Context`, and intersected
the last two. Seven pairs survive and every one is legitimate:

- `CaseSpineStatement` in PCUICValidityCase.v and `ProjTypeStatement` in
  PCUICValidityProj.v are structural, the file that proves each being
  DOWNSTREAM of the file that states it;
- `IndParamsStatement`, `NeTypeEqAlgoStatement` and `arity_reach_not_sort` have
  only CONDITIONAL proofs, each resting on statements that are themselves open;
- `no_prod_chain_to_sort` is a false positive of the script, which matched
  `no_lambda_at_sort_from`, a lemma that CONSUMES it;
- `whred1_subject_reduction` in PCUICNoBlock.v is the deliberate case above.

Both builds exit 0.

### 105. `checkclosure.py`, so a discharged statement cannot stay assumed unnoticed

Section 104 fixed the pattern by hand and swept for it with a throwaway script.
The sweep is now `checkclosure.py` at the repo root, beside `checktodos.sh` and
with a `make checkclosure` target, so it can be rerun instead of remembered.

**What it does.** It parses `pcuic/theories` and `safechecker/theories` into
Rocq sentences, bracket-depth aware so that a `.` inside `p.(pparams)` or a
qualified name does not end one, and collects three things: every statement
(`Definition X ... : Type`, and also `Definition X := forall ...`, which several
of them are), every place one is CONCLUDED by a theorem, and every place one is
taken by a `Context`. Comments are stripped first, so a name discussed in prose
is not mistaken for a use.

**It classifies rather than just listing**, which is what makes the output
actionable. A pair is ACTIONABLE only when the proof could really be used:

- STRUCTURAL, if the proving file is DOWNSTREAM of the assuming file, computed
  from the transitive closure of `coqdep`'s output in `pcuic/.Makefile.rocq.d`.
  The assumption cannot be avoided where it stands. Two pairs are of this kind,
  `CaseSpineStatement` in PCUICValidityCase.v and `ProjTypeStatement` in
  PCUICValidityProj.v.
- CONDITIONAL, if the prover takes anything at all. Note that the test is
  "takes nothing", not "takes no named statement": `validity_global_no_decls`
  proves `validity_global` under an ordinary side condition about the
  environment having no declarations, and an earlier version of the test, which
  only looked for named statements among the antecedents, reported it as a
  defect. 54 pairs are of this kind, and the `--all` listing doubles as a map of
  what each would close.
- ACTIONABLE otherwise, and the script exits 1.

**It was validated against the defect it exists for**, not just against a clean
tree. Run on the commit before section 104, in a detached worktree, it reports
exactly `CaseSpineStatement` and `ProjTypeStatement` in PCUICValidityFull.v and
nothing else. On HEAD it reports nothing. That check is worth repeating whenever
the classification is changed, since a checker that cannot fail is worse than no
checker.

It knows 212 statements and runs in about two seconds. `--all` lists the
explained pairs, `--names` lists every statement it knows. It is deliberately
NOT wired into CI, matching `checktodos`, which is not either; a `make
checkclosure` after a session is the intended use.

**One limitation worth recording.** The script reads sources, not the compiled
types, so it can only see hypotheses that are written down. The authority on
what a theorem really rests on is still `Check` on its closed type, and that is
what should settle any disagreement with this script.

### 106. Four of the five global-head cases of validity need no validity at all

The question was whether all five cases have the subterm property that would let
the `type_Proj` circularity be broken by restructuring the induction. The answer
is better than that: four of the five do not need validity in any form, and the
fifth needs it only at a strict subterm.

| case | proved in | what it needs |
|---|---|---|
| `type_Const` | `PCUICValidityDecl.v` | nothing; `on_declared_constant` |
| `type_Ind` | `PCUICValidityDecl.v` | nothing; `onArity` of the declaration |
| `type_Construct` | `PCUICValidityCtor.v` | nothing; `on_ctype` of the declaration |
| `type_Case` | `PCUICValidityCase.v` | `CaseSpineStatement`, which is PROVED |
| `type_Proj` | `PCUICValidityProj.v` | `ProjTypeStatement`, PROVED, and `IndParamsStatement` |

Neither `PCUICValidityDecl.v` nor `PCUICValidityCtor.v` has a single `Context`,
and none of the four files mentions `validity_mod`, `validity_global` or
`validity_full` anywhere outside its header comment. So the whole of validity's
dependence on itself is in one case.

**And in that case it is one line.** `ind_params_subslet` of PCUICIndSpine.v
takes `gv : validity_global Σ` and uses it EXACTLY once,

    destruct (validity_mod gv hc) as (_ & s & hs & _).

where `hc : Σ ;;; Γ |- c : mkApps (tInd ind u) args`. What it extracts is a sort
for the type of `c`, and `c` is the scrutinee of the `tProj` whose case is being
closed, so it is a strict subterm and an induction proving validity has that from
its own induction hypothesis at `hc`. The circularity is in the packaging, not in
the argument.

**That is now checkable rather than asserted.** PCUICIndSpine.v gains
`ind_app_isType`, which is that one use written out, and
`ind_params_subslet_of`, which proves `IndParamsStatement` from it and
`ind_app_arity_spine`. Its closed type is

    forall cf Σ, wf Σ -> ind_app_isType -> ind_app_arity_spine Σ
      -> IndParamsStatement Σ

with no `validity_global` in it. The old `ind_params_subslet` is kept, defined as
that composed with `validity_mod`, so nothing downstream moves.

**What the restructuring would now be.** `PCUICValidity.v` proves
`fun Σ Γ t T => validity_global Σ -> isType Σ Γ T` by `env_prop`, threading the
hypothesis because the five cases could not be done. Four of them can be done
outright, and the fifth can be done from the induction hypothesis, so the
predicate can lose its premise. Validity would then rest on
`ind_app_arity_spine`, which PCUICIndSpine.v reduces to `telescope_chain_app`,
injectivity of `tProd` for the typed conversion. That is not new debt: it is the
same fact `ind_arity_upto_tProd_inv` and `ind_telescope_chain_ind` already park
at other codomains. So validity would stop having a residue of its own and join
the inversion debt, which is where section 103 found (G2a) already sitting.

The one thing not checked here is whether `env_prop`'s induction principle hands
the `type_Proj` case its hypothesis at `hc` in usable form, as opposed to only
for sub-derivations the predicate is stated over. That is the next thing to look
at if this route is taken.

### 107. `env_prop` does hand `type_Proj` its hypothesis, and the chain is now instance-level

The one thing section 106 left unchecked is checked: `typing_ind_env`'s `tProj`
case hands the induction hypothesis over directly. `PCUICTyping.v`, line 1138:

    (forall Σ (wfΣ : wf Σ.1) Γ (wfΓ : wf_local Σ Γ) p c u
           mdecl idecl cdecl pdecl (isdecl : declared_projection ...) args,
        on_global_env Pj Σ.1 -> PΓ Σ Γ ->
        Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
        P Σ Γ c (mkApps (tInd p.(proj_ind) u) args) ->      (* <- the IH at hc *)
        #|args| = ind_npars mdecl ->
        P Σ Γ (tProj p c) (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]))

With `P Σ Γ t T := isType Σ Γ T` that hypothesis IS a sort for the type of `c`,
at exactly the `Γ`, `u`, `c` and `args` of the conclusion. There is no
generalisation to arrange and no side condition to discharge.

**The other half was whether one instance is enough**, since what the induction
gives is the fact at that instance and what the proofs took was a universally
quantified statement. It is enough, and both files now say so in their types
rather than in their proof scripts:

- `ind_params_subslet_at` of PCUICIndSpine.v takes
  `∑ s, Σ ;;; Γ |- mkApps (tInd ind u) args : tSort s` at ONE instance, plus
  `ind_app_arity_spine`, and yields the parameter subslet there. No
  `validity_global`. `ind_params_subslet_of` is its universal closure under
  `ind_app_isType`, and `ind_params_subslet` is that composed with
  `validity_mod`, so the old interface is unchanged.
- `validity_Proj_at` of PCUICValidityProj.v takes the subslet at one instance,
  plus `ProjTypeStatement`, which is proved. `validity_Proj` is it applied to
  `hIndParams`.

So the route is verified end to end, and each link is a `Check` rather than a
reading of a proof script:

    typing_ind_env's tProj case  ->  isType of c's type, at the instance
      ->  ind_params_subslet_at  ->  the parameter subslet, at the instance
      ->  validity_Proj_at       ->  the case's conclusion

The only hypothesis left along it is `ind_app_arity_spine`, which PCUICIndSpine.v
reduces to `telescope_chain_app`, injectivity of `tProd` for the typed
conversion.

**What remains to do, and it is now bookkeeping rather than a question.**
`PCUICValidity.v`'s `validity_env` has to be restated with `isType Σ Γ T` as its
predicate instead of `validity_global Σ -> isType Σ Γ T`, with the five global
head cases filled in: four from PCUICValidityDecl.v, PCUICValidityCtor.v and
PCUICValidityCase.v, which need nothing, and `type_Proj` by the chain above.
`validity_global` and `validity_mod` then have no clients and can go, and every
consumer that takes `IndParamsStatement` today takes `ind_app_arity_spine`, or
`telescope_chain_app`, instead.

One caution for whoever does it: `isType` is
`∑ s, Σ ;;; Γ |- T : tSort s × wf_sort Σ s`, so feeding the induction hypothesis
to `ind_params_subslet_at` is a projection and not an identity. Trivial, but it
is the kind of step that is easy to assume away when sketching.

Both builds exit 0, and `make checkclosure` still reports nothing actionable.

### 108. Validity has no residue of its own any more

`validity_env` threaded `validity_global Σ` through its own predicate because
the five global head cases could not be done inside PCUICValidity.v. Sections
106 and 107 established that four of them need nothing and the fifth needs only
the induction hypothesis, so the threading is unnecessary. It is gone.

**PCUICValidity.v gains five named statements and a second induction.**
`ValidityConstStatement`, `ValidityIndStatement`, `ValidityConstructStatement`,
`ValidityCaseStatement` and `ValidityProjStatement` say what each case needs;
the last carries the induction hypothesis, `isType Σ Γ (mkApps (tInd ...) args)`,
as its fourth premise, which is exactly what `typing_ind_env`'s `tProj` case
hands over. `validity_env_of` takes the five and runs the same induction with

    env_prop (fun Σ Γ t T => isType Σ Γ T) ...

as its statement: no hypothesis threaded, no `validity_global` anywhere in it.
The old `validity_env` is untouched, so nothing that depends on it moved.

One thing worth recording about the transcription, since it cost a build. Each
case of the old proof ended its `intros` with a token for the threaded
hypothesis, sometimes named `gv` and sometimes an anonymous `_`. Dropping the
named ones is obvious; the anonymous ones are not, and `Rel`, `Sort` and `Prod`
each had one hiding at the end of a run of underscores. The error is
"No product even after head-reduction" at the `intros` line, which names the
symptom and not the cause.

**PCUICValidityFull.v instantiates it**, and the chain closes:

    validity_env_of_arity_spine   : (forall Σ, wf Σ -> ind_app_arity_spine Σ)
                                      -> env_prop (fun _ _ _ T => isType _ _ T) ...
    validity_of_arity_spine       : ... -> Σ ;;; Γ |- t : T -> isType Σ Γ T
    validity_global_of_arity_spine: ... -> validity_global Σ
    validity_global_of_telescope_chain
                                  : (forall Σ, wf Σ -> telescope_chain_app Σ)
                                      -> validity_global Σ

The `type_Proj` case is `validity_proj_of_arity_spine`: project the sort out of
the induction hypothesis, feed it to `ind_params_subslet_at`, feed that to
`validity_Proj_at`. Four lines, and every piece was put in place by sections 106
and 107 precisely so that this step would be a composition rather than an
argument.

**So validity now costs `telescope_chain_app` and nothing else**, one
application step down a telescope over a rigid codomain, which is injectivity of
`tProd` for the typed conversion. Conversion/PCUICTypeShape.v parks the same
fact as `ind_arity_upto_tProd_inv`, PCUICConstructSpine.v as
`ind_telescope_chain_ind`, and section 103 found (G2a) waiting on it as well.
Validity has stopped being a source of debt and become a third consumer of the
one inversion statement.

**What is NOT done, and its cost.** The twelve files that take
`@IndParamsStatement cf Σ` today still take it; swapping them to
`telescope_chain_app` is what would make the headline types show the change.
Two things to know before doing it. The new hypothesis is
environment-quantified, `forall Σ, wf Σ -> ...`, because `env_prop` quantifies
over Σ, where `IndParamsStatement` was taken at one environment; that is not a
problem in practice, since PCUICConvAssembly.v already supplies the
environment-quantified form as `vgp`. And it is twelve files of mechanical
renaming, so it wants to be done in one pass with the headline types checked at
the end rather than piecemeal.

Both builds exit 0 and `make checkclosure` reports nothing actionable.

### 109. The twelve files take `telescope_chain_app`, and `IndParamsStatement` is assumed nowhere

Section 108 left the consumers untouched, so the headline types still said
`IndParamsStatement`. They say `telescope_chain_app_env` now.

**What changed.** Nine `Context (vg : @IndParamsStatement cf Σ)` and four
environment-quantified parameters of the same type became
`@telescope_chain_app_env cf`, the lift of `telescope_chain_app` added beside it
in PCUICIndSpine.v. Each file's `Let gv` now goes through
`validity_global_of_telescope_chain` instead of `validity_global_of_ind_params`,
and PCUICValidityFull.v gained `validity_of_telescope_chain`,
`validity_sort_of_telescope_chain` and `ind_params_of_telescope_chain` so that
the shapes the consumers used are all still available from the new hypothesis.
PCUICConvAssembly.v's `vgp` is the telescope fact directly, and
`assembled_ind_params` is gone: there is nothing left to assemble.

**The headline types.** `conv_check_sym` and `assembled_algo_impl_spec` now show

    PCUICIndSpine.telescope_chain_app_env ->

where they showed `IndParamsStatement` or, two commits ago, a three field
`validity_gaps` record. `make checkclosure` drops from 55 conditional pairs to
46, the nine being the `IndParamsStatement` assumptions that no longer exist.

**One hypothesis did get stronger, and it is worth being explicit.** The old
`IndParamsStatement` was taken at ONE environment; `telescope_chain_app_env` is
`forall Σ, wf Σ -> telescope_chain_app Σ`. That is forced: `validity_env_of` is
an `env_prop`, so it quantifies over environments and so must what feeds it. It
costs nothing in practice, since PCUICConvAssembly.v already supplied the
environment-quantified form and most of these sections' other hypotheses, (O2),
(O14) and the sort facts among them, are environment-quantified already.

**Three snags, all mechanical, recorded because they are the shape this kind of
pass takes.** Eight files needed `PCUICIndSpine` added to their requires, which
`coqdep` confirmed acyclic. Three theorems in PCUICAlgoConvSound.v and one in
PCUICAlgoConvType.v passed `(vg Σ wfΣ)` where the section variable had become
environment-quantified and wanted plain `vg`. And PCUICAlgoConvSym.v has the one
place that genuinely wants the parameter substitution rather than validity,
inside the record eta case; it takes `ind_params_of_telescope_chain vg`, which
is why that corollary exists.

Both builds exit 0.

### 110. Two of the four names are one fact; the other two are a second fact

I said last time that `telescope_chain_app`, `ind_arity_upto_tProd_inv`,
`ind_telescope_chain_ind` and (G2a)'s need were "one fact wearing four names".
**That was wrong**, and reading the four statements says so:

- `telescope_chain_app` and `ind_arity_upto_tProd_inv` both say that a
  conversion chain out of a telescope over a rigid codomain survives ONE
  application step. Same fact.
- `ind_telescope_chain_ind` says something else: that a chain from such a
  telescope to an applied inductive forces the telescope to be exhausted, the
  two inductives to agree and the two spines to have the same LENGTH. It is an
  identification, not a step, and (G2a) wants it strengthened from lengths to
  ENTRIES.

So it is two facts, and only the first pair unifies. That pair is unified now.

**What stood in the way was three inductive families dropping a premise.**
`ctor_spine_type`'s `ct_app`, `arity_reach`'s `ar_app` and `cofix_spine_type`'s
`cs_app` each stepped from `tProd na A B` to `B {0 := a}` with `a` ARBITRARY,
carrying no typing. That is why `ind_arity_upto_tProd_inv` quantified over an
arbitrary `a` and so was strictly stronger than `telescope_chain_app`, which
asks for `Σ ;;; Γ |- a : A` and a sort for the product.

All three now carry both. It costs nothing: every construction of these families
goes through `type_App`, which has both premises in scope, and the three
construction lemmas needed only `eapply ...; [eassumption|eassumption|]` where
they had a direct application. And it is a strict improvement independent of the
unification: a family with more premises on its constructors is SMALLER, so every
residue stated over it, `arity_reach_not_sort` and
`no_ctor_spine_type_at_sort` among them, is WEAKER than it was.

**The derivation is then four lines.** `ind_arity_upto_tProd_inv_of_telescope`
of PCUICRecordEta.v: apply `telescope_chain_app` to get a spine step and a chain
to `B {0 := a}`, then `arity_spine_ind_concl` to see that running a spine down a
telescope over an inductive application lands at a telescope over the same
inductive application, which is what `ind_arity_upto` asks for.
`arity_reach_not_sort_of_telescope` follows, so of the two no-confusion facts
that family was reduced to, only `ind_arity_upto_not_sort` is genuinely its own,
and that one is about SORTS rather than products.

Three incidental things. `arity_spine_ind_concl` and the two syntax lemmas it
uses moved from PCUICConstructSpine.v to PCUICIndSpine.v, beside
`arity_spine_nonbinder` that they use, so that files upstream of ConstructSpine
can reach them. Adding `PCUICIndSpine` to PCUICRecordEta.v's requires exposed a
NAME CLASH: `ind_spine_inversion` is a `Theorem` in PCUICIndSpine.v and a
`Definition` in Conversion/PCUICAlgoConvSound.v, and RecordEta wanted the second,
so its `Context` now qualifies the name. And the audit is unchanged at 46
conditional pairs, since the newly derived statement was already conditional.

**What is NOT unified, and why it cannot be here.** `ind_telescope_chain_ind`
concludes an identification and `telescope_chain_app` concludes a step; neither
implies the other by rewriting. Section 103 showed (G2a) needs the
identification strengthened to entries, which is strictly more than
`ind_telescope_chain_ind` says. So the branch has two inversion facts, not one,
and the second is the one (G2a) and the constructor spine are waiting on.

Both builds exit 0.

### 111. The chain-construction check: every site has the typing, five families drop it

The question was whether all sixteen places that build a `Chain` have the typing
of the endpoints to hand, since that decides whether `cstep` can be strengthened
to carry it and so whether the whnf route to `chain_sort_not_prod` is open
without going through validity. **They all do**, and where they seem not to, the
fact is present one or two constructors up the road.

| site | new endpoint | where its typing is |
|---|---|---|
| `PCUICConstructSpine.v:264` | `type_of_constructor` | `validity_Construct`, which needs nothing |
| `PCUICConstructSpine.v:280` | `B` | `cat_cumul`'s own premise, ALREADY carried |
| `PCUICRecordEta.v:493` | the arity | dropped by `ar_arity`; present at both roots |
| `PCUICRecordEta.v:495` | `Y` | dropped by `sort_cstep` and `ar_step`; present at `type_Cumul` |
| `PCUICIndSpine.v:598` | `B` | dropped by `ct_conv`; present at `type_Cumul` |
| `PCUICPiInjectivity.v:190` | the redex | built explicitly by `cumul_beta_to_tProd` |
| `PCUICPiInjectivity.v:287` | `B` | dropped by `ct_conv`; present at `type_Cumul` |
| `PCUICPiInjectivity.v:655` | `tSort (sort_of_product s1 s2)` | `type_Sort`, from `wf_sort` |
| `PCUICPiInjectivity.v:658` | `B` | `type_Cumul`'s second premise |
| `PCUICPiInjectivity.v:691` | `tSort s` | inside `is_irrelevant`, which IS a typing at a sort |
| `Conversion/PCUICWhnfTypeShape.v:444` | `B` | dropped by `cs_conv`; present at `type_Cumul` |
| `Conversion/PCUICTypeShape.v:291` | the arity | dropped by `ind_arity_upto_intro` |
| `Conversion/PCUICTypeShape.v:329` | `B` | dropped by `ct_conv`; present at `type_Cumul` |
| `Conversion/PCUICTypeShape.v:352` | `tSort a` | the OTHER chain argument carries it |
| `Conversion/PCUICTypeShape.v:386` | `lift0 (S n) decl.(decl_type)` | the context's `wf_local` |
| `Conversion/PCUICTypeShape.v:388` | `B` | `type_Cumul`'s second premise |

**The pattern is the one section 110 fixed, and it repeats.** Every chain is
built, ultimately, out of a typing derivation, and at the two places a chain can
grow, `type_Cumul` and `type_App`, the typing of the new endpoint is a PREMISE of
the rule: `type_Cumul` carries `Σ ;;; Γ |- B : tSort s` outright. What loses it is
the intermediate families:

- `cstep` itself, `∑ T, cumulSpec0 typing Σ Γ Cumul X Y T`, keeps the type index
  and drops both typings;
- `ctor_spine_type`'s `ct_conv` and `cofix_spine_type`'s `cs_conv`;
- `arity_reach`'s `ar_arity` and `ar_step`, and `sort_cstep` under it;
- `ind_arity_upto_intro`.

**And one family already does it right**, which is worth noting because it shows
the convention exists: `construct_app_type` of PCUICConstructSpine.v carries
`Σ ;;; Γ |- tProd na A B : tSort s`, `Σ ;;; Γ |- a : A` and
`Σ ;;; Γ |- B : tSort s` on `cat_app` and `cat_cumul`. That is the model, and the
site at line 280 is the only one of the sixteen that needs nothing done to it.

**Two sites that looked like counterexamples are not.** `PCUICPiInjectivity.v:691`
builds `chain_nil` at `tSort s` with no typing in scope, but its hypothesis is
`is_irrelevant typing Σ Γ (tSort s)`, which unfolds to
`∑ s', Σ ;;; Γ |- tSort s : tSort s' × isSortRel s' Irrelevant`, so the typing is
inside it. `Conversion/PCUICTypeShape.v:352` builds `chain_nil` at `tSort a` and
passes a second chain from the same point, so a strengthened `Chain` would supply
the endpoint typing through that argument, provided the strengthening exposes
endpoint typings as projections. That is a constraint on HOW to strengthen, not
an obstruction.

**So the route is open**, and the cost is five families plus `cstep`, each
gaining premises its constructions already have, in the style of section 110.
What that buys is that `Chain` supports normalization without
`cumulSpec0_typing`, hence without `cumul_typing_gaps`, hence without validity,
which is what breaks the circle: validity is now `telescope_chain_app`, and
`telescope_chain_app` implies `chain_sort_not_prod`.

**What it does NOT buy.** Breaking the circle only makes the whnf argument
ADMISSIBLE. The argument itself, that a conversion preserves the head kind of the
weak head normal form, still has to be proved, by the `(Acc cored, size)` measure,
and its hard case is `cumul_App` with lambda heads, which needs the substitution
congruence. That is the same measure `NeutralAtProdStatement` was proved by, so it
is not new territory, but it is a theorem and not a rearrangement. And the owner's
recorded position is that inversion here is reached by extending `compare_term`
with eta and proof irrelevance and reproving that `cumulAlgo_gen` coincides with
`cumulSpec`; the head-kind invariant is essentially that coincidence at the head
layer, so proving these three facts one at a time may duplicate that work.

### 112. The (O8) cost of injectivity rules, checked: cheaper than I said, and for a reason I had missed

The proposal is to add injectivity of sorts, Pi and inductive types to
`cumulSpec0` as RULES instead of proving them admissible. I estimated the
completeness side at "one inversion each" and flagged that estimate as the only
part I had not verified. Checked now, and it holds, but **my stated reason for
doubting it was wrong** and the correction is the useful part.

**What I feared.** That each (O8) case would have to rule out `cd_PI`,
`cd_eta_fun` and `cd_eta_record` as alternative ways to derive the premise
algorithmically, and that those three escapes need exactly the three negative
facts the proposal cannot supply, `tProd_not_irrelevant`, `tProd_not_at_prod` and
`tProd_not_at_ind` of PCUICPiInjectivity.v.

**Why that is wrong.** All three candidate rules conclude at a SORT index:
`cumul_Prod` at `tSort (Sort.sort_of_product s1 s2)`, `cumul_Sort` at a sort,
`cumul_Ind` at the declaration's own type. With a sort index, `cd_eta_fun` (whose
index must be a product) and `cd_eta_record` (whose index must be an applied
inductive) are excluded SYNTACTICALLY, by `mkApps_tSort_inv`, and `cd_PI` needs
only "a sort is not irrelevant", which is `no_sort_at_sProp` and is already
assumed all over this development. The three negative facts are needed when the
index is ARBITRARY, which is PCUICPiInjectivity.v's setting, not this one.

**And the inversions are already there, all unconditional.**
Conversion/PCUICAlgoConvProps.v has `conv_whnf_tSort_inv` and
`conv_check_tSort_inv`, `conv_whnf_tProd_inv` and `conv_check_tProd_inv`, and
`conv_whnf_mkApps_tInd_inv`, every one of them `Proof using Type`, that is with
no hypothesis at all. Each returns the corresponding `cd_*` rule's data plus two
escapes: a reflexive disjunct (`u = ...`), which `AlgoReflStatement` covers, and
`is_irrelevant typing Σ Γ (tSort S)`, which `no_sort_at_sProp` covers. Both are
already on the bill.

So an (O8) case for an injectivity rule is: apply the existing inversion, kill the
irrelevance disjunct with `no_sort_at_sProp`, handle the reflexive disjunct with
`AlgoReflStatement`, and re-index with (O4) if the sorts differ. **No new debt.**

**One gap.** There is no `conv_check_mkApps_tInd_inv`: the whnf-layer inversion
for applied inductives exists, its checking-layer lift does not, while Pi and Sort
both have theirs. By analogy with `conv_check_tProd_inv`, which is five lines
(`depelim`, two `red_typed` lemmas to see that neither the sort index nor the
subject steps, then the whnf inversion), it is a small piece of work, and it is
the only thing the three cases need that is not already in the tree.

**What this does and does not settle.** It settles that the completeness side is
cheap, which was the open part of the estimate. It does not change the rest of
section 111's assessment: `cumulSpec0_typing` still grows from 58 halves to 64
and that is where the proof work lands; the negative facts, `chain_sort_not_prod`
and the other two, are still untouched by the proposal, since a constructor
cannot prove a non-derivability; and the spec still stops being generated by
congruence and computation, which is what makes its adequacy readable today.

### 113. DECISION: injectivity of type constructors stays ASSUMED, confluence deferred

The owner's decision on the question sections 111 and 112 explored: do not add
injectivity to `cumulSpec0` as rules. Injectivity of type constructors stays an
assumption, and whether it can be proved from confluence is left for later.

Two things from the exploration are worth keeping, since they are what makes the
decision cheap to revisit. The proposal would have come to ONE rule, or two with
the codomain, not three: only `cumul_Prod`'s content is a conversion and so
invertible by a constructor, while `cumul_Sort` and `cumul_Ind` carry theirs in
side conditions (`compare_sort`, `cmp_universe_instance`), which no constructor
can conclude at. And the completeness cost would have been small, since the
premise's type index is a sort and `conv_check_tProd_inv` is already proved
unconditionally.

**The target list for a future confluence proof**, counted by hypothesis site:

| statement | where | sites |
|---|---|---|
| `telescope_chain_app`, and its lift `telescope_chain_app_env` | PCUICIndSpine.v | 3 + 18 |
| `arity_reach_not_sort` | PCUICRecordEta.v | 5 |
| `ind_telescope_chain_ind` | PCUICConstructSpine.v | 2 |
| `no_prod_chain_to_sort` | Conversion/PCUICWhnfTypeShape.v | 2 |
| `sort_chain_leq` | Conversion/PCUICWhnfTypeShape.v | 1 |

Five names, thirty-one sites. `arity_reach_not_sort` is not independent: section
110's `arity_reach_not_sort_of_telescope` derives it from
`ind_arity_upto_not_sort` and `telescope_chain_app`, so a confluence argument that
closes the first two closes it. The names NOT in the list are the ones that are
stated but assumed nowhere, `ind_arity_upto_tProd_inv` (derived since section
110), `chain_sort_not_prod`, `chain_sort_not_ind`,
`chain_from_sort_not_irrelevant`, `sort_types_join` and `chain_sorts_unique`; they
are analysis, not debt.

Each of the five splits into a positive half, injectivity proper, and a negative
half, no confusion. Confluence gives both at once, which is exactly why it is the
route worth trying and why adding rules was not: a constructor can only supply the
positive half.

### 114. `cn_App` is discharged, and it never needed injectivity of the SPECIFICATION

Section 102 recorded `cn_App` as waiting on "injectivity of `tProd` for the
algorithmic comparison, the same fact (O4) is down to". That reading was too
pessimistic, and the correction is worth having because it is the same
distinction section 112 turned on.

**Injectivity of `tProd` for the ALGORITHMIC relation is free.** The algorithmic
system is syntax-directed, so `conv_check_tProd_inv` of
Conversion/PCUICAlgoConvProps.v proves it outright, `Proof using Type`, under no
hypothesis at all. What is open is injectivity for the SPECIFICATION, which is
what `telescope_chain_app` carries. `cn_App` needs only the first.

`refl_ne_app` therefore assembles from pieces the section already had. The
recursion gives the head's inferred type `C`; `conv_ne_subject_typed` types the
head at it; (O14) relates `C` to the product that inversion of `tApp` supplies;
`conv_check_tProd_inv` turns that into "`C` reduces to a product, and the two
domains are compared"; `cnw_red` lifts the `~N` to the `~W` the rule wants.

**Two disjuncts, and they differ only in where the argument's reflexivity
lands.** If the inferred type is the very product inversion gave, `hRefl` applies
at the right domain and there is nothing to do. If it is another product, (O4)
moves the reflexivity along the domain comparison, whose target is typed by (O3)
composed with `cumulSpec0_typing`. The third disjunct is `cd_PI`'s escape, and it
dies for the reason section 112 identified: the type index is a SORT, so
`no_sort_at_sProp` closes it.

Its closed type carries nothing new. Every hypothesis is already on (O8)'s bill:
`cumul_typing_gaps`, the three (O2) gaps, (O2) itself, the five progress
residues, `telescope_chain_app_env`, `no_sort_at_sProp`,
`RelSortUniqueStatement`, `arity_reach_not_sort`, the two telescopes,
`record_eta_ctor_spine`, (O14), the three re-indexings, `NeTypeEqAlgoStatement`,
and the two halves of reflexivity itself.

So the neutral half of reflexivity is SIX of seven. `cn_Case` alone is left, and
it is blocked on nothing the others were: it wants the scrutinee's `~W` premise
in both directions and reflexivity of `cumul_predicate` and `cumul_branches`. It
is the largest of the seven, not the hardest.

Counting both halves, reflexivity now has eleven of its thirteen cases exhibited,
`cd_Ind`, `cd_Construct`, `cd_CoFix` and `cn_Case` being what remain. The first
three are the spine species that section 101 flagged: they want a type for every
argument of a spine, which is a `typing_spine` this build does not have.

Both builds exit 0 and `make checkclosure` reports nothing actionable.

### 115. The `cn_Case` check: one statement does NOT serve both branches

The question was whether the reflexivity branch of `cn_Case` can be built from
`CaseSymStatement`, which symmetry already parks, so that one statement serves
two branches the way `sort_chain_leq` came to serve `cd_Sort` and `cd_Prod`. It
cannot, and the reason is a difference in kind rather than in strength.

`CaseSymStatement` **consumes** a `cn_Case` derivation and returns the swapped
one together with a comparison of the two inferred types. Reflexivity has no
`cn_Case` derivation to consume: it has to build the first one. So the symmetry
statement is unusable there whatever its strength.

**What reflexivity actually needs**, spelled out, is the scrutinee premise at the
type the predicate PINS:

    Σ ;;; Γ ⊢ c ~W[Conv] c ▹ mkApps (tInd ci.(ci_ind) p.(puinst))
                                    (p.(pparams) ++ indices)

while the recursion delivers `c ~N[Conv] c ▹ C` for the type IT infers, and
`cnw_red` can only reduce `C` to its weak head normal form. So the missing fact
is that the whnf of a neutral's inferred type EQUALS any whnf type it has. That
is uniqueness of types for neutrals up to weak head normal form, which is
principality together with no confusion, strictly stronger than (O14), which
only compares two types of a neutral.

It is also strictly stronger than `NeutralIndTypeStatement`, which `cn_Proj`
uses: that one gives the head and the ARITY of the inferred type and a typing of
the subject at it, and `cn_Proj` survives on that because its own conclusion type
is existential in the instance and the arguments. `cn_Case`'s is not.

**Two lemmas checked along the way, neither of which helps.**
`conv_check_whnf_type_unique` determines the whnf of ONE given type, not the
whnfs of two types of the same term. `NeutralIndTypeStatement` stops at head and
arity by design, because that is all `cn_Proj` needed.

**So the real choice is the one the owner's instinct pointed at.** `cn_Case` is
the only `cn_*` rule whose type is pinned rather than inferred: `cn_Rel` reads it
off a typing premise, `cn_App` computes `B {0 := a}`, `cn_Proj` quantifies over
the instance and the arguments. Making `cn_Case` uniform with them, by
quantifying the scrutinee premise over the instance and parameters it infers and
relating those to `p`'s, is what would let the recursion's own output be used.

The conclusion type does not obstruct this: `mkApps ptm (indices ++ [c])` mentions
`p` and `indices` and NOT the scrutinee's instance or parameters, so loosening the
premise costs nothing there. What it does cost is (O3): `cumul_Case` in the
specification pins the scrutinee's type to `p`'s spine, so rebuilding it from a
loosened `cn_Case` needs the scrutinee comparison re-indexed, which is (O4) and
(O10) work.

That is the trade to weigh: loosen the algorithmic rule and pay at (O3), or park a
new statement, uniqueness of neutral types up to whnf, which is not the one
symmetry already pays for.

### 116. Can typing premises in `cumulSpec0` make presupposition validity-free? Partly, and the limit is a principle

Your suggestion, checked by implementing it. The answer is that it works for
two of the five places validity enters, is BLOCKED for the other three, and
the thing that blocks it turns out to be the reason the mirror convention
exists in the first place.

**Where validity enters presupposition.** `cumulSpec0_typing` of
PCUICCumulTyping.v is proved modulo `cumul_typing_gaps`, whose first field is
`validity_global`, and that field is consumed in exactly five places:

- the LEFT halves of `cumul_beta` and `cumul_zeta`, which need the codomain
  sorted in order to apply `type_App` and `type_LetIn` plus one `type_Cumul`;
- the RIGHT halves of `cumul_Lambda` and `cumul_LetIn`, which need the sort of
  the product the conclusion is at, to retype the primed side;
- `cumul_Proj`, which needs the sort the two projection types are compared at.

**The pilot, on `cumul_Lambda`, your own example.** Adding
`typing Σ (Γ ,, vass na ty) codom (tSort s2)` to the rule does exactly what you
predicted: `PCUICValidity.cumul_Lambda_right` already takes that premise and is
already proved, so the presupposition case closes by calling it instead of
`cumul_Lambda_right_validity`, and validity is gone from that case. The change
carried cleanly through `cumulSpec0_ind_all`, `convSpec0_ind_all`,
`cumulSpec0_rect`, the combined `typing_cumulSpec0_ind` of PCUICCumulSize.v,
the derivation-size function, and the stability files for renaming,
instantiation, context conversion and free variables. In each of those the new
premise is the old one transported by the same operation, which is what those
files are for.

**Where it stops.** `Typing/PCUICUnivInstanceCongr.v` rebuilds EVERY rule of
`cumulSpec0` from the corresponding TYPING derivation: it is the typed
universe-instance congruence, and it is what `cumul_Const`'s right half needs
in the presupposition proof. At its `type_Lambda` case the available data is
`lift_typing typing Σ Γ (j_vass na A)` and `Σ ;;; Γ ,, vass na A |- t : B`, and
that is all `type_Lambda` has. There is no sort for `B`, and no induction
hypothesis gives one, `B` not being a subterm that the induction types.
Getting it there means validity at a strict subterm, hence validity proved
simultaneously with the congruence, hence validity's own residue. So the
change RELOCATES the dependency instead of removing it, and the file it
relocates it into is upstream of the one it was removed from.

**The principle, which is the useful part.** The enrichment is free exactly
when the corresponding `type_*` rule ALREADY carries the same data, because
the universe-instance congruence has to rebuild each conversion rule out of
that typing rule's premises and nothing else. `cumul_App` is the positive
case: it carries `Σ ;;; Γ |- tProd na A B : tSort s` and so does `type_App`,
which is why that premise costs nothing anywhere. `cumul_Lambda`,
`cumul_LetIn` and `cumul_Proj` are the negative cases: `type_Lambda` and
`type_LetIn` do not sort their codomains and `type_Proj` does not sort the
substituted projection type.

So the standing convention, repair `cumulSpec0` by mirroring the corresponding
`type_*` rule, is not a matter of taste. It is forced: going beyond the mirror
makes the universe-instance congruence unprovable without validity, and going
below it makes presupposition unprovable without validity. The mirror is the
fixed point.

**What is still worth doing, and what it buys.** Two of the five uses are not
blocked. No typing rule produces a redex, so
`Typing/PCUICUnivInstanceCongr.v` never builds `cumul_beta` or `cumul_zeta`, a
grep confirms it contains neither; their other construction sites are the
stability files, which transport, and PCUICValidity.v, PCUICRecordEta.v,
PCUICValidityCase.v, PCUICFirstorder.v and PCUICPiInjectivity.v, where the
body in question is a sort already or is typed on the spot. Enriching those
two rules with the codomain's sort removes two of the five validity uses at no
cost, and it is a faithful move by the criterion above, since there is no
`type_*` rule to be below.

It does not break the cycle. With `cumul_Lambda`, `cumul_LetIn` and
`cumul_Proj` still needing it, presupposition still needs validity, validity
still needs `IndParamsStatement` at its projection case, and that still needs
the parameter subslet, hence one application step down a telescope over a
rigid codomain. Everything continues to funnel into that one statement, and
this investigation is a second, independent confirmation that it is the right
place to spend effort: it is not merely one of five parked facts, it is the
only thing between this branch and a validity-free presupposition, which is
what the reference's architecture needs.

Nothing was committed to the code. The pilot was reverted, the tree is
unchanged, and the decision recorded here is: mirror the typing rules, enrich
`cumul_beta` and `cumul_zeta` only, and do not enrich the congruences.

### 117. `cumul_beta` and `cumul_zeta` carry the body's type sort: two of the five validity uses are gone

Section 116's criterion says the enrichment is free for a rule that no
`type_*` rule has to be rebuilt into. The two redex rules are exactly those,
and this is the change.

**What the rules say now.** `cumul_beta` gains `typing Σ (Γ ,, vass na A) B
(tSort sB)` and `cumul_zeta` gains `typing Σ (Γ ,, vdef na a A) B (tSort sB)`,
in each case the sort of the type the body is typed at.

**What it buys.** The left halves of cases 17 and 18 of
`PCUICCumulTyping.cumulSpec0_typing` no longer touch validity. At `cumul_beta`
the half is `type_App`'s paranoid premise `Σ ;;; Γ |- tProd na A B : tSort s`,
which `type_Prod` now builds from the rule's own two premises; at `cumul_zeta`
it is `type_LetIn` followed by one `type_Cumul` along a nested zeta step, and
both the step's second premise and `type_Cumul`'s sort come from the new
premise and `substitution_let`. So `(G1)` is consumed in three places rather
than five, and the per-case table in that file now reads `closed closed` for
both rules.

**What it cost.** Nothing that needed a new hypothesis. The construction sites
divide into three kinds, and each was already carrying what the premise wants:

- the stability files transport it, as they transport every other premise:
  `Typing/PCUICRenameTyp.v`, `PCUICInstTyp.v`, `PCUICContextConversionTyp.v`,
  `PCUICUnivSubstitutionTyp.v` and `Conversion/PCUICOnFreeVarsSpec.v` each
  needed one more induction-hypothesis application, built the same way as the
  body's;
- the sites where the body's type is literally a sort supply `type_Sort`:
  `PCUICValidity.v` twice, `PCUICValidityCase.v`, `PCUICRecordEta.v`,
  `Conversion/PCUICSortRelevance.v` and `PCUICPiInjectivity.v`, the last being
  the beta-redex counterexample of section 111, whose product is closed and
  sorted on the spot;
- the sites that already had validity in hand pass what they already
  destructed: `Conversion/PCUICAlgoConvSound.v` and
  `Conversion/PCUICWhredSR.v` both obtain the body's type at a sort from
  `validity_mod` two lines above the rule they build, so the premise is free
  there and their validity use is unchanged.

Two further places needed the premise mirrored rather than supplied.
`Conversion/PCUICAlgoConvSubst.cumulSpec0_beta_app`, the beta detour used at
three arguments, gained it as a hypothesis and its four call sites pass either
the sort typing they already build or the `hT` already in scope. And
`complete_beta` and `complete_zeta` of Conversion/PCUICAlgoConvComplete.v,
which are the (O8) cases for these two rules, gained it too: the
specification's rule is now smaller, so the completeness direction gets the
premise handed to it and only has to pass it on.

Also touched, mechanically: the three induction principles of
PCUICCumulativitySpec.v, the combined `typing_cumulSpec0_ind` of
PCUICCumulSize.v, and the derivation-size function, where both new premises
are counted in the measure exactly as `cumul_App`'s typing premise already
was.

**What it does not buy.** The cycle stands. `cumulSpec0_typing` still consumes
validity at `cumul_Lambda`, `cumul_LetIn` and `cumul_Proj`, and section 116
explains why those three cannot be treated this way: they are congruences, and
`Typing/PCUICUnivInstanceCongr.v` must rebuild each one out of the
corresponding `type_*` rule's premises, which do not include the sort. So
presupposition still needs validity, validity still needs
`IndParamsStatement` at its projection case, and that still needs one
application step down a telescope over a rigid codomain.

`checkclosure` is unchanged at 2 structural and 46 conditional pairs, which is
right: no statement left or entered the census, only the number of places one
field of a record is read.

### 118. `cumul_Lambda` and `cumul_LetIn` carry the codomain's sort: the two congruence uses of validity move, and the specification shrinks

Section 116 classified these two rules as the NEGATIVE cases of the mirror
principle: `type_Lambda` and `type_LetIn` do not sort their codomain, so
`Typing/PCUICUnivInstanceCongr.v`, which has to rebuild every rule of
`cumulSpec0` out of the corresponding typing derivation, cannot produce the
premise for free. The owner asked for the change anyway. It is done, the tree
builds, and this is the accounting.

**What the rules say now.** `cumul_Lambda` gains `typing Σ (Γ ,, vass na ty)
codom (tSort s2)` and `cumul_LetIn` gains `typing Σ (Γ ,, vdef na t ty) codom
(tSort s2)`. In both cases that is the sort of the type the two bodies are
compared at, and it is exactly the premise `cumul_Lambda_right` and
`cumul_LetIn_right` of `PCUICValidity.v` already took.

**What it buys, and it is more than the case count.** Cases 10 and 12 of
`PCUICCumulTyping.cumulSpec0_typing` are now validity-free: the right halves
call `cumul_Lambda_right` and `cumul_LetIn_right` directly instead of their
`_validity` wrappers. Only case 14 (`cumul_Proj`) still reads validity in that
file directly. Downstream, the two (O8) cases `complete_Lambda` and
`complete_LetIn` of `Conversion/PCUICAlgoConvComplete.v` lost their `hValid`
use as well: the product's sort is now `type_Prod` applied to the rule's own
two premises, and the let-in type's sort is `type_LetIn_sort` applied to the
new one, where both used to destruct validity at the term the rule concludes
about. Taken with section 117, four of the original five direct validity uses
in presupposition are gone, and the specification is smaller in the sense that
matters for the specification-implies-algorithm direction: fewer premises that
the algorithmic side has to reconstruct.

**What it cost, stated plainly.** `Typing/PCUICUnivInstanceCongr.v` now takes
validity. Its `type_Lambda` and `type_LetIn` cases destruct
`validity_mod gv ht` at the rule's body premise and feed the resulting sorting
to the new premise, after `typing_subst_instance` and `subst_instance_cons`.
Both destructs have to happen BEFORE the `eapply`, since the sort is otherwise
an existential out of scope of the variable that instantiates it.

**The cost is bigger than expected, and this is the part worth reviewing.**
The hypothesis that file needs is NOT `validity_global Σ`. Three rules read a
global declaration (`cumul_Ind`, `cumul_Construct`, `cumul_Const`) and they
close their right halves through `typing_univ_instance_congr_decl`, which
instantiates that file's section at the DECLARATION's own universe context,
not at the ambient one. Validity at one universe declaration says nothing
about validity at another. So the hypothesis has to be the
environment-quantified one, and the development already has it: the lift
`telescope_chain_app_env := forall Σ, wf Σ -> telescope_chain_app Σ` of
`PCUICIndSpine.v`, which is what every file in `Conversion/` already carries
and from which `PCUICValidityFull.validity_global_of_telescope_chain` proves
`validity_global` at any well formed environment. Consequences:

- `Typing/PCUICUnivInstanceCongr.v` takes `Context (vg :
  @telescope_chain_app_env cf)` and defines `gv : validity_global Σ` from it
  locally, so nothing in the body changed shape. It requires `PCUICValidityFull`
  now; there is no cycle, since that file's transitive dependencies contain
  neither `PCUICUnivInstanceCongr` nor `PCUICCumulTyping`.
- `typing_univ_instance_congr_decl` takes the same hypothesis and passes it
  down. Its four call sites (three in `PCUICCumulTyping.v`, one in
  `Conversion/PCUICSymAudit.const_univ_congr_of_completeness`) pass it.
- The field `cumul_typing_gaps.gaps_validity` changed type, from
  `validity_global Σ` to `@telescope_chain_app_env cf`, and a derived
  accessor `gaps_validity_at` reads `validity_global Σ` off it. This is not a
  new assumption in the development: nothing constructs a
  `cumul_typing_gaps` anywhere, every client assumes it, and every one of
  those clients already had `telescope_chain_app_env` in scope as a separate
  hypothesis. But it IS a strictly stronger field, and someone who eventually
  discharges the record for a concrete environment will have to discharge the
  quantified form. `checkclosure` still reports 2 structural and 46
  conditional pairs, because no statement entered or left the census.

**Decision recorded.** The trade was taken on the owner's instruction, and the
reason to keep it is the one above: the total number of validity uses in
presupposition does not drop, it moves, but `cumulSpec0` gets smaller, and a
smaller specification is the thing (O8) has to reconstruct. The reason someone
might want to reverse it is also above: `gaps_validity` is now quantified over
universe declarations.

Also touched, mechanically: the three induction principles of
`PCUICCumulativitySpec.v`, `typing_cumulSpec0_ind` and the derivation-size
function of `PCUICCumulSize.v` (both new premises counted in the measure the
way `cumul_App`'s typing premise was), the five stability files
`Typing/PCUICRenameTyp.v`, `PCUICInstTyp.v`, `PCUICContextConversionTyp.v`,
`PCUICUnivSubstitutionTyp.v` and `Conversion/PCUICOnFreeVarsSpec.v`, and the
`cumul_LetIn` application inside `cumul_LetIn_right`'s own proof.

### 119. `cumul_Proj` carries its conclusion type's sort: presupposition reads validity nowhere directly

This is the last of the five. `cumul_Proj` gains
`typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s)`,
the sort of the type the rule concludes at, which is exactly what case 14 of
`PCUICCumulTyping.cumulSpec0_typing` used to read off validity for the second
premise of its `type_Cumul` step and for `(G5)`, the substitution congruence
on the projection's type.

**What it buys.** No case of `cumulSpec0_typing` reads validity directly any
more. `(G1)` is consumed only by the three rules that read a global
declaration, cases 5, 6 and 8, and only through
`Typing/PCUICUnivInstanceCongr.typing_univ_instance_congr_decl`. Case 14 is
now `(G5)` alone, and the per-case table says so.

**What it cost, site by site.** Four kinds of construction site, as with the
previous two sections:

- the stability files transport the premise the way they transport the
  conclusion type, since it IS the conclusion type: `Typing/PCUICRenameTyp.v`
  and `PCUICInstTyp.v` rewrite it by the same `e` they prove for the
  conclusion, `PCUICUnivSubstitutionTyp.v` by the same two
  `subst_instance_subst` / `subst_instance_two` steps, and
  `PCUICContextConversionTyp.v` by the typing induction hypothesis. In
  `Conversion/PCUICOnFreeVarsSpec.v` the premise is simply skipped;
- `Typing/PCUICUnivInstanceCongr.v` was already given validity in section 118,
  so its `type_Proj` case builds `type_Proj` and destructs `validity_mod`
  exactly as the `type_Lambda` and `type_LetIn` cases do. Free;
- `Conversion/PCUICAlgoConvComplete.complete_Proj`, the (O8) case for the
  rule, takes the premise as a hypothesis and passes it on: the
  specification hands it over, so the completeness direction only forwards it;
- the two places that build `cumul_Proj` from an ALGORITHMIC derivation are
  the real cost, and both are in `Conversion/PCUICAlgoConvSound.v`.

**The two soundness sites, and the one refactor they forced.** In
`whred1_cumulSpec_gen`'s `wh_proj_c` case validity is already a hypothesis and
the scrutinee's typing is a premise of `type_Proj`, so the sort is three lines.
In `algo_impl_spec_all`'s `cn_Proj` case, which is (O3), neither is at hand:
the algorithmic rule `cn_Proj` carries `declared_projection` and the parameter
count and nothing else. What was needed is the scrutinee's typing, and that is
`conv_ne_whnf_subject_typed`, which was already PROVED, but in
`Conversion/PCUICAlgoConvEta.v`, downstream of the soundness file.

Rather than restate it, it was MOVED, together with `conv_ne_subject_typed`,
`conv_check_subject_typed` and `red_typed_cumulSpec0_conv`, into
`Conversion/PCUICAlgoConvProps.v`, where the rest of the basic properties of
the four judgements live and where `retype_along_red` (which their proofs use)
already is. They are now stated at the AT-form of (O2),
`Whred1CumulSpecAtStatement Σ`, which is all their proofs ever used;
`retype_along_red` and `red_typed_cumulSpec0` gained `_at` variants and are
one-liners over them. That matters because soundness PROVES (O2) for its own
environment, as `whred1_cumulSpec`, from validity's residue and the three
reduction obligations, so it can supply the AT-form and does not have to
assume the environment-quantified one. The four call sites in
`PCUICAlgoConvEta.v` and `PCUICAlgoConvComplete.v` now pass `(hO2 Σ wfΣ)`.

So (O3) does not gain an assumption: it gains a dependence on its own already
proved (O2), plus validity, which its section already carries as `gv`.

**What the five sections together have done.** `cumulSpec0` now carries the
sort of the relevant type at `cumul_beta`, `cumul_zeta`, `cumul_Lambda`,
`cumul_LetIn` and `cumul_Proj`, which are exactly the rules where the
corresponding `type_*` rule does not sort it. Presupposition needs validity
only at the three declaration rules, through the universe instance congruence.
The specification is bigger by five premises and the presupposition proof is
smaller by five appeals to validity, which is the trade the owner proposed and
which is worth taking because it is the SPECIFICATION that the algorithmic
direction has to reconstruct.

`checkclosure` is unchanged at 2 structural and 46 conditional pairs. Both
builds exit 0; no `admit`, no `Admitted`, no new axiom.

### 120. Saturating `type_Proj` makes VALIDITY a theorem

This is the owner's idea: saturate the premises of some rules of `typing` and
of `cumulSpec0` so that validity and `cumulSpec0_typing` stop needing each
other. It works, and it turns out not to need a mutual induction at all. One
rule suffices.

**The change.** `type_Proj` gains the premise

    Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s

exactly as `type_App` already carries `Σ ;;; Γ |- tProd na A B : tSort s`, and
exactly as `cumul_Proj` gained it in section 119. `cn_Proj` gains it too,
because the seven rules of `conv_ne` are supposed to carry exactly the
premises of the matching rule of `typing`, which is what makes
`conv_ne_subject_typed` go through with nothing new; `cn_App` already carries
its mirror for the same reason.

**What it buys.** `PCUICValidity.validity_env_of` used to take five named case
statements as arguments. Four of them were proved; the fifth,
`ValidityProjStatement`, was `type_Proj`, reduced in `PCUICValidityProj.v` to
`IndParamsStatement` and so to `telescope_chain_app_env`. That case is now one
step, `has_sort_isType` on the rule's own premise, so `validity_env_of` takes
FOUR arguments and `PCUICValidityFull.validity_global_of` and `validity_full`
take NONE. **Validity is a theorem of this branch.**

Everything that only ever wanted validity stops paying for it:

- `Typing/PCUICUnivInstanceCongr.v` had been given `telescope_chain_app_env` in
  section 118, for the two cases whose `cumulSpec0` counterpart is sort-pinned
  where the typing rule is not. It now defines validity locally from the
  theorem and takes no hypothesis, and `typing_univ_instance_congr_decl` loses
  the argument it had grown.
- `cumul_typing_gaps` loses its first field. The record has NINE fields, and
  `cumulSpec0_typing` reads validity in no case at all, directly or
  indirectly: the five rules that needed a sort (`cumul_beta`, `cumul_zeta`,
  `cumul_Lambda`, `cumul_LetIn`, `cumul_Proj`) all carry it themselves, which
  is what sections 116 to 119 were doing.
- `PCUICCongrRight.v`, `PCUICConstructSpine.v` and `PCUICIotaTyping.v` assumed
  `validity_global` and now apply the theorem. `checkclosure` found all three
  and is the reason they were fixed; it is back to reporting nothing, with the
  conditional-pair census down from 46 to 43.
- Three proofs whose `type_Proj` case computed by hand what the new premise
  states are shorter by that case: `Typing/PCUICClosedTyp.typecheck_closed`,
  `PCUICWfUniverses.wf_types` and
  `PCUICAbstractInstance.subst_abstract_instance_id` all close it with the
  head tactic they already had.

**What it does NOT buy, and this is the part to review.**
`telescope_chain_app_env` does not go away. It stops being validity's residue,
but it is still what a file needs when it BUILDS a projection typing at an
instance it was not handed: `PCUICRecordEta.type_projections` (which projects
a record scrutinee at every field), `Conversion/PCUICAlgoConvComplete`'s
`refl_ne_proj` and `complete_Proj` (which build a `cn_Proj` at a NEW universe
instance and parameter spine), and the assemblies that feed them. Those now
take `PCUICValidity.ValidityProjStatement` instead of `validity_global`, which
is the same fact narrowed to the projection case, and derive it from `vg`
through `validity_proj_of_arity_spine`. So the Conversion layer still carries
`vg`; what it no longer carries is a validity obligation.

Two open statements were strengthened to return one more thing, in both cases
the type the saturated rule now asks for at the RIGHT-hand side:

- `(G5)` `ConvSubstProjStatement` also returns
  `Σ ;;; Γ |- subst0 (c' :: List.rev args) pty : tSort s`, which
  `cumulSpec0_typing`'s case 14 and `whred1_sr_gen`'s `wh_proj_c` need to
  build `type_Proj` at `c'`;
- `SymProjTyStatement`, the `cn_Proj` residue of (O5), also returns the
  swapped projection type at its sort, which symmetry needs to build `cn_Proj`
  at the swapped scrutinee, spine and instance.

Neither is extra debt in substance: both follow from validity once the
substitution is known to be one, which is the same fact they already park.

**The honest objection.** This changes `typing`, the object of study. The new
premise is admissible (validity holds), so the saturated relation and PCUIC's
coincide; but admissibility is exactly what this branch cannot prove, since it
rests on `telescope_chain_app`. So the debt has changed shape rather than
disappeared: before, every theorem about conversion was conditional on
validity; now the theorems are unconditional and the relation they are about
is a priori a subrelation of upstream's. The development already accepts this
trade at `type_App`, whose paranoid premise is upstream MetaCoq's own, and the
safechecker can compute the new premise wherever it infers a projection, so
nothing is lost operationally. It is recorded here so the choice is visible
rather than buried in a rule.

**The sweep, done.** `telescope_chain_app_env` is now assumed NOWHERE. Every
hypothesis that carried it has been narrowed to what the file actually needs:

- eight files (`Conversion/PCUICAlgoConvSubst`, `PCUICAlgoConvTrans`,
  `PCUICAlgoConvType`, `PCUICAlgoConvSymFix`, `PCUICAlgoConvEta`,
  `PCUICSoundnessOf`, `PCUICAlgoConvComplete`, `PCUICConvAssembly`) and
  `PCUICRecordEta.v` take `PCUICValidity.ValidityProjStatement`, the sort of a
  projection's instantiated type from the scrutinee's typing, which is exactly
  what `type_Proj` and `cn_Proj` carrying that typing leaves open;
- `Conversion/PCUICAlgoConvSym.v` takes `IndParamsStatement`, because it wants
  the parameter subslet itself at `cd_eta_record`, and derives the projection
  sort from it through the new `validity_proj_of_ind_params`;
- `Conversion/PCUICAlgoConvSound.v` had its hypothesis DELETED: it used it only
  for validity, so `O2_whred1_cumulSpec`, `O3_algo_impl_spec` and
  `O3_neutral_impl_spec` each take one argument fewer.

Both narrowings are strictly weaker than what stood there, and the chain is now
named all the way down: `ValidityProjStatement` rests on `IndParamsStatement`
rests on `telescope_chain_app`, with `validity_proj_of_ind_params` and
`ind_params_of_telescope_chain` as the two bridges `checkclosure` reads. That
is why its conditional-pair count went UP, from 43 to 50: the same debt is now
spelled out in named steps instead of being one opaque hypothesis, and the
census counts pairs, not facts. `PCUICValidityFull.v` lost the wrappers that
derived validity from `IndParamsStatement`, from `ind_app_arity_spine` and from
`telescope_chain_app_env`, and gained `validity_sort_full` and
`validity_proj_of_ind_params`: a theorem stated with a hypothesis it does not
use reads as a debt that is not there.

### 121. Can the chain be closed now? No, and this is where it is blocked

Section 120 made validity a theorem, which raises the question of whether the
fact it used to rest on, `telescope_chain_app`, can now be proved outright.
Two things were checked.

**Done: `inversion_Proj` returns the sort.** `PCUICIotaTyping.inversion_Proj`
now also produces
`∑ s, Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s`,
which it could not before: that was exactly the residue. The rule carries it,
so inversion returns it, under no hypothesis. Every existing destructuring
pattern absorbed the new component without change.

**Checked and REFUTED: closing the chain through completeness.** The route
would be: `telescope_chain_app` is injectivity plus no-confusion of `tProd`
for the typed conversion; injectivity is FREE on the algorithmic side
(`conv_check_tProd_inv` of `Conversion/PCUICAlgoConvProps.v`, `Proof using
Type`); so a specification chain turned into an algorithmic comparison can be
inverted. That passage is (O8). But `Conversion/PCUICAlgoConvComplete.v`
assumes `ValidityProjStatement`, which rests on `IndParamsStatement`, which
rests on `telescope_chain_app`. So the route is circular unless completeness
can be freed of that hypothesis.

It cannot, and the obstruction is sharp. Completeness needs the projection
sort at exactly two places, `refl_ne_proj` and `complete_Proj`'s `cd_ne_ind`
branch, and in both the universe instance and the parameter spine are NOT the
ones inversion supplies: they are the `univ'` and `args'` that
`NeutralIndTypeStatement` reads off the WHNF of the scrutinee's inferred type.
Feeding the inverted sort there was tried, and the compiler says what the
argument says:

    The term "hsp" has type
      Σ;;; Γ |- subst0 (c :: List.rev args) (proj_type pdecl)@[ui] : tSort sp
    while it is expected to have type
      Σ;;; Γ |- subst0 (c :: List.rev args') (proj_type pdecl)@[univ'] : tSort sp

Bridging the two instances needs one of two things, and neither is available:

- the parameter subslet at the NEW instance, from
  `Σ ;;; Γ |- c : mkApps (tInd i univ') args'`, which is `IndParamsStatement`
  at that instance, that is the very fact;
- or principality, that two types of the same term are convertible.
  `PCUICPrincipality.principal_type_ind` is exactly that statement and would
  do it, but that file is NOT in `_RocqProject`: it is upstream code left in
  the tree, and its proof runs on `common_typing`, `ws_cumul_pb_Ind_r_inv` and
  `closed_red_confluence`, the untyped confluence machinery this branch chose
  not to have (route B, sections 10 and 13).

One restructuring WOULD make completeness's file free of
`ValidityProjStatement`: fold the projection-sort clause into
`NeutralIndTypeStatement`, which is the statement that produces the new
instance in the first place. It was deliberately NOT made. The fact would
still be needed at the same place, so the only effect would be to hide a
dependency inside another open statement and make the `checkclosure` census
stop reporting it. A census that cannot see a dependency is worse than a
census that reports an awkward one.

**So the chain stands where it stood**, and the honest summary is: validity is
closed, the projection case of validity is not, and the projection case is not
closable through (O8) because (O8) needs it. What would close it is either
(O8) proved in a way that does not touch a projection at a new instance, or
principality without confluence, or `telescope_chain_app` attacked head on by
induction over the `Chain`, which is what section 119 of the reverted Property
1 route tried and got wrong.

### 122. Three fields of `cumul_typing_gaps` were already proved, and were being paid for twice

`PCUICIotaTyping.v` proves the three constructor-facing gaps of
`cumulSpec0_typing`: `IotaRhsStatement` (G2a) as `iota_rhs_typing`,
`IotaIrrelRhsStatement` (G2a') as `iota_irrel_rhs_typing`, and
`ProjRhsStatement` (G2e) as `proj_rhs_typing`. Each is proved from one fact
about a CONSTRUCTOR SPINE, taken as a section hypothesis there:
`branch_spine_subst_stmt`, `iota_irrel_rhs_stmt` and `proj_arg_typing_stmt`.

`cumul_typing_gaps` nevertheless asked for the three CONCLUSIONS. So the
development assumed each of those facts twice over, once as the Core statement
in the record and once as the spine hypothesis in `PCUICIotaTyping.v`, and the
three proofs joining them were reachable from nothing: `iota_rhs_typing` and
`proj_rhs_typing` were used only by two wrappers in
`Conversion/PCUICWhredSR.v` that nothing used, and `iota_irrel_rhs_typing` was
used nowhere at all.

**The change.** The record now carries the three spine facts, as
`gaps_branch_spine`, `gaps_iota_irrel_spine` and `gaps_proj_arg`, and cases
20, 21 and 26 of `cumulSpec0_typing` apply `PCUICIotaTyping.v`'s three proofs.
`whred_sr_gaps_of_gaps` does the same for the matching three fields of
`whred_sr_gaps`, and the two dead wrappers are gone. The record still has nine
fields; what changed is that three of them are now statements nothing in the
tree proves.

**What it removes.** `IotaRhsStatement`, `IotaIrrelRhsStatement` and
`ProjRhsStatement` are assumed NOWHERE now. They survive only as the result
types of the three proofs and as field types of `whred_sr_gaps`, which is
itself assumed nowhere, being built only by `whred_sr_gaps_of_gaps`.

This is not a weakening of the record: the spine facts imply the statements
they replace, so a client now has to supply something stronger. It is a
removal of DOUBLE COUNTING. The spine facts were already on the bill, the
conclusions were the only route to discharging them, and `checkclosure` could
not see the redundancy because it reads assumptions per statement and cannot
look inside a record. That blind spot is worth remembering: a record of named
gaps hides exactly this kind of duplication, and the other two records,
`whred_sr_gaps` and the algorithmic bundles, should be read the same way.

The remaining six fields, (G2b), (G2c), (G2d), (G4), (G5) and (G8), were
checked the same way: nothing in the tree concludes at any of them.

### 123. The same audit on `whred_sr_gaps`, and what the census cannot see

Section 122's finding was that `checkclosure` reads assumptions per statement
and cannot look inside a record, so a bundle of named gaps can carry a
statement the tree proves and nobody notices. The obvious next question is
what else the bundles carry. The audit was run mechanically, over every
`*Statement` and `*_stmt` in the tree, looking for names that have both a
proof and either a `Context` or a record field.

**Result for `whred_sr_gaps`: one field, `wsr_validity : validity_global Σ`.**
It is gone. Validity is a theorem, so the `wh_zeta` case of `whred1_sr_gen`
applies `validity_full` and the record has TWELVE fields. That was the last
field of any bundle in the development typed at a statement the tree proves
outright.

The other eleven were checked and are clean. Three of them,
`wsr_iota`, `wsr_iota_irrel` and `wsr_proj`, are typed at statements
PCUICIotaTyping.v proves, but they are not assumed: `whred_sr_gaps_of_gaps`
computes them from the constructor spine facts, as of section 122, and
`whred_sr_gaps` itself is assumed NOWHERE, being built only by that function.
`wsr_step_conv` and `wsr_beta` are the same shape, computed from
`beta_obligation` and the two relevance facts.

**What the audit turned up elsewhere.** Four other names have both a proof and
an assumption, and all four are the legitimate pattern rather than a
duplication:

- `CaseSpineStatement`, proved unconditionally as
  `PCUICCasePredicate.case_predicate_spine_subst` and taken as a `Context` in
  `PCUICValidityCase.v`, which is UPSTREAM of the proof. Its consumer,
  `PCUICValidityFull.validity_global_of`, applies the proof. That is the
  build-order pattern, not a debt.
- `ConstSymStatement`, `ValidityProjStatement` and `Whred1CumulSpecStatement`
  are each proved only MODULO something else, so assuming them elsewhere is a
  real choice about where to cut, not a redundancy. `checkclosure` reports all
  three as conditional pairs, which is what it is for.

So the bundles are now clean, and the rule to remember is the one section 122
recorded: the census sees `Context` and not record fields, so any new field of
`cumul_typing_gaps`, `whred_sr_gaps` or the algorithmic bundles has to be
audited by hand against what the tree proves.

### 124. Premises for the nine gaps: eight are relocations, and (G8) is DONE

The question was whether adding premises to `cumulSpec0` could make the nine
fields of `cumul_typing_gaps` provable, as sections 116 to 120 did for five
rules. Each of the nine was checked against the sites that would have to
supply the new premise.

**Why the trick worked five times.** The missing datum was the SORT of a type
the rule already names, and every construction site could produce it.

**(G2a), (G2a'), (G2b), (G2c), (G2d), (G2e), the six reduction rules: no.**
The missing fact is that the right-hand side has the left-hand side's type,
which is subject reduction of that redex. Each rule has seven construction
sites: five stability files (transport, free),
`Conversion/PCUICAlgoConvComplete.v` (free, the completeness direction
DESTRUCTS the rule) and `Conversion/PCUICAlgoConvSound.v`.
`Typing/PCUICUnivInstanceCongr.v` does not build them at all. The remaining
site is `whred1_cumulSpec_gen`, which is (O2), and (O2) does NOT need those
facts today. Adding the premises would make it need all six, while
`cumulSpec0` grows by six. Relocation, not removal.

**(G4) and (G5), the two substitution congruences: no, and worse.** The
premise would be a CONVERSION, and `Typing/PCUICUnivInstanceCongr.v`'s
`type_App` and `type_Proj` cases would have to build it, which is those same
gaps at the instantiated arguments.

**(G8), `cumul_Case`'s right half: DONE.** `cumul_Case` now carries `indices'`,
`ps'` and THREE of the four mirror premises `cn_Case` has: the return type
judgement, `case_side_conditions` and `case_branch_typing`, all at `p'`.

The fourth, the scrutinee's typing at the `p'` spine, was tried and REMOVED
again. It is not free: (O2)'s `wh_case` case builds `cumul_Case` with
`p' = p` after stepping the SCRUTINEE, so that premise is exactly subject
reduction at a case scrutinee, a fact (O2) does not need. Carrying it would
have repeated the mistake the six reduction rules make.

What (G8) asks for now: the scrutinee retyped from `p`'s parameter spine to
`p'`'s, the sort of the conclusion type, and the type level congruence for
`tCase`. What it no longer asks for, because the rule carries it: the
transport of `case_side_conditions` and `case_branch_typing` from `p` to `p'`
along the predicate conversion, which was most of it. Case 13's right half is
now `type_Case` at `p'` followed by one `type_Cumul`.

**The context lemma the branch was parked on already existed.** The mirrors
arrive at `Γ@[u']` in `Typing/PCUICUnivInstanceCongr.v` while the rule states
them at `Γ@[u]`, and moving them needs `cumul_ctx` extended by a common
suffix. That is `context_cumulativity_wf_local`, in
`Typing/PCUICContextConversionTyp.v`, two lemmas above the ones I had read.
What was genuinely missing was smaller: `ctx_inst_cc`, `csc_cc` and `cbt_cc`
take the CONJOINED predicate the induction hands over, so they serve that
induction and nothing else. Three plain versions were added next to them,
`ctx_inst_cumul_ctx`, `csc_cumul_ctx` and `cbt_cumul_ctx`, which go through
`context_cumulativity_typing` and `context_cumulativity_wf_local`. The sort
half of the mismatch is handled by the rule quantifying `ps'` separately.

Touched: `PCUICCumulativitySpec.v` (rule, three induction principles,
destructuring patterns, three `Xcase` applications), `PCUICCumulSize.v`,
`PCUICOpenStatementsCore.v` ((G8) restated), `PCUICCumulTyping.v` (case 13),
the five files that transport the rule, `Typing/PCUICContextConversionTyp.v`
(three new lemmas), `Typing/PCUICUnivInstanceCongr.v`,
`Conversion/PCUICAlgoConvSound.v`, `Conversion/PCUICWhredSR.v` and
`Conversion/PCUICAlgoConvComplete.v` (goal 13 receives the mirrors and passes
them on, which is also part of what that goal was missing to build `cn_Case`).

`checkclosure` is unchanged at 2 structural and 50 conditional: (G8) did not
leave the census, it got smaller.

### 125. (G4) as a substitution congruence: the design settles, on a CONJOINED motive

**Retracted as a plan by section 126, and kept for the record.** (G4) is
proved, and not by any of the three designs below: at one hole the
substitution is a beta redex, so the statement follows from `cumul_beta`,
`cumul_App` and `cumul_Trans` with no induction. What follows is the note as
written, and it remains the account of what a substitution congruence for an
ARBITRARY substitution would cost, which is a statement nothing in the
development asks for.

The observation was that `ConvSubst0Statement` (G4) looks like
`substitution0`, which is easy, so it should be provable. It is the right
instinct. `substitution0` and `substitution_cumulSpec0` are STABILITY, one
substitution pushed through a derivation; (G4) is the CONGRUENCE, two
substitutions into the same term, built rule by rule, and it is the induction
`Typing/PCUICUnivInstanceCongr.v` runs for the universe instance congruence
with a term substitution in its place. The base case is `type_Rel` at the
hole, where the hypothesis relating the two substitutions is consumed, and
every rule with a CLOSED subject closes by `cumul_Refl`, which makes this
induction shorter than the universe one.

**Two designs were tried and refuted before the third worked, and the reason
is worth recording, because it is a peculiarity of this branch.** Under a
binder the two sides want different context extensions,
`Δ ,, vass na A.[σ]` and `Δ ,, vass na A.[σ']`, and a rule states its premises
in one of them. So the induction wants `σ'` as a `well_subst` into the LEFT
extension. It cannot have one: `well_subst` contains `usubst`, whose
let-preservation and type-preservation clauses then demand `b.[σ] = b.[σ']`
and `B.[σ] = B.[σ']`. The clauses are GUARDED by `decl_body = Some b`, so they
are vacuous at a `vass` and the design survives `type_Prod` and `type_Lambda`;
they bite at exactly one binder, `type_LetIn`'s `vdef`. Swapping which
extension is used fails symmetrically. Two substitutions that disagree on a
let cannot both be `usubst`s into one extension, in either direction.

**What works.** What `σ'` is needed for is the TYPING of the right-hand side,
and that is a second conclusion of the same induction rather than a hypothesis
about `σ'`. The motive is the conjunction

    (Σ ;;; Δ |- t.[σ'] : A.[σ]) × (Σ ;;; Δ ⊢ t.[σ] ≤s[Conv] t.[σ'] : A.[σ])

and then all `σ'` has to satisfy is a POINTWISE typing at the left
substitution's types, which extends under a binder by `type_Rel` alone: at
`Δ ,, vass na A.[σ]`, and at a `vdef` too, the variable 0 already has the type
that condition asks for. No `usubst` for `σ'`, and no context conversion.

**Where it stands.** `Typing/PCUICSubstCongr.v` is in the build and checks. It
has the relation between the two substitutions, the motive, the two lemmas
that carry the relation under a `vass` and under a `vdef`, and the pair of
extended contexts with the relation that moves a judgement between them. The
`vdef` lemma is the one that refutes the two earlier designs, and it goes
through, which is what settles the question.

The INDUCTION is not written: fourteen cases, five of them one-liners, with
`type_Case`, `type_Fix` and `type_CoFix` needing the primed side of their own
premise records the way `csc_ui` and `cbt_ui` do for the universe congruence.
Until it is written the file exports nothing the development uses and (G4)
stays a field of `cumul_typing_gaps`. Nothing in it is blocked.

**Section 137 corrects the retraction below in one respect**: the general
congruence this section designs is now ASKED FOR, by (G2a), so the induction
below is work the development needs after all.

**What it would and would not buy.** (G4) would fall. (G5) would NOT: it
substitutes `c :: List.rev args` against `c' :: List.rev args` into the
projection's type, and the `well_subst` for that substitution is the
projection context subslet, which is `IndParamsStatement` and so
`telescope_chain_app`.

**A third design, forced by `type_App`, and the reason the estimates keep
moving.** Running the induction interactively closes `type_Rel` and
`type_Sort` at once and then stops at `type_App`. The CONVERSION component is
fine there: `cumul_App` concludes at `B.[⇑σ]{0:=u.[σ]}`, which is
`(B{0:=u}).[σ]` on the nose. The TYPING component is not. With the conjoined
motive above it reads `Σ ;;; Δ |- t.[σ'] : A.[σ]`, so at an application it
must produce `tApp t.[σ'] u.[σ'] : B.[⇑σ]{0:=u.[σ]}`, while `type_App` gives
it at `B.[⇑σ]{0:=u.[σ']}`. Closing that gap is (G4) at `B.[⇑σ]` for `u.[σ]`
against `u.[σ']`, which is the theorem itself at a term that is a subterm of
no derivation in sight. The case does not close.

The fix is to type the right-hand side at its OWN types,
`Σ ;;; Δ |- t.[σ'] : A.[σ']`, and then `type_App` lands at
`(B{0:=u}).[σ']` with nothing to reconcile. But that conclusion lives in the
`σ'` extension under a binder while the conversion lives in the `σ` one, so
the induction has to be invoked at both, and then BOTH substitutions have to
be usable in both extensions, which is where `usubst` came in.

So the motive is a TRIPLE: the left typing `t.[σ] : A.[σ]`, the right typing
`t.[σ'] : A.[σ']`, and the conversion `t.[σ] ≤s[Conv] t.[σ'] : A.[σ]`. With
all three, neither substitution has to be a `well_subst` at all: stability is
re-proved as the first two components instead of imported from
`type_inst`, so `usubst` is never needed, in either extension, and the
`vdef` obstruction disappears for good. Every case then produces three
components and the binder cases invoke the induction hypothesis twice, once
per extension. No context conversion anywhere.

That is the design to build. The file in the tree still has the conjoined
version; its `conv_subst`, its two `Up` lemmas and `ext_pair` survive almost
unchanged, since what changes is which typings the record carries, not how it
travels under a binder. The honest summary of three attempts: each obstruction
was real, each was found only by running the cases, and none of them is
visible from the statement of (G4).

### 126. (G4) is PROVED, and the induction of section 125 was never needed

Section 125 is retracted as a plan, though not as a record of what was tried.
`ConvSubst0Statement` (G4) is now a theorem, `conv_subst0_statement` of
`Typing/PCUICSubstCongr.v`, and the proof is fifteen lines with no induction
in it at all.

**The observation.** At ONE hole the substitution is a BETA REDEX. If
`Γ ,, vass na A ⊢ B : tSort s` then `B{0 := u}` is the contractum of
`tApp (tLambda na A B) u`, and `cumulSpec0` has the rule that says so,
`cumul_beta`. Its type index is `(tSort s){0 := u}`, which is `tSort s` on the
nose, a sort having no variable to substitute. So:

- `cumul_beta` at `u` and at `u'` gives
  `Γ ⊢ tApp (tLambda na A B) a ≤s[Conv] B{0 := a} : tSort s` for `a` either of
  the two;
- `cumul_App`, applied to `cumul_Refl` on the COMMON head `tLambda na A B` and
  to the hypothesis `Γ ⊢ u ≤s[Conv] u' : A`, relates the two redexes at that
  same `tSort s`, its conclusion type `B0{0 := u}` being `tSort s` again;
- three `cumul_Trans` steps, through the two redexes, join `B{0 := u}` to
  `B{0 := u'}`.

The remaining premises are what `type_Lambda`, `type_Prod` and `type_Sort`
need, and they come from the sort of `B` and from the `wf_local` its typing
carries. Nothing here is special to the type being a sort; what is special is
that the hole is the LAST variable, which is what makes the substitution a
redex.

**Why the three designs of section 125 did not see this.** Because (G4) was
read as the congruence matching `Typing/PCUICInstTyp.v`'s stability, and a
congruence for an arbitrary substitution does want an induction. (G4) is not
that statement: it has ONE hole, and one hole is a redex. The general
congruence is still unproved and still wants the induction; nothing in the
development asked for it when this was written, and section 137 records that
(G2a) does.

**The statement changed: two typing premises.** `cumul_beta` mirrors
`type_App` and so asks for its argument to be typed, which (G4) now asks for
too, once at `u` and once at `u'`. They are free at both call sites, and this
is not luck: both sites sit inside an induction that has just produced them.
`PCUICCumulTyping.cumulSpec0_typing` at case 9 (`cumul_App`, right) has them
as the two halves of the argument's induction hypothesis, and
`PCUICWhredSR.whred1_sr` at `wh_fix_arg` has the subject's typing and the
induction hypothesis at the reduct, which it was already using two lines
above. A reading of (G4) as a pure congruence would not have predicted these
premises, and their being available is the evidence that the beta reading is
the right one.

**What fell out.** `gaps_conv_subst0` is gone from `cumul_typing_gaps`, which
is down to EIGHT fields, and `wsr_conv_subst0` from `whred_sr_gaps`, down to
ELEVEN. Case 9 of `cumulSpec0_typing` is CLOSED, both halves; `wh_fix_arg` of
(O1) is closed. `Typing/PCUICSubstCongr.v` no longer holds scaffolding for an
induction that will not be run: `conv_subst`, the two `Up` lemmas and
`ext_pair` are deleted, since they served that induction and nothing else.
The census is unchanged at 2 structural and 50 conditional, gap record fields
not being counted individually.

**(G5) is NOT a corollary,** and the reason is worth keeping. It substitutes
`c :: List.rev args` into the projection's type, so the hole is under the
parameter spine rather than at the end. `subst_app_simpl` does peel the spine
off and leave (G4) at `subst (List.rev args) 1 pdecl.(proj_type)@[u]`, but
typing THAT in the extended context is the spine machinery this branch does
not have, and (G5) also demands the primed substituted type at the same sort.
So (G5) stays where section 125 left it, behind `IndParamsStatement`.

### 127. (G5) costs no open statement: it is (G4) one substitution later

`ConvSubstProjStatement` (G5) is the same congruence as (G4) in the shape case
14 (`cumul_Proj`, right) needs it, and section 126 said it was not a corollary
because its hole is under the parameter spine rather than at the end. That was
right about the obstruction and wrong about the cost. (G5) is now proved,
`conv_subst_proj_of_ind_params` of `Typing/PCUICSubstCongr.v`, from
`IndParamsStatement` and nothing else, which is the parameter subslet that
validity's projection case already rests on. So (G5) is no longer a statement
anyone has to attack.

**The two steps.** `subst_app_simpl` peels the scrutinee off the front of the
list:

    subst0 (a :: List.rev args) pty = (subst (List.rev args) 1 pty){0 := a}

for either scrutinee, which turns (G5) into (G4) at
`B := subst (List.rev args) 1 pty`, the projection's type with the parameters
substituted and the record value still to come. What (G4) then wants is `B`
typed in the context extended by the record binder, and that was already in the
tree: `proj_type_under_record_binder` of `PCUICValidityProj.v`, which is
`validity_Proj` stopped one substitution short and was written for the symmetry
of the record eta rule. It rests on `ProjTypeStatement`, which is PROVED as
`PCUICProjTypeValid.projection_type_valid` and is applied rather than assumed,
and on `IndParamsStatement`.

**The statement changed in three ways, all forced and all free at the two call
sites.** The type is the DECLARATION's `proj_type` rather than an arbitrary
`pty`, since only the declaration's own type is typed under the record binder.
The RIGHT scrutinee is typed, which is what (G4) asks for. And the SORT is
returned rather than taken: `proj_type_under_record_binder` produces its own
sort, the same for both sides by construction, whereas the old statement took
the sort of a given typing of the left substituted type, and reconciling the
two would need uniqueness of types, which this branch does not have. The
consumers just use the returned sort; the `type_Cumul` step at case 14 and at
`wh_proj_c` is no longer than it was, and the rule's own sort premise is simply
not what those halves run on any more.

**What this does and does not close.** The `gaps_conv_subst_proj` field stays
in `cumul_typing_gaps`, and `wsr_conv_subst_proj` in `whred_sr_gaps`, because
the record is what `cumulSpec0_typing` takes and a client may want to supply
the statement by other means. What changed is that no client has to: the bridge
gives the field from the subslet. This follows the treatment
`ValidityProjStatement` already gets from
`PCUICValidityFull.validity_proj_of_ind_params`, and `checkclosure` classifies
both the same way, as CONDITIONAL. One consequence worth noting:
`Conversion/PCUICAlgoConvSym.v` takes `hIndParams` AND `gaps`, so in that file
the (G5) field is now redundant with a hypothesis it already has.

The census is unchanged at 2 structural and 50 conditional, for the same reason
it did not move in section 126: `checkclosure` counts statements taken by a
`Context`, and these two are record FIELDS.

**What is left of the projection cluster** is `IndParamsStatement`, and behind
it `telescope_chain_app`. That single fact now carries validity's projection
case, the eight Conversion files that take `ValidityProjStatement`, and (G5).
Proving it would close all three at once, which was not visible before this
section.

### 128. `IndParamsStatement`: NOT proved, and the route the notes point at is CIRCULAR

This is the honest report of an attempt that did not close. `IndParamsStatement`
is validity's residue and, through `ind_params_of_telescope_chain`, it is
`telescope_chain_app`, which is injectivity of `tProd` for the SPECIFICATION
conversion restricted to a telescope source. Section 8 of
`PCUICPiInjectivity.v` analyses where the induction breaks and ends by naming
the resolution: the invariant that could work is "weak-head reduces to a
`tProd`", carrying it through `cumul_App`, `cumul_Case` and `cumul_Proj` needs
the same statement for every head former at once, and "that simultaneous
statement is the branch's (O8)".

**That resolution cannot be used, and this is the finding.** (O8) is proved in
`Conversion/PCUICAlgoConvComplete.v` from, among others,
`hProjSort : ValidityProjStatement`, and `ValidityProjStatement` is discharged
from `IndParamsStatement` by `PCUICValidityFull.validity_proj_of_ind_params`.
So discharging `telescope_chain_app` from (O8) closes a loop:

    telescope_chain_app  ->  IndParamsStatement  ->  ValidityProjStatement
                         ->  (O8)  ->  telescope_chain_app

Eight files of `Conversion/` take `hProjSort`, (O8)'s file among them, and so
do `PCUICAlgoConvTrans.v` and `PCUICAlgoConvSubst.v`, which is where `hO8Ty`
lives. This is a SECOND latent cycle, of the kind section 4 of the dependency
appendix exists to catch, and unlike the first one it is not avoided by leaving
a case open: it is in the shape of the plan.

**The two uses cannot be routed around by reading the sort off the rule.** Both
sites in `PCUICAlgoConvComplete.v` (`refl_ne_proj` and the `cd_ne_ind` case of
the completeness goal) need the sort of the projection's instantiated type at
the instance `NeutralIndTypeStatement` returns for the neutral's inferred type,
not at the instance the `type_Proj` derivation carries. The file says so itself
at the second site. Transporting the sort from the one instance to the other
would need injectivity of applied inductive types for the specification, which
is the same parked fact.

**What is cycle-free.** `Conversion/PCUICAlgoConvSound.v`, which is (O3), does
NOT take `hProjSort`; nor does `Conversion/PCUICAlgoConvProps.v`, which has no
hypotheses at all and where injectivity of `tProd` for the ALGORITHMIC relation
is proved outright as `conv_check_tProd_inv`. So the soundness direction and
the algorithmic inversion are both available. What is missing, and what the
whole thing turns on, is the passage from the specification to the algorithmic
relation at a sort index, which is `SpecImpliesAlgoTypeStatement` (`hO8Ty`).
Reducing `telescope_chain_app` to `hO8Ty` plus (O3) plus (O2) plus
`no_sort_at_sProp` is not circular TODAY, since nothing proves `hO8Ty`; it
would become circular the moment `hO8Ty` is proved through
`PCUICAlgoConvComplete.v`. That is the thing to decide before anyone builds
that bridge, and it is why the bridge was not built here.

**What was landed instead, and it is small.** Two things, both checked.

*`cstep` now carries a SORT index.* It was `∑ T, Σ ;;; Γ ⊢ X ≤s[Cumul] Y : T`
at an arbitrary index. Every construction site in the tree already supplied a
sort, because each comes from a `type_Cumul` or a `cumul_Cumul` whose
conversion premise is stated at `tSort s`, its two sides being types; the
refutation in section 2 of `PCUICPiInjectivity.v` supplies one too, its
`cumul_beta` concluding at a substituted sort. `PCUICRecordEta.v` had already
made the restriction locally, as `sort_cstep`, with the note that "keeping that
index is free and makes every hypothesis below weaker". So every statement
phrased over `Chain` is now a statement about conversions BETWEEN TYPES:
`telescope_chain_app`, `ind_telescope_chain_ind`, `chain_sorts_statement`,
`arity_chain_app`, `ind_arity_upto` and the three no-confusion statements of
section 7 of `PCUICPiInjectivity.v`.

*`cumulSpec0_tProd_left_inv_sort`.* The inversion of one step out of a product
AT A SORT INDEX. Two of the three hypotheses of section 5 disappear:
`cumul_η_fun` concludes at a `tProd` index and `cumul_η_record` at an applied
inductive, so at a sort neither can fire, and nothing has to be said about what
a product may inhabit in order to say so. Only `cumul_PI` survives, and what it
asks for is `sort_not_irrelevant`, which is already named and already needed.

**Why that does not close anything, stated so it is not mistaken for progress.**
The gain is confined to the OUTERMOST step. `cumul_Cumul` concludes at a sort
from a sub-derivation at an arbitrary index, tied to the sort only by a further
conversion, so one level down the index is merely chain-connected to a sort and
both eta rules are back. This is exactly why section 7 of
`PCUICPiInjectivity.v` states its no-confusion facts over CHAINS out of a sort
rather than over sorts: the tree was already right, and the sort index buys
nothing there. Section 8 of `Conversion/PCUICSortRelevance.v` said the eta
rules were not excluded "because their type index is no longer required to be a
sort"; that reason is now wrong and has been corrected to the real one, which
is `cumul_Cumul`.

**So the debt is unchanged**, 2 structural and 50 conditional, and
`IndParamsStatement` is where it was. What is new is that the route to it is
known to be blocked rather than merely long, and that the block is removable:
get `ValidityProjStatement` out of `Conversion/`, and the (O8) route becomes
legitimate. That is a smaller and much more concrete target than the inversion
itself.

**That target was then hit, in section 129**, so the paragraph above is the
state of affairs before it: `ValidityProjStatement` is a theorem now, the
conditional census is 42 rather than 50, and the loop this section reports is
gone.

### 129. `ValidityProjStatement` is PROVED, and the loop of section 128 is gone

Section 128 ended by naming the target: get `ValidityProjStatement` out of
`Conversion/`, and the route from (O8) to `IndParamsStatement` stops being
circular. That is done. `ValidityProjStatement` is a theorem,
`validity_proj_of_telescopes` of `PCUICRecordEta.v`, assumed by nothing, and
the conditional census drops from 50 entries to 42, one for each file that used
to take it.

**The argument, and it is short.** What the statement asks for is the sort of a
projection's instantiated type, `subst0 (c :: List.rev args) proj_type@[u]`,
from the scrutinee's typing, because `type_Proj` carries the typing of its
conclusion type and a file that BUILDS a projection typing has to produce it.
That sort is already in the record constructor's own type. `record_proj_telescope`,
which (O10) assumes anyway, says that what is left of the constructor's type
after the parameters is exactly the telescope of the stored projection types
instantiated at the record value; so a projection's instantiated type is the
DOMAIN of a product that telescope presents. Walking the telescope, the head is
typed at that product, validity sorts it, and the domain's sort is read off by
`inversion_Prod_dom`, a two-case induction added next to
`PCUICValidity.inversion_Prod_codom` and proved the same way, out of the
sort-pinned judgement `type_Prod` carries.

So the walk PRODUCES the sorts it needs as it goes, and `type_Proj` applies with
nothing assumed. Concretely: `type_mkApps_telescope` now takes its argument
hypothesis in CONDITIONAL form, each argument typable at its telescope entry
once that entry is known to be sorted, and returns the sorts along with the
application. `type_projections` supplies the conditional form by `type_Proj`
with the sort the walk hands it. `record_eta_walk` is the walk, and the two
clients read off its two halves: `record_eta_typing_of` takes the application,
`validity_proj_of_telescopes` takes the sort at the index the projection points
at.

**What it cost.** Nothing. The proof runs on `ctor_param_telescope` and
`record_proj_telescope`, which every file that took `hProjSort` already took
alongside it, on `ind_spine_inversion`, proved from validity, and on validity,
a theorem. No statement was made bigger to absorb another: the two telescope
facts are untouched.

**What it bought.** Eight files of `Conversion/` stop assuming it:
`AlgoConvEta`, `AlgoConvSubst`, `AlgoConvType`, `AlgoConvSym`, `AlgoConvComplete`,
`AlgoConvSymFix`, `AlgoConvTrans` and `SoundnessOf`, plus `ConvAssembly`, whose
surface loses an entry from every one of its five lists. Validity now costs
NOTHING at the assembly: all three of its own cases are theorems, the case
predicate's spine by `case_predicate_spine_subst`, the projection's stored type
by `projection_type_valid`, and the projection's instantiated type by this.
`AlgoConvSym` keeps `hIndParams`, but for `cd_eta_record` alone, which is what
that hypothesis was for.

`AlgoConvComplete` is the only file with a direct use left, at `refl_ne_proj`
and at the `cd_ne_ind` case, where the universe instance and the parameter
spine are the NEW ones `NeutralIndTypeStatement` returns and the sort cannot be
read off the `type_Proj` derivation. It now derives the statement instead of
assuming it, as a `Let`.

**And so the loop of section 128 is broken.** (O8) no longer rests on
`ValidityProjStatement`, hence no longer on `IndParamsStatement`, hence no
longer on `telescope_chain_app`. Discharging `telescope_chain_app` from (O8) is
therefore no longer circular, which makes the plan that section 8 of
`PCUICPiInjectivity.v` names a plan again rather than a loop.

**One honest caveat, so nobody is surprised later.** The loop is gone from the
DISCHARGE GRAPH as it stands, and that is what matters for using (O8). It could
return at one remove: `ctor_param_telescope` and `record_proj_telescope` are
leaves today, and a proof of either that goes through the parameter subslet,
which is the natural way to prove them, would put `IndParamsStatement` back
under (O8). The check to run when either is attacked is the one section 6 of the
dependency appendix prescribes, and this is now the place it bites.

### 130. `telescope_chain_app` reduced to the conversion relation alone

`telescope_chain_app` is not proved. What is proved is that proving it costs
exactly three facts about the conversion relation, and that everything else its
statement asks for is bookkeeping that is now done. `PCUICTelescopeChain.v` is
the new file; `telescope_chain_app_of` is the theorem, and
`ind_params_of_conversion_facts` composes it with the reductions the tree
already had so that the price of validity's residue is visible in one type.

**The three facts.** None mentions a telescope, a spine, an `arity_spine` or a
declaration.

- `chain_rigid_not_tProd`: a sort, or an applied inductive, does not
  chain-convert to a product. This is `chain_sort_not_prod` and
  `chain_sort_not_ind` of section 7 of `PCUICPiInjectivity.v`, read at the two
  `rigid_concl` shapes at once.
- `chain_tProd_inj`: injectivity of `tProd` along a conversion chain, on the
  domain at `Conv` and on the codomain at `Cumul`. This is what section 6 of
  that file inverts one step of and section 8 says where the induction breaks.
- `letin_sort_inv`: a `tLetIn` typed at a SORT has its body typed at a sort in
  the extended context.

**The third one is the surprise, and it is worth stating why it is separate.**
The `tLetIn` binder of a telescope is the one place where the bookkeeping does
not go through. `arity_spine_def` and `cumul_zeta` both ask for the binder's
own judgement and for the body's sort. The JUDGEMENT is invertible:
`type_LetIn`'s subject is the `tLetIn`, so a two-case induction reads it off,
and `PCUICValidity.inversion_LetIn_decl` is that induction, added next to
`inversion_Prod_dom` and `inversion_Prod_codom`. The body's SORT is not, and
cannot be: `type_LetIn` concludes at `tLetIn na b B A`, so a sorting of the
`tLetIn` only chain-connects to the body's type. This is the fact
`PCUICRecordEta.v`'s `pt_letin` carries its premises for, and naming it is what
lets the statement of `telescope_chain_app` stay as it is rather than acquire a
`wf_local (Γ ,,, Δ)` premise whose freeness at the two call sites would have
been its own piece of work.

**What the bookkeeping was.** The telescope is peeled at its OUTERMOST binder,
so the induction is `ctx_length_rev_ind`, as in
`PCUICValidityCase.arity_spine_it_mkProd_or_LetIn_sort`. Only one binder is
peeled per argument, so the ASSUMPTION case does not recurse and the DEFINITION
case does. The telescope is known to be a type because the chain's first step
is at a sort and `cumulSpec0_typing` types both sides there, which is the one
place `gaps` is used. At an assumption the argument arrives typed at the domain
the PRODUCT of `type_App` used and is wanted at the domain the TELESCOPE
presents, so the domains have to be related, which is the injectivity; the
output chain is the codomain relation with the argument substituted into it, by
`substitution_cumulSpec0_0`. At a definition, `cumul_zeta` read backwards moves
the chain to the zeta-reduct, which is a telescope again over a codomain that is
still rigid, and the recursion is on the length.

**Where this leaves the projection cluster.** `IndParamsStatement`,
`ValidityProjStatement`'s second route, (G5), `cd_eta_record`'s subslet and
(G2a) all come from `telescope_chain_app`, and it now comes from the three
facts. The route to those three is the one section 8 of `PCUICPiInjectivity.v`
names and section 129 unblocked: (O8) at a sort index, which is
`SpecImpliesAlgoTypeStatement`, plus injectivity of `tProd` for the ALGORITHMIC
relation, which `Conversion/PCUICAlgoConvProps.v` proves outright under no
hypothesis at all, plus (O3) to bring the result back to the specification.
Section 126's narrowing of `cstep` to a SORT index is what makes the first of
those applicable at all, which is the first use that narrowing has had.

**The census moves from 42 conditional entries to 43, and that is not new
debt**: it is one more recognised conditional route to `IndParamsStatement`,
the new theorem. Nothing was added to the assumption graph; the three facts are
explicit arguments of a theorem, not `Context` hypotheses of a file.

### 131. `iota_irrel_rhs_stmt`: one conjunct removed, and a doubt about the rule

The field has three conjuncts and its own note called the first a defect of the
field rather than of the rule. That one is gone. The second is free at one of
the two call sites and not at the other, so it stays. The third is the real
content, and trying to prove it turned up a reason to think it is REFUTABLE as
`cumul_iota_irrel` stands, which needs settling before anyone attacks it.

**(i) gone.** `declared_inductive Σ ci.(ci_ind) mdecl idecl` used to be a
CONCLUSION. The field replaces the rule's premises by the single typing of the
left-hand side, and inverting that typing returns `type_Case`'s premises for the
`mdecl'` and `idecl'` THAT derivation used, which nothing identified with the
field's own: the two occur in the field only inside `ptm` and `cbty`, and the
type index of a typing pins neither, `type_Cumul` being able to change it. It is
a PREMISE now, of `iota_irrel_rhs_stmt` and of `IotaIrrelRhsStatement` alike,
and free at both call sites: case 21 of `cumulSpec0_typing` has it as
`cumul_iota_irrel`'s own premise, and `PCUICWhredSR.whred1_sr` has it as
`type_Case`'s. Both pass it without any other change.

**(ii) stays, and the reason is worth recording.** The conjunct
`Σ ;;; Γ ,,, cbty.1 |- lift0 #|cbty.1| (mkApps ptm (indices ++ [c])) : tSort s`
is the LEFT half of `cumulSpec0_typing` applied to the rule's own conversion
premise, so at case 21 it is literally an induction hypothesis, named `hlift`
there. It is NOT available at `PCUICWhredSR`'s `wh_iota_irrel`: that site has
`whred_sr_gaps`, not `cumul_typing_gaps`, and the sort at which the conversion
is stated comes from `iota_irrel_indices_independent`, which produces the
conversion and not the typing. Validity does not help: it gives the case's type
at a sort of its own and `type_Cumul` needs the SAME sort, which is the whole
difficulty. So the conjunct could only be moved by enlarging
`iota_irrel_indices_independent`, and enlarging one open statement to retire
part of another is hiding rather than removing.

**(iii) is the real content, and here is the doubt.** NOT verified in Rocq, so
it is a doubt and not a refutation, but it is concrete.

A projection `make_projections` generates for an ASSUMPTION `d` of the branch
context is `tCase ci_br (mk_predicate _ _ _ Tsubst) c [...]` whose motive
`Tsubst` is `d`'s own type. `type_Case` types it only under
`case_side_conditions`, which carries
`is_allowed_elimination Σ idecl.(ind_kelim) ps'` for `ps'` the sort of `Tsubst`.
`allowed_eliminations` has two values on this branch, `IntoAny` and `IntoProp`,
and `IntoProp` is `Sort.is_prop`. So unless the inductive admits LARGE
elimination, every assumption of the branch context must have a type in `sProp`.

Nothing in `cumul_iota_irrel`'s premises says that. `is_irrelevant` is about the
SCRUTINEE's type: it pins `idecl`'s own sort to `sProp` and says nothing about
its constructor's argument types. The `is_allowed_elimination` that
`case_side_conditions` carries for the ORIGINAL case is at the original motive's
sort `ps`, not at the arguments'. An inductive in `sProp` with one constructor
taking an argument in `sType` is an ordinary declaration with
`ind_kelim = IntoProp`; a case on it into an `sProp` motive type checks, so the
rule fires, and that argument's projection cannot be typed at all.

**And the cost, if it is confirmed, is bigger than (iii).** When the branch body
USES the argument, `iota_red` substitutes the untypeable projection into it, so
the rule's RIGHT-HAND SIDE is untypeable and the right half of case 21 is FALSE,
not merely unproved. The repair is the side condition that makes the encoding
meaningful at all: `idecl.(ind_kelim) = IntoAny`, which for an irrelevant
inductive is exactly the subsingleton condition, one constructor with every
argument irrelevant. That is also the condition under which projecting a proof's
fields is sound, so it is not an ad hoc patch. It would have to go on
`PCUICReduction.red_iota_irrel` as well, the two rules being kept in step
deliberately, and that is a change to the specification rather than to a gap
field, which is why it is written here for the owner rather than made.

What is NOT in doubt: nothing in the development currently rests on (iii) being
true, since it is assumed and never proved, and the LEFT half of case 21 and
(O2)'s `wh_iota_irrel` are unaffected.

### 132. `cumul_iota_irrel` carries its elimination premise, and what (iii) then needs

Section 131's doubt is settled by making the rule right rather than by
constructing the counterexample. `cumul_iota_irrel` now carries

    (forall s', is_allowed_elimination idecl.(ind_kelim) s')

and so does `whred1`'s `wh_iota_irrel`, `IotaIrrelRhsStatement` (G2a') and
`PCUICIotaTyping.iota_irrel_rhs_stmt`. Both builds pass and the census is
unchanged at 2 structural and 43 conditional.

**Why that form.** Stated as "every sort is allowed" rather than as
`ind_kelim = IntoAny`, because that is the form the proof needs, one motive
sort at a time. For an inductive in `sProp` the two are the same condition:
`check_ind_sorts` asks
`allowed_eliminations_subset ind_kelim (elim_sort_prop_ind ind_finite cdecls)`,
and `elim_sort_prop_ind` is `IntoAny` exactly when the inductive is empty or is
a SINGLETON whose constructor's arguments are all propositional. That is also
exactly when projecting a proof's fields is sound, so the premise is the
singleton-elimination condition made explicit rather than a patch.

**Why `whred1` too, and why not `red1`.** (O3)'s soundness case builds
`cumul_iota_irrel` out of a `whred1` step, so the premise has to be there to be
passed on. It is a fact about the DECLARATION, so it transports for free: the
only two construction sites, the context transport in `PCUICNormal.v` and the
renaming in `AlgoConvRenameIota.v`, rebuild the rule from an instance of it, and
nothing in the development builds one from scratch. `red1`'s `red_iota_irrel` is
left alone: subject reduction is claimed at `whred1` on this branch and not at
`red1`, and shrinking `whred1` keeps it inside `red1`.

**Then the proof was attempted again, and it does not go through.** What stops
it is not the elimination condition. `type_Case` on a generated projection asks
for three things beyond the premises:

- `is_allowed_elimination idecl.(ind_kelim) ps'` at the motive's sort. This is
  the new premise. Done.
- `case_branch_typing`'s `All2i ... 0 idecl.(ind_ctors) brs` forces
  `#|idecl.(ind_ctors)| = 1`, the generated case having exactly one branch. The
  premises give only `nth_error idecl.(ind_ctors) 0 = Some cdecl`.
- `case_side_conditions`'s `elim_relevance : isSortRel ps' ci_br.(ci_relevance)`
  with `ci_br.(ci_relevance) = Irrelevant` forces `ps' = sProp`: the PROJECTED
  FIELD's type must itself be propositional.

The last two do follow from `ind_kelim = IntoAny`, through the declaration
invariants above. But that branch of `check_ind_sorts` is guarded by
`Sort.to_family idecl.(ind_sort) = fProp`, and getting THAT from the rule's
`is_irrelevant` premise is the obstruction: `is_irrelevant` says the sort of
`mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)` is irrelevant,
and reading `idecl.(ind_sort)` off it is inversion of a typing at an applied
inductive, which is `telescope_chain_app`, the fact sections 128 to 130 are
about.

So (iii) is now the declaration invariants plus the same inversion the rest of
the projection cluster waits on. Two things changed, and both are worth having:
it is no longer a statement one should suspect of being FALSE, which is what
section 131 said, and it is no longer independent of the branch's other debt.

**One repo fix on the way.** `Typing/PCUICSubstCongr.v` was listed only in the
GENERATED `_RocqProject` and not in `_RocqProject.in`, so a `configure.sh` run
dropped it from the build. It is in `_RocqProject.in` now.

### 133. `chain_tProd_inj` is PROVED, at no new open statement

The first of the three facts section 130 reduced `telescope_chain_app` to is
closed. `Conversion/PCUICChainProdInj.v` is the file, `chain_tProd_inj_of` the
theorem, and the only assumptions under it are the two guard axioms.

**What it runs on**, and none of it is new debt: `wf`, `cumul_typing_gaps`,
`no_sort_at_sProp` and `relevance_exclusive`, all in the root set; (O3) at the
two layers, which is DISCHARGED by `algo_impl_spec_check_of` and
`algo_impl_spec_whnf_of` of `Conversion/PCUICSoundnessOf.v` and is taken here by
name only because this file sits beside that one rather than under it; and
`SpecImpliesAlgoTypeStatement`, which is (O8) restricted to two TYPES compared
at a sort and which `AlgoConvSubst` and `AlgoConvSym` already assume.

**The route is the one sections 129 and 130 opened.** Every `cstep` carries a
sort index, which section 126's narrowing established, so `hO8Ty` applies to a
chain step; the algorithmic relation is syntax-directed, so its own injectivity
of `tProd` is free, and `Conversion/PCUICAlgoConvProps.v` proves it under no
hypothesis at all; and (O3) brings the two comparisons back to the
specification. Until section 129 broke the loop this composition was circular.

**The invariant is "reduces to a product", not "is one", and that is the whole
trick.** Carrying "the current term IS a `tProd`" does not work: a step relates
`X` to `Y`, the inversion says Y's weak head NORMAL FORM is a product, and the
next step starts at `Y`. Moving the chain to the normal form would prepend a
step and the chain would grow rather than shrink. With "weak head reduces to a
product" nothing has to move: `cc_red`, the only rule of the checking layer,
reduces both sides to normal form itself, and `whnf_unique` identifies the left
one it chose with the one the invariant carries. The chain is traversed exactly
as it stands.

**Two smaller things the proof turned up.**

- The conclusions had to become CHAINS. Each step relates its domains at a sort
  of its own and `cumul_Trans` composes only at a fixed index, which is why
  `Chain` exists at all. `telescope_chain_app_of` was adjusted: it now retypes
  the argument by iterating `type_Cumul` along the domain chain (`type_chain`,
  using `gaps` for each step's right-hand typing) and substitutes the codomain
  chain step by step (`chain_subst0`). Both are three-line inductions.
- `red_typed` carries the typing of each step's SOURCE, so the typing of the
  normal form the inversion produces cannot come from the reduction. It comes
  from the COMPARISON instead, through (O3) at the whnf layer and
  `cumulSpec0_typing`; that is the only use of `hO3D`, and it is what
  `inversion_Prod_decl`, a third sibling of `inversion_Prod_dom` and
  `inversion_LetIn_decl`, then turns into the `wf_local` extension.

**Where validity's residue now stands.** `IndParamsStatement` is
`telescope_chain_app`, which is `chain_tProd_inj` (done),
`chain_rigid_not_tProd` and `letin_sort_inv`. So what is left of it is (O8) at a
sort index, which the algorithmic line needs anyway, plus two no-confusion
facts: that a sort or an applied inductive does not chain-convert to a product,
and that a `tLetIn` typed at a sort has its body sorted. The first of those two
should now be within reach by the same argument as this file, since it is the
same inversion read at a different head; `letin_sort_inv` is not, and is the
odd one out.

The census reads 2 structural and 45 conditional, up from 43 for the same
reason as in section 130: more recognised conditional routes, not more debt.

### 134. `chain_rigid_not_tProd` too, and validity's residue is one fact away

The owner's reading was that this one could not be proved. It can, by the same
argument as section 133 read at the other two heads, and on strictly FEWER
hypotheses: no relations are accumulated, only the shape, so (O3) is not used
at all. `chain_rigid_not_tProd_of` is in the same file and its assumptions are
the two guard axioms.

**Why it looked harder than it is, which is worth recording.** The ingredient
for the product case, `conv_whnf_tProd_inv`, quantifies its right-hand side, so
it TELLS you the other side is a product. The ingredient for the sort case,
`conv_whnf_tSort_inv`, pins a sort on BOTH sides, so it PRESUPPOSES what the
propagation needs and is of no use for it. That is an artefact of what its
client wanted, not of the relation: the same `depelim`, with the right-hand
side left open, closes every case, and `conv_whnf_tSort_right` is that lemma.
The applied-inductive case needed no work at all, `conv_whnf_mkApps_tInd_inv`
already quantifying its right-hand side.

Two smaller things. `wf_local` is not a premise of the statement and does not
need to be: the chain is either empty, and then the rigid codomain IS the
product, which `rigid_concl_not_tProd` refutes, or its first step types its own
left-hand side at a sort. And `rigid_concl` is preserved by a step exactly
because the two inversions return a sort and an applied inductive
respectively, which is what makes the invariant the right one.

**Where this leaves validity's residue.** Two of the three facts section 130
reduced `telescope_chain_app` to are proved, so `ind_params_of_letin` states
the whole of it in one type:

    wf -> cumul_typing_gaps -> SpecImpliesAlgoTypeStatement
       -> AlgoImpliesSpecCheckStatement -> AlgoImpliesSpecWhnfStatement
       -> no_sort_at_sProp -> relevance_exclusive
       -> letin_sort_inv -> IndParamsStatement

Everything on that list except `letin_sort_inv` is either in the root set or
discharged: (O3) at the two layers is proved in
`Conversion/PCUICSoundnessOf.v`, and `SpecImpliesAlgoTypeStatement` is (O8) at
a sort index, which `AlgoConvSubst` and `AlgoConvSym` already assume. So
`IndParamsStatement`, and with it (G5), `cd_eta_record`'s parameter subslet and
(G2a), is ONE open fact plus (O8) away.

**And `letin_sort_inv` is the odd one out**, as section 130 already suspected.
It is not an inversion of the conversion relation at a head, which is what the
other two were and what the algorithmic layer answers; it is the statement that
a `tLetIn` typed at a sort has its body sorted, and `type_LetIn` concludes at
`tLetIn na b B A`, so a sorting of the `tLetIn` only chain-connects to the
body's type. The argument of this file does not reach it.

### 135. The same at an applied inductive, and `ind_telescope_chain_ind` falls

Two more theorems in `Conversion/PCUICChainProdInj.v`, both by the argument of
sections 133 and 134 read at the third head, and both with only the guard
axioms under them.

**`chain_tInd_inj_of`**: a chain between two applied inductives preserves the
HEAD and the SPINE LENGTH. It needed no new ingredient at all:
`conv_whnf_mkApps_tInd_inv` already quantifies its right-hand side, so unlike
the sort case of section 134 nothing had to be generalised first. What it does
NOT give is the universe instances or the arguments pointwise, and that is not
an omission: `cumul_Ind` compares instances positionwise rather than fixing
them, and the spines relate at the inductive's type AT THAT STEP's instance, so
they do not compose without moving the type.

**`ind_telescope_chain_ind_of`**: the hypothesis `PCUICConstructSpine.v` takes
as `hinj`, PROVED, and on the same hypotheses MINUS (O3), which the shape
propagation does not need. Its three conclusions come out as three different
things:

- `context_assumptions Δ = 0`, because a telescope with an assumption left
  reduces to a PRODUCT and no chain carries a product to an applied inductive:
  that is `chain_prod_shape`, the shape half of section 133's step lemma,
  against `whnf_unique` at the far end;
- `ind = ind'` and `#|l| = #|l'|`, because with no assumptions left the
  telescope reduces to its own codomain, and the chain preserves the head and
  the length of that.

**The one new piece of work was the weak head reduction of a telescope.**
`it_mkProd_or_LetIn Δ C` zeta-reduces its OUTER lets and then either hits an
assumption, and is a `tProd`, or runs out of binders, and is `C` with those
lets substituted. Which of the two happens is decided by
`context_assumptions Δ`, which `subst_context` preserves, so the two cases are
two inductions on the length of `Δ` rather than one case analysis:
`telescope_ind_whred_nil` and `telescope_ind_whred_prod`. Neither needs any
hypothesis at all.

**What this closes.** `ind_telescope_chain_ind` was assumed in exactly one
place, `PCUICConstructSpine.v`, and it is what (G2a) waits on: section 103
recorded that the genuinely absent fact there was the strengthening of this
statement from the LENGTHS of the two spines to their ENTRIES, and that (G2a)
"will close when that does". The lengths half is now closed. The entries half
is the universe instances and the pointwise arguments, which is exactly what
the paragraph above says does not compose, so it is the next thing to look at
rather than a consequence of this.

Three of the branch's four injectivity-of-type-constructor facts are now
proved, all by the same argument and all resting on (O8) at a sort index:
`tProd` (section 133), the two no-confusion instances (section 134), and the
applied inductive here. The fourth, sort injectivity proper
(`chain_sorts_statement`), is NOT reachable this way: its per-step inversion
leaves `cd_PI`, guarded by `is_irrelevant (tSort s)`, which unfolds to another
instance of the very statement built from a different derivation, with no
decreasing measure. That is the same wall section 8 of
`Conversion/PCUICSortRelevance.v` records, and it is why `no_sort_at_sProp`
stays a hypothesis of every theorem in this file.

### 136. The entries half, and what it takes to compose two spines

Section 135 left the strengthening of `ind_telescope_chain_ind` from the
LENGTHS of the two spines to their ENTRIES as the next thing to look at, and
said it was not a consequence of the lengths. It is proved now, in the same
file, and the reason it needed its own device is worth the entry.

**What a step gives.** `conv_whnf_mkApps_tInd_inv` returns, per step, the
universe instances compared at `Conv` and a `conv_spine` whose entries are
compared at the SUCCESSIVE DOMAINS of the inductive's type at THAT STEP's
instance. So two consecutive steps compare their entries at different types,
and `cumul_Trans` composes only at a fixed index.

**What composes.** The instances do, by `cmp_universe_instance_trans`, which
was already there. The entries do not, and the answer is the one `Chain` gives
for types, one level down: a chain of `Conv` conversions at ARBITRARY indices,
`TChain`, since the entries are TERMS and their types are not sorts, so the
sort-indexed `Chain` of section 126 does not apply to them. `conv_spine_All2`
forgets at which domain each entry was compared, (O3) brings each back to the
specification, and `All2_trans` with `tchain_app` composes them pointwise.

So `chain_tInd_inj_of` now concludes the head, the instances at `Conv`, and
`All2 (TChain Γ) args args'`; the length is `All2_length` of the third.

**At the telescope**, `ind_telescope_chain_ind_entries` says the same, with one
thing exposed that the lengths version could leave implicit: the spine the
chain relates to `l'` is not `l` but `l` with the telescope's lets substituted
into it, which is what the zeta reduction produces and what a consumer that has
replayed the telescope holds. That spine is returned as `l0`, together with the
reduction that reaches it and `#|l0| = #|l|`.

**What this does and does not settle for (G2a).** Section 103 said the
genuinely absent fact was that `branch_spine_subst_stmt` "has to identify the
constructor application's own parameters with `p.(pparams)`, and its universe
instance with `p.(puinst)`, and neither follows from a count". Both
identifications are now available: the instance as a `cmp_universe_instance` at
`Conv`, the parameters as a pointwise `TChain`. What is NOT done is (G2a)
itself: it still has to build a SUBSLET out of them, and a chain of conversions
is not a substitution. So this closes the fact section 103 named and leaves the
assembly, which is a different kind of work.

`TChain` is defined locally in `Conversion/PCUICChainProdInj.v`. If anything
else comes to need it, it belongs next to `Chain` in
`Conversion/PCUICSortRelevance.v`, and the two should be introduced together
there, since they are the same device at the two levels.

### 137. (G2a) is NOT closable, and what blocks it is the congruence of section 125

`branch_spine_subst_stmt` was attempted and is not proved. The fact section 8
of `PCUICConstructSpine.v` named as the one genuinely absent thing IS supplied
now, by section 136, so that part of its account is discharged; what blocks the
assembly is something that account did not anticipate, and it is worth being
precise because it changes what should be built next.

**The trace.** `construct_ind_ind_eq` produces
`subslet Σ Γ (List.rev args) (smash_context [] cs_telescope)`, where
`cs_telescope` is the constructor's own type telescope at the CONSTRUCTOR's
universe instance `ui`, parameters included.
`branch_spine_subst_stmt` asks for a subslet over
`case_branch_context ci.(ci_ind) mdecl p br cdecl`, which unfolds to
`subst_context (List.rev p.(pparams)) 0` of `cstr_branch_context` at
`p.(puinst)`, binder names reset. Three steps separate them, and section 8
listed them: split at the parameters, commute `smash_context` past the split,
unsmash. Every lemma those need is in the tree.

**But the two contexts are built from DIFFERENT parameters and a DIFFERENT
instance**, and only convertibly so. A well typed constructor application
reaches its ambient type through `type_Cumul` steps, so its own parameters are
CONVERTIBLE to `p.(pparams)` and its instance comparable to `p.(puinst)`, never
equal; that is not a defect of the injectivity statement, it is what injectivity
can possibly give. Moving the subslet across therefore means substituting two
pointwise CONVERTIBLE lists into the same context and relating the results.

That is **the substitution congruence at MANY holes**: the induction section 125
designed, and section 126 parked with the sentence "The general congruence is
still unproved and still wants the induction; nothing in the development asks
for it." **That sentence is now wrong.** (G2a) asks for it. The instance half is
free, `typing_univ_instance_congr` applied pointwise.

**Why the one-hole congruence does not do.** (G4) substitutes at the LAST
variable, which is why it is a beta redex and why it is three rules. The
parameters sit in the middle of a spine, which is (G5)'s situation, and (G5)
needed the residual typed under the binder, which is the spine machinery. At
many holes at once neither dodge applies.

**So the order of work has changed.** Before this, the projection cluster and
the constructor cluster both waited on the inversion, and the inversion is now
three quarters done (sections 133 to 136). What (G2a) waits on is not the
inversion at all but the congruence, and the design for it is already written
down in section 125: a triple motive, two target contexts, stability re-proved
as the first two components so that no substitution has to be a `usubst`.
Fourteen cases, five of them one-liners, with `type_Case`, `type_Fix` and
`type_CoFix` needing the primed side of their own premise records the way
`csc_ui` and `cbt_ui` do for the universe congruence. That is the next thing to
build for (G2a), and it is a different kind of work from the last four sections.

---

## 138. The substitution congruence at many holes is proved

`Typing/PCUICSubstCongr.v` now carries `typing_subst_congr`, the fact section
125 designed and sections 126 and 137 kept deferring:

    Theorem typing_subst_congr {Γ t A} :
      Σ ;;; Γ |- t : A ->
      forall Δ Δ' σ σ', conv_subst Γ σ σ' Δ Δ' ->
        Σ ;;; Δ ⊢ t.[σ] ≤s[Conv] t.[σ'] : A.[σ]

`Print Assumptions` on it reports the guard condition and the primitive integer
and float axioms, and nothing else. No open statement of this development is
involved, so the congruence is available to every consumer unconditionally.

**The design that worked is not the one section 125 wrote down.** Section 125
proposed a triple motive over a single target context, with stability re-proved
as its first two components so that no substitution had to be a `usubst`. What
is proved here is simpler: the record

    Record conv_subst (Γ : context) (σ σ' : nat -> term) (Δ Δ' : context) := {
      cs_wf : wf_local Σ Δ ; cs_wf' : wf_local Σ Δ' ;
      cs_left : Σ ;;; Δ ⊢ σ : Γ ; cs_right : Σ ;;; Δ' ⊢ σ' : Γ ;
      cs_cc : cumul_ctx Σ Δ Δ' ;
      cs_conv : forall x decl, nth_error Γ x = Some decl ->
                  Σ ;;; Δ ⊢ σ x ≤s[Conv] σ' x : ((lift0 (S x)) (decl_type decl)).[σ] }

gives each substitution its OWN target context, so each is a `well_subst` into
its own extension and `well_subst_Up'` builds the `vdef` binder case outright.
That is the clause that refuted every single-target design: `usubst` demands
that a let-bound variable's body be preserved, and with one target context the
primed substitution cannot satisfy it. With two targets the obstruction is
gone, and `cs_cc` is what carries a premise established at `Δ'` back to `Δ`,
by `context_cumulativity_typing`, whenever a rule states all its premises at a
single context. The motive is therefore a plain

    sc_pred Γ t A := forall Δ Δ' σ σ', conv_subst Γ σ σ' Δ Δ' ->
                      Σ ;;; Δ ⊢ t.[σ] ≤s[Conv] t.[σ'] : A.[σ]

and the conversion half of the mutual induction is `unit`: the nested
conversion derivation of `type_Cumul` moves by `cumulSpec0_inst`, not by an
induction hypothesis. All 29 conversion cases are one line each.

**What the fourteen typing cases cost.** `type_Rel` is the record's own field.
`type_Sort`, `type_Const`, `type_Ind` and `type_Construct` are reflexivity at
the instantiated type, since their subjects are closed. `type_Prod`,
`type_Lambda`, `type_LetIn` and `type_App` are the corresponding congruence
rule plus one binder lemma. `type_Proj` is the closedness of the declaration's
projection type. `type_Case`, `type_Fix` and `type_CoFix` are the long ones,
and they needed two pieces of scaffolding:

  * `conv_subst_app`, the record under a whole context extension, proved by
    iterating `conv_subst_Up` and `conv_subst_Up'` over the extension. It is
    what supplies the induction hypotheses for the predicate context, the
    branch contexts and the fix context, and it is the lemma section 125 did
    not anticipate.
  * `csc_to_inst` and `cbt_to_inst`, which rebuild PCUICInstTyp's conjoined
    premises from ours. Its `csc_inst` and `cbt_inst` carry `typing` paired
    with the instantiation predicate, ours carries `typing` paired with
    `sc_pred`, and `type_inst` turns the first component into the second, so
    the two `tCase` side-condition records map across field by field.

The primed halves of those three rules are then PCUICInstTyp's own transports
run at `σ'` into `Δ'`, followed by `csc_cumul_ctx`, `cbt_cumul_ctx`,
`context_cumulativity_wf_local` and `context_cumulativity_typing` over
`cs_cc`. That is exactly the move `Typing/PCUICUnivInstanceCongr.v` makes with
`ctx_conv_ui`, and this section is that file with a term substitution in place
of a universe one.

**What this unblocks.** `branch_spine_subst_stmt`, and through it (G2a): the
constructor spine's parameters are only CONVERTIBLE to the predicate's, so
moving a `subslet` across means substituting two pointwise convertible lists
into the same context, which is this congruence and nothing else. The sentence
in section 126 that "nothing in the development asks for it" was already wrong
by section 137; it is now also moot.

---

## 139. `branch_spine_subst_stmt`: one of its three steps is done, and the
## remaining blocker is not the one section 137 named

Attempting `branch_spine_subst_stmt` with the congruence of section 138 in hand
produced one theorem and one correction to the plan.

**Done: the unsmashing.** Section 8 of PCUICConstructSpine.v listed three
missing steps, the third being that the statement's substitution is
`mk_ctx_subst` over a branch context that still has its let-ins, while section
6 produces a `subslet` for `smash_context [] Δ`, which has dropped them. That
step is now closed. Section 5b of the same file proves

    arity_spine_ctx_inst : #|args| = context_assumptions Δ ->
      arity_spine Σ Γ (it_mkProd_or_LetIn Δ B) args B' ->
      ctx_inst (typing Σ) Γ args (List.rev Δ)

by the induction of `arity_spine_subslet`, from the outermost binder in: an
assumption is a `ctx_inst_ass` and carries the argument's typing, a definition
is a `ctx_inst_def` and carries none, which is exactly the asymmetry between
`arity_spine_ass` and `arity_spine_def`. The degenerate case, a spine that
stops at a let-in, is `ctx_inst_no_assumptions`, proved beside it. The record
`constructor_spine` now carries the result as a field, `cs_ctx_inst`, next to
`cs_subslet`, and PCUICCasePredicate's `ctx_inst_context_subst` and
`ctx_inst_subslet` read the `context_subst` and the `subslet` off it. Nothing
new is assumed.

**The correction.** Section 137 said that what (G2a) waits on is the
substitution congruence at many holes. That congruence is now a theorem
(section 138), and it is still not enough, for a reason of SHAPE rather than of
strength.

`ind_telescope_chain_ind_entries` returns `All2 (TChain Γ)` on the entries: per
entry a CHAIN of conversions, each step at its own type index, because `Chain`
composes what `cumul_Trans` cannot, its index being fixed.
`typing_subst_congr` wants the opposite: its `conv_subst` record asks, per
variable, for ONE conversion at the type the telescope prescribes,
`((lift0 (S x)) (decl_type decl)).[σ]`. Collapsing a chain into a single
conversion at a prescribed type is uniqueness of types, which this branch does
not have; `PCUICPrincipality.v` is not in the build and nothing replaces it.

**What removes it, and it is not uniqueness of types.** A SINGLE step of the
chain already gives more than a `TChain` step. `step_ind` obtains a
`conv_spine`, whose entries are compared at the successive domains of
`idecl.(ind_type)@[u]` under the preceding entries, and that is exactly the
type `conv_subst` prescribes. So one step builds a `conv_subst` outright, from
the declared telescope at that step's instance. What the chain loses is only
the COMPOSITION, and the composition can be performed at the DECLARED
telescope rather than at an abstract pair of types: at step k the comparison
happens at `ind_type@[u_k]` under `args_k`, and that type converts to
`ind_type@[u_0]` under `args_0` by `typing_univ_instance_congr` (the instances
are related, and `cmp_universe_instance` at `Conv` is transitive) followed by
`typing_subst_congr` on the induction hypothesis. One `cumul_Cumul` then moves
the step to the reference type and one `cumul_Trans` composes it. No
injectivity of `tProd` is needed for this, because both heads are the SAME
declared telescope and their products are exposed syntactically, which is the
whole reason to phrase the composition over the telescope and not over two
arbitrary convertible types.

So the next thing to build is a strengthening of `chain_ind_gen` in
Conversion/PCUICChainProdInj.v whose output is a `conv_subst` over the declared
parameter-and-indices telescope rather than an `All2 (TChain Γ)`, carrying that
record as the induction's invariant. That is what section 138 bought, one step
removed from where section 137 expected to spend it: the congruence is not
applied to the parameters at the end, it is applied inside the injectivity
proof, to keep the entries at a single type as the chain is composed.

The first two of section 8's three steps, splitting at the parameters and
commuting `smash_context` past the split, are untouched and remain pure
syntax, with `smash_context_subst`, `expand_lets_smash_context`,
`smash_context_app`, `subslet_app_inv` and `subslet_app` all already in the
tree.

---

## 140. The congruence in list form, and its transitivity

Strengthening `chain_ind_gen` to produce a `conv_subst` needs the congruence in
a shape the chain can compose. Two pieces of that are now in
`Typing/PCUICSubstCongr.v`, both at no open assumption beyond the guard
condition.

**The list form.** Every consumer has a `subslet`, not a sigma substitution:
the constructor spine, the case's parameters and the projection's telescope all
arrive as lists. `conv_subslet` is the pair of related `subslet`s, mirroring
`PCUICSubslet.subslet` constructor for constructor:

    Inductive conv_subslet (Γ : context) : list term -> list term -> context -> Type :=
    | conv_subslet_nil : conv_subslet Γ [] [] []
    | conv_subslet_ass Δ s s' na T a a' :
        conv_subslet Γ s s' Δ ->
        Σ ;;; Γ |- a : subst0 s T -> Σ ;;; Γ |- a' : subst0 s' T ->
        Σ ;;; Γ ⊢ a ≤s[Conv] a' : subst0 s T ->
        conv_subslet Γ (a :: s) (a' :: s') (Δ ,, vass na T)
    | conv_subslet_def Δ s s' na T b : …

Each side is a `subslet` (`conv_subslet_left`, `conv_subslet_right`), and the
pair turns into a `conv_subst` by `subslet_well_subst`, the index arithmetic
being `conv_subslet_nth`: at a variable below the substitution the clause is
the constructor's own conversion, above it both substitutions are `ids` and
`cumul_Refl` closes it. That gives

    typing_subst_congr_list :
      wf_local Σ Γ -> conv_subslet Γ s s' Δ ->
      Σ ;;; Γ ,,, Δ |- u : A ->
      Σ ;;; Γ ⊢ subst0 s u ≤s[Conv] subst0 s' u : subst0 s A

which is the shape `branch_spine_subst_stmt` and the projection telescope want.

**Transitivity.** `conv_subslet_trans` composes two of these at the same
context. It is the reason the list form was built: a conversion chain relates
its ends through intermediate spines, each consecutive pair a `conv_subslet`,
so collapsing the chain is exactly this composition. The content is that the
two conversions to be composed sit at DIFFERENT types, `subst0 s0 T` and
`subst0 s1 T`, and what moves the second to the first is
`typing_subst_congr_list` applied to `T` itself, followed by one `cumul_Cumul`
and one `cumul_Trans`. So the congruence is spent on the declaration's TYPES,
not on the entries, which is the shape section 139 predicted.

**What is still missing for the chain.** Two steps, in this order:

  1. `conv_spine` to `conv_subslet`. A single step of the chain gives a
     `conv_spine` over the inductive's declared type, whose entries are
     compared at exactly the types a `conv_subslet` prescribes. Turning one
     into the other is the induction of `arity_spine_ctx_inst` (section 139)
     with one addition: the spine types the PRIMED entries at the UNPRIMED
     types, `a' : A.[s]` rather than `A.[s']`, so each has to be retyped by
     `type_Cumul` along `typing_subst_congr_list` on the declaration's type.
     That is the same move `conv_subst_Up'` makes under a binder.
  2. Changing the universe instance. The two consecutive spines are over the
     same declared telescope at DIFFERENT instances, `Ξ@[u_k]` and
     `Ξ@[u_(k+1)]`, and `conv_subslet_trans` wants one context. Transporting a
     `conv_subslet` from one to the other is `typing_univ_instance_congr_decl`
     per declaration, instantiated by the substitution built so far, so it is
     again an induction whose invariant is the transported prefix. Stated
     generally it is transport along a `cumul_ctx` between the two telescopes,
     which is how it should be proved, since nothing in it is about universes.

With those two, `chain_ind_gen` composes its steps with `conv_subslet_trans`
and returns a `conv_subslet` over the declared parameter-and-indices telescope
instead of an `All2 (TChain Γ)`. `Typing/PCUICSubstCongr.v` is now imported by
`Conversion/PCUICChainProdInj.v`, which the build confirms introduces no cycle,
so the strengthening can be written where `chain_ind_gen` lives.

---

## 141. A `conv_spine` is a `conv_subslet`, and one spec observation

The first of the two steps section 140 left is done.
`Conversion/PCUICChainProdInj.v` now proves

    conv_spine_conv_subslet :
      wf Σ -> cumul_typing_gaps Σ ->
      wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ) ->
      #|args| = context_assumptions Ξ ->
      conv_spine (cumulSpec0 … Conv) (typing Σ) Γ (it_mkProd_or_LetIn Ξ C) args args' T ->
      ∑ s s', conv_subslet Γ s s' Ξ

and the general form it is proved from, `conv_spine_conv_subslet_gen`, which
carries the `conv_subslet` built so far as an ACCUMULATOR over the part of the
telescope already consumed. Only `wf Σ` and the gaps record are needed, and the
gaps only for `cumulSpec0_typing`; none of the five algorithmic hypotheses of
that section is used, which the theorem's type now shows.

**Why an accumulator and not a peeled telescope.** A `conv_spine` types its
PRIMED entries at the UNPRIMED types: its recursion substitutes the LEFT entry,
so the primed side never receives a type of its own, while `conv_subslet` asks
for `a' : subst0 s' T`. Each primed entry therefore has to be retyped by
`type_Cumul` along `typing_subst_congr_list` applied to the DECLARATION's type,
and that congruence needs the relation already established for the outer part.
Carrying it as the induction's invariant makes it available exactly when it is
needed; peeling the telescope from the inside would ask for the relation before
it exists. The same shape as `conv_subst_Up'`, one level up.

The only syntax the induction needs beyond what was in the tree is
`subst_app_context_gen`, the context analogue of `subst_app_simpl`; upstream it
is in `PCUICSpine.v`, which is not on this branch, so it is proved locally.

**The spec observation.** `conv_spine` has NO let-in step: its only cons rule
requires the head to be a `tProd`. `cd_Ind` walks `idecl.(ind_type)@[u]`, which
by `ind_arity_eq` is `it_mkProd_or_LetIn (ind_params ,,, ind_indices) (tSort _)`,
and in PCUIC those telescopes may contain `vdef` entries. So `cd_Ind` can relate
two applied inductives only when the spine stops before the first let, and in
particular an inductive whose PARAMETERS begin with a let-in can be compared
only at the empty spine. Either the rule should zeta-reduce the declared type
before walking it, or `conv_spine` should gain a let step mirroring
`arity_spine_def`. The second is the smaller change and matches what
`arity_spine` already does. Nothing in the present development trips on this,
since the lemma above handles the let case (the entries are then related by the
congruence on the let's BODY), but the rule as written is weaker than intended.
Flagged rather than changed, since it is a change to the specification.

**What is still missing** is only the second step of section 140: the two
consecutive spines of a chain are over the same declared telescope at DIFFERENT
universe instances, `Ξ@[u_k]` and `Ξ@[u_(k+1)]`, while `conv_subslet_trans`
wants one context. Transport is `typing_univ_instance_congr_decl` per
declaration, instantiated by the substitution built so far, so it is again an
induction whose invariant is the transported prefix; stated generally it is
transport of a `conv_subslet` along a `cumul_ctx` between the two telescopes.
Packaging the result for `step_ind` also wants
`wf_local Σ (Γ ,,, (ind_params ,,, ind_indices)@[u])`, which the tree does not
yet have: there is no lemma turning `isType Σ Γ (it_mkProd_or_LetIn Δ T)` into
`wf_local Σ (Γ ,,, Δ)`, and that is the iterated form of `inversion_Prod_dom`
and `inversion_LetIn_decl` of PCUICValidity.v.

---

## 142. Transport of a `conv_subslet` along a conversion of its context

The second step of section 140 is the substance of what the chain still needs,
and it is now proved, in its general form: a `conv_subslet` moves from one
context to any context its own converts to.

    conv_ctx_rel Γ Ξ0 Ξ1 :=
      All2_fold (fun Ξ0r _ => All_decls_alpha_pb Conv (conv_typed2 (Γ ,,, Ξ0r))) Ξ0 Ξ1

    conv_subslet_conv_ctx :
      wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ0) -> assumption_context Ξ0 ->
      conv_ctx_rel Γ Ξ0 Ξ1 -> conv_subslet Γ s s' Ξ1 -> conv_subslet Γ s s' Ξ0

`conv_typed2` is the per-declaration relation: the conversion plus the typing
of BOTH sides, where `PCUICContextConversionTyp.cumul_typed` carries only the
right one. Both are needed because the transport retypes the entries in both
directions and `type_Cumul` wants the conversion and the typing at one sort.
The entries themselves move by substituting the declaration's conversion with
the substitution built so far, which is `conv_subslet_subst_conv`, proved
beside it from `cumulSpec0_inst` and `subslet_well_subst`.

**Why assumption contexts.** At a `vdef` the substitution's entry IS the let's
body, so two contexts whose bodies merely CONVERT do not share a substitution
at all, and no transport at a fixed `s` can exist. The restriction is not
felt where this is used: `conv_spine` has no let step either (section 141), so
a spine that exhausts a telescope's assumptions has already stopped at the
first let.

**How the chain now composes.** Given a chain step 0 with
`conv_subslet Γ s0 s1 (Ξ@[u0])` and step 1 with `conv_subslet Γ s1 s2 (Ξ@[u1])`,
`conv_subslet_conv_ctx` moves the second to `Ξ@[u0]` and `conv_subslet_trans`
(section 140) composes them. Both halves are theorems.

**What is left is producing the hypothesis.** Nothing about universes is in
the transport; what a caller has to supply for the chain is
`conv_ctx_rel Γ (Ξ@[u0]) (Ξ@[u1])` for the declared parameter-and-indices
telescope. Per declaration that is
`Typing/PCUICUnivInstanceCongr.typing_univ_instance_congr_decl` for the
conversion and `typing_subst_instance` for the two typings, and it needs three
things the tree does not have yet:

  1. the telescope's well-formedness at the declaration's own universes, which
     means inverting `it_mkProd_or_LetIn Ξ (tSort _)` into `wf_local`.  For an
     ASSUMPTION telescope that is an induction on `inversion_Prod_dom` of
     PCUICValidity.v plus a codomain twin of it, which is not there and is the
     same three-line `depind`.  For a telescope with lets it is NOT
     straightforward: `type_LetIn` types its body at an arbitrary type, so
     concluding that the body is a type again needs the conversion
     `tLetIn na b B A ≃ tSort s` inverted, which is injectivity territory.
     The assumption-context restriction of the transport makes this moot.
  2. weakening the conversion by `Γ`, which is
     `Typing/PCUICWeakeningTyp.weakening_cumulSpec0` at `Γ := []` together with
     the closedness of the declared telescope
     (`declared_inductive_closed_pars_indices`) to see that the lifts are the
     identity;
  3. the right-hand typing at the LEFT context, `Σ ;;; Γ ,,, Ξr@[u0] |- T@[u1] : _`,
     which `typing_subst_instance` gives at `Ξr@[u1]` and
     `context_cumulativity_typing` moves across, the context conversion being
     the prefix of the `conv_ctx_rel` under construction.  So it is one
     induction, with the relation built so far as its invariant, in the same
     shape as everything else in this cluster.

---

## 143. The declared telescope at two instances, and the chain's composition

The hypothesis section 142 left to be produced is produced, and with it the
composition the chain performs is a single theorem.
`Conversion/PCUICChainProdInj.v` now carries

    conv_ctx_rel_subst_instance :
      lookup_env Σ.1 c = Some decl ->
      wf_local (Σ.1, universes_decl_of_decl decl) Ξ ->
      consistent_instance_ext Σ (universes_decl_of_decl decl) u0 ->
      consistent_instance_ext Σ (universes_decl_of_decl decl) u1 ->
      cmp_universe_instance (compare_universe Σ Conv) u0 u1 ->
      wf_local Σ Γ ->
      conv_ctx_rel Γ Ξ@[u0] Ξ@[u1]

and, putting it together with sections 140 and 142,

    conv_subslet_trans_ui :
      … the same declaration hypotheses … ->
      wf_local Σ (Γ ,,, Ξ@[u0]) -> assumption_context Ξ ->
      conv_subslet Γ s0 s1 Ξ@[u0] -> conv_subslet Γ s1 s2 Ξ@[u1] ->
      conv_subslet Γ s0 s2 Ξ@[u0]

which is exactly what a chain does at each of its steps. `Print Assumptions`
reports the guard condition and nothing else; the gaps record and `wf Σ` are
explicit arguments.

**What the production needed, and it was only two adjustments.** The
congruence itself is `Typing/PCUICUnivInstanceCongr.typing_univ_instance_congr_decl`
applied to each declaration of the telescope, which is available at the
declaration's own universes through `weaken_lookup_on_global_env'`. It lands in
the telescope ALONE, so it is weakened by the ambient context
(`cumulSpec0_weaken_ctx`, proved in `Typing/PCUICSubstCongr.v`: the weakening
of Typing/PCUICWeakeningTyp.v inserts the new context in the middle and lifts
what is under it, but everything under it here is closed, so both lifts are the
identity and the statement is the plain one), and it gives a conversion but no
typings, which `cumulSpec0_typing` reads off it. That second adjustment is why
the lemma lives in Conversion/PCUICChainProdInj.v rather than beside the
congruence: it is the only place in this cluster that spends the gaps record.

The section 142 worry about needing the telescope's `wf_local` by inverting
`it_mkProd_or_LetIn` did not materialise. The lemma takes that `wf_local` at
the declaration's universes as a hypothesis, where a caller reads it off
`on_declared_inductive` rather than off the arity, and the instantiated
`wf_local Σ Ξ@[u]` it needs internally is `wf_local_subst_instance_decl`.

**So the strengthening of `chain_ind_gen` is now assembly.** Each step gives a
`conv_spine` (`step_ind`), a `conv_spine` gives a `conv_subslet`
(`conv_spine_conv_subslet`, section 141), and two consecutive `conv_subslet`s
compose (`conv_subslet_trans_ui`). What is left is the bookkeeping of the
induction over the chain: carrying the declaration facts for the inductive, the
`wf_local` of `Γ ,,, (ind_params ,,, ind_indices)@[u]`, and the
`assumption_context` restriction that both `conv_spine` and the transport
impose. That restriction is the one recorded in section 141: `cd_Ind` cannot
walk past a let in the declared telescope either, so it costs nothing that is
not already lost.

---

## 144. `chain_ind_gen` strengthened: the entries as a `conv_subslet`

The assembly is done. `Conversion/PCUICChainProdInj.v` now carries

    chain_ind_subslet :
      Chain Σ Γ X Z -> declared_inductive Σ i mdecl idecl ->
      wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
      assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
      wf_local Σ Γ ->
      #|args| = context_assumptions (ind_params mdecl ,,, ind_indices idecl) ->
      whred Γ X (mkApps (tInd i univ) args) ->
      ∑ univ' args',
        whred Γ Z (mkApps (tInd i univ') args')
        × cmp_universe_instance (compare_universe Σ Conv) univ univ'
        × (((univ' = univ) × (args' = args))
           + (consistent_instance_ext Σ (ind_universes mdecl) univ
              × consistent_instance_ext Σ (ind_universes mdecl) univ'
              × conv_subslet Γ (List.rev args) (List.rev args')
                  ((ind_params mdecl ,,, ind_indices idecl)@[univ])))

where the old `chain_ind_gen` returned `All2 (TChain Γ) args args'`. `Print
Assumptions` reports the guard condition and nothing else; the gaps record and
the four algorithmic hypotheses of the section are explicit arguments, as
before.

**The pieces, and what each contributed.** `step_ind_spine` is `step_ind` with
the `conv_spine` KEPT instead of collapsed into a `TChain`, which is the whole
point: a single step never lost anything, the chain did.
`conv_spine_conv_subslet` (section 141) turns that spine into the pair of
related substitutions, and `conv_subslet_trans_ui` (section 143) composes two
consecutive ones over the telescope at two instances. The induction over the
chain is then bookkeeping: the declaration is identified across steps by
`declared_inductive_inj`, the spine lengths propagate by `conv_spine_length`,
and the `wf_local` of `Γ ,,, (ind_params ,,, ind_indices)@[u]` is
`wf_local_subst_instance_decl` followed by `wf_local_weaken`, a plain weakening
by a closed context added to `Typing/PCUICSubstCongr.v` beside
`cumulSpec0_weaken_ctx`.

**Two statements upstream were strengthened.**
`Conversion/PCUICAlgoConvProps.conv_whnf_mkApps_tInd_inv` and its checking-layer
companion `Conversion/PCUICAlgoConvSym.conv_check_mkApps_tInd_inv` now also
return the two `consistent_instance_ext`s, which `cd_Ind` carries and they were
dropping. Nothing is assumed for that; the four call sites were adjusted.

**Why the conclusion is a disjunction.** A chain of length zero relates a spine
to itself, and nothing in the hypotheses types that spine, so the reflexive
`conv_subslet` is not available at the base case. A caller that has the
spine's own subslet collapses the disjunction at once; one that does not gets
the honest statement, which is still enough to see that the two spines agree
when the chain does not move the weak head normal form.

**The `assumption_context` restriction** is the one section 141 recorded:
`conv_spine` has no let step, so `cd_Ind` cannot walk past a let in the declared
telescope either, and the transport of section 142 cannot cross one. It is a
restriction of the SPECIFICATION, not of these proofs, and the note there says
what the two possible repairs are.

---

## 145. Injectivity with the entries, and what `branch_spine_subst_stmt` still
## needs

Two short additions put the chain machinery in the form the constructor spine
will call it at.

`Conversion/PCUICChainProdInj.chain_tInd_inj_subslet` is `chain_tInd_inj_of`
with the entries as a `conv_subslet` rather than an `All2 (TChain Γ)`: given a
chain between two applied inductives, the heads are equal, the instances are
comparable, and either the chain did not move the weak head normal form or the
two spines are related as substitution lists over the declared
parameter-and-indices telescope.

`Typing/PCUICSubstCongr.conv_subslet_skipn` splits off the OUTER half of such a
relation. The parameters of an inductive sit outside its indices, so this is
how the relation between two full spines yields the relation between their
PARAMETER halves, which is the half `branch_spine_subst_stmt` wants. Only this
direction exists: the inner half's primed entries are typed against the
unprimed outer substitution, which is not what a `conv_subslet` over the inner
context alone would say.

**The remaining distance for `branch_spine_subst_stmt`, in four steps.**

  1. A variant of `PCUICConstructSpine.construct_ind_ind_eq` that KEEPS the
     conversion chain from the constructor's residual conclusion to the ambient
     type. Its proof already has that chain; it consumes it with the injectivity
     hypothesis and throws it away. With the chain in hand,
     `telescope_ind_whred_nil` turns the residual telescope into a weak head
     normal form and `chain_tInd_inj_subslet` relates the two spines. The one
     arithmetic fact it needs is
     `#|l0| = context_assumptions (ind_params ,,, ind_indices)`, which is
     `cs_concl_length` together with `onNpars` and
     `#|cstr_indices cdecl| = context_assumptions (ind_indices idecl)`, the
     latter read off the `ctx_inst` of `on_cindices`.
  2. `conv_subslet_skipn`, giving the parameter halves.
  3. Identifying the constructor's own conclusion parameters with
     `firstn (ind_npars mdecl) args`. This is the part of upstream's
     `Construct_Ind_ind_eq` that has no counterpart here yet: it reads
     `type_of_constructor`'s conclusion, whose parameter spine is
     `to_extended_list (ind_params mdecl)`, through the arity spine that
     consumed `args`. Nothing about conversion enters, it is the arity spine's
     own bookkeeping.
  4. Transporting the branch context's subslet from the constructor's
     parameters and instance to the case's, which is
     `typing_subst_congr_list` and `conv_subslet_conv_ctx` on the relation step
     2 produces, and then the second component, that the branch's type converts
     to the case's own type, by the same congruence on
     `case_branch_type`'s second projection.

Steps 1 and 2 are short. Step 3 is the arity bookkeeping and step 4 is the
substantive use of the congruence; neither is blocked on anything open.

---

## 146. Steps 1 and 2: the constructor's conclusion spine, related to the
## ambient one

`Conversion/PCUICChainProdInj.construct_ind_spine_conv` does the first two of
the four steps section 145 listed:

    telescope_chain_app Σ ->
    declared_constructor Σ (ind, k) mdecl idecl cdecl ->
    wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
    assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
    wf_local Σ Γ ->
    Σ ;;; Γ |- mkApps (tConstruct ind k u) args : mkApps (tInd ind' u') args' ->
    (ind = ind')
    × ∑ l0, #|l0| = context_assumptions (ind_params mdecl ,,, ind_indices idecl)
        × cmp_universe_instance (compare_universe Σ Conv) u u'
        × (((u' = u) × (args' = l0))
           + (… consistencies …
              × conv_subslet Γ (List.rev l0) (List.rev args')
                  ((ind_params mdecl ,,, ind_indices idecl)@[u])
              × conv_subslet Γ (skipn #|ind_indices idecl| (List.rev l0))
                               (skipn #|ind_indices idecl| (List.rev args'))
                               ((ind_params mdecl)@[u])))

The last component is the PARAMETER half, which is what
`branch_spine_subst_stmt` needs. `Print Assumptions` reports the guard
condition and nothing else; `telescope_chain_app` and the section's algorithmic
hypotheses are explicit arguments.

**What it took.** `construct_ind_ind_eq` already builds the conversion chain
from the constructor's residual conclusion to the type the derivation ends at
and then discards it; here the same three steps are replayed
(`construct_app_arity_spine`, `type_of_constructor_shape`,
`arity_spine_ind_concl`) and the chain is kept. The residual telescope has no
assumptions, so `telescope_ind_whred_nil` zeta-reduces it to an applied
inductive, `chain_ind_subslet` (section 144) turns the chain into the relation
between the two spines, and `conv_subslet_skipn` (section 145) splits off the
parameters.

The one arithmetic fact, that the constructor's conclusion spine is as long as
the declared telescope has assumptions, is `cs_concl_length` together with
`onNpars` and a new `cstr_indices_length`: a constructor has as many indices as
its inductive, read off the `ctx_inst` of `on_cindices` by a local
`ctx_inst_length` (upstream's lives in `PCUICSpine.v`, which is not on this
branch).

**Two hypotheses are worth noting.** The `assumption_context` restriction is the
specification limitation of section 141 and is not removable here. The
`wf_local` of the declared telescope at the declaration's own universes is a
declaration invariant: its parameter half is `onParams`, and its index half
wants `ind_arity_eq` and `onArity` inverted through `it_mkProd_or_LetIn`, which
is the lemma section 142 identified as missing and which nothing yet needs
enough to justify writing.

**What is left for `branch_spine_subst_stmt`** is steps 3 and 4 of section 145:
identifying the constructor's own conclusion parameters with
`firstn (ind_npars mdecl) args`, which is arity-spine bookkeeping with no
conversion in it, and then transporting the branch context's subslet and the
branch type across the relation above with `typing_subst_congr_list` and
`conv_subslet_conv_ctx`.

---

## 147. Step 3, the substitution half: the residual conclusion is the declared
## one substituted

`arity_spine_ind_concl` records only the LENGTH of the residual conclusion
spine. What the parameters need is its CONTENT, and
`PCUICConstructSpine.arity_spine_whred_concl` now gives it:

    #|args| = context_assumptions Δ ->
    arity_spine Σ Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind uu) l)) args T0 ->
    ∑ s, context_subst Δ args s
         × whred Γ T0 (mkApps (tInd ind uu) (map (subst0 s) l))

so the type the spine arrives at weak head reduces to the DECLARED conclusion
with the telescope substituted, and the substitution is the one `context_subst`
names. It does the two halves at once, the spine's own steps and the zeta of
the trailing lets that `telescope_ind_whred_nil` did separately, because the
substitution has to be threaded through both.

The induction consumes the telescope from the OUTSIDE while `context_subst`
recurses from the inside, so the two `context_subst_snoc_ass` and
`context_subst_snoc_def` beside it build the relation at the outermost
declaration. They are where the `subst_app_simpl` bookkeeping lives.

`construct_ind_spine_conv` now uses it, and exposes what it produces: the
telescope `Δ`, the declared conclusion spine `l`, the substitution `s`, the
shape equation for `type_of_constructor`, the `context_subst`, and the two
spines related as `map (subst0 s) l` against `args'`.

**What is left of step 3** is pure syntax on the declaration, with no
conversion in it. `type_of_constructor_shape` has to expose `Δ` and `l` in
their SPLIT form, `Δ = Δa ,,, Δp` with `Δp` the parameters and `l`'s parameter
segment `to_extended_list_k (ind_params mdecl) #|cstr_args cdecl|` (the
instance and the `inds` substitution act as the identity on it, both being
substitutions of `tRel`s below their threshold). Then `context_subst_app`
splits the substitution at the parameters and
`context_subst_subst_to_extended_list_k` reads
`map (subst0 (skipn #|Δa| s)) (to_extended_list_k Δp 0) = firstn (ind_npars mdecl) args`,
which is the identification wanted: the constructor's own conclusion parameters
ARE the first `ind_npars` entries of its argument spine.

Step 4 is then the substantive use of the congruence and is unchanged.

---

## 148. Step 3 closed: the constructor's conclusion parameters ARE its first
## arguments

`PCUICConstructSpine.type_of_constructor_shape` now carries a fourth
component:

    forall args s, context_subst Δ args s ->
      firstn (ind_npars mdecl) (map (subst0 s) l) = firstn (ind_npars mdecl) args

that is, once the spine's substitution is applied to the declared conclusion,
its parameter segment is exactly the first `ind_npars` entries of the
constructor's argument spine. That is the identification upstream's
`Construct_Ind_ind_eq` performs and the last piece of step 3.

**The computation, in four moves.** The conclusion's parameter spine is
`to_extended_list_k (ind_params mdecl) #|cstr_args cdecl|`, and the two
substitutions sitting on it are the identity: the universe instance because its
entries are `tRel`s (`map_subst_instance_to_extended_list_k`, proved beside it
by the same `to_extended_list_k_spec` trick as
`map_subst_to_extended_list_k_lt`), and the `inds` substitution because those
`tRel`s are all below its threshold (`map_subst_to_extended_list_k_lt`). Then
`context_subst_app` splits the spine's substitution at the parameters,
`context_subst_subst_to_extended_list_k` reads the parameter half back as
`firstn (ind_npars mdecl) args`, and `subst_lift0_skipn` (also new: substituting
past a lift drops the part of the substitution the lift jumped over) bridges the
`#|cstr_args cdecl|` that the conclusion sits under. `to_extended_list_k` itself
survives both the instance and the `inds` substitution, by
`to_extended_list_k_subst` upstream and `to_extended_list_k_subst_instance`
proved here.

`construct_ind_spine_conv` exposes the identification, so its conclusion now
carries, besides the two spines related as substitution lists, the equation
above.

**What is left for `branch_spine_subst_stmt`** is step 4 alone: transporting the
branch context's subslet and the branch type from the constructor's parameters
and instance to the case's, which is `typing_subst_congr_list` and
`conv_subslet_conv_ctx` applied to the parameter relation this theorem hands
back. The constructor side is finished.

---

## 149. Step 4: the branch context is identified, and the transport meets the
## let-in obstruction again

**Identified.** `PCUICConstructSpine.cstr_args_branch_context`:

    declared_constructor Σ (ind, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ (ind_universes mdecl) u ->
    assumption_context (ind_params mdecl) ->
    subst_context (List.rev pars) 0
      (subst_context (inds (inductive_mind ind) u (ind_bodies mdecl))
         #|ind_params mdecl| (cstr_args cdecl)@[u])
    = inst_case_context pars u (cstr_branch_context ind mdecl cdecl)

The constructor's ARGUMENT telescope, once its own parameters are substituted,
IS the context `case_branch_context` builds, at those parameters and that
instance. Both sides are `cstr_args cdecl` with the `inds` substitution and the
instance applied; what separates them is that `cstr_branch_context` expands the
parameters' lets first (`expand_lets_ctx_assumption_context` removes that under
the restriction already in force) and carries the declaration's ABSTRACT
instance, which `subst_instance_id_mdecl` turns back into `u`.

**The obstruction.** What remains of step 4 is to move that subslet, and the
branch's type, from the constructor's parameters and instance to the CASE's.
`conv_subslet_conv_ctx` (section 142) is the tool, and it is restricted to
assumption contexts. That restriction bites here in a new place: the two branch
contexts are `inst_case_context pars u Ξ` and
`inst_case_context p.(pparams) p.(puinst) Ξ` for the same declared `Ξ`, and at a
LET of `cstr_args cdecl` their bodies are the same `b` at different parameters
and instances, hence merely CONVERTIBLE. A single substitution then cannot
serve both contexts, and it is not a matter of the proof: `usubst`'s
let-preservation clause (Syntax/PCUICInstDef.v) demands an EQUALITY, either
`σ x` is a `tRel` pointing at a let with the same body, or `σ x` is that body
expanded. Two convertible-but-unequal bodies satisfy neither.

**So step 4 has two shapes, and the choice is a specification question.**

  1. Restrict to `assumption_context (cstr_args cdecl)`, constructors without
     let-bound arguments. Everything above then applies unchanged, and the
     restriction sits beside the one section 141 records for
     `ind_params ,,, ind_indices`, which is forced by `conv_spine` having no
     let step. Both are restrictions of the SPECIFICATION rather than of these
     proofs.
  2. Generalise `conv_subst` to two SOURCE contexts, `conv_subst2 Γ Γ' σ σ' Δ Δ'`
     with `Γ` and `Γ'` related by `conv_ctx_rel`, and redo
     `typing_subst_congr_all` with it. The fourteen cases look mechanical: a
     binder adds the SAME declaration to both source contexts, since the term
     is the same on both sides, so the only real changes are `type_Rel`, which
     reads the new pointwise field, and the primed typings, which move across
     by `context_cumulativity_typing`. It is a refactor of
     Typing/PCUICSubstCongr.v, not a new idea.

Option 2 removes the restriction from step 4 but not the one on
`ind_params ,,, ind_indices`, which lives in `conv_spine` and would want the
repair section 141 proposes. Option 1 costs nothing that is not already lost.

---

## 150. Option 2 taken: the congruence at two SOURCE contexts

`conv_subst` now carries two source contexts as well as two targets:

    Record conv_subst (Γ Γ' : context) (σ σ' : nat -> term) (Δ Δ' : context) := {
      cs_wf : wf_local Σ Δ ; cs_wf' : wf_local Σ Δ' ; cs_srcwf : wf_local Σ Γ' ;
      cs_left : Σ ;;; Δ ⊢ σ : Γ ; cs_right : Σ ;;; Δ' ⊢ σ' : Γ' ;
      cs_cc : cumul_ctx Σ Δ Δ' ; cs_src : cumul_ctx Σ Γ' Γ ;
      cs_conv : forall x decl, nth_error Γ x = Some decl ->
                  Σ ;;; Δ ⊢ σ x ≤s[Conv] σ' x : ((lift0 (S x)) (decl_type decl)).[σ] }

and `typing_subst_congr_all` is reproved with it. `Print Assumptions` still
reports the guard condition and nothing else.

**The symmetry is exact.** Two TARGETS were needed because under a binder the
two sides want different extensions and `usubst` cannot be asked of one
substitution in the other's extension (the design note at the head of the file,
sections 125 and 126). Two SOURCES are needed for the same reason read the
other way: a consumer that substitutes into one declared context at two
different parameter lists or universe instances, which is what the BRANCH
context of a case is, has two contexts whose let-bound bodies merely CONVERT,
and `usubst`'s let-preservation clause demands an EQUALITY. So each
substitution keeps its own source, `cs_src` relates the two exactly as `cs_cc`
relates the targets, and every premise stated at the unprimed source moves to
the primed one by `context_cumulativity_typing`.

**What the redo cost.** Almost nothing conceptual. A binder adds the SAME
declaration to both sources, since the term is the same on both sides, so
`conv_subst_Up`, `conv_subst_Up'` and `conv_subst_app` just build the extra
`cs_src` field by one `all_decls_alpha_*` at reflexivity. Of the fourteen
typing cases only three needed anything: `type_Case`, whose two side-condition
records and return-type judgement move to the primed source by
`csc_cumul_ctx`, `cbt_cumul_ctx` and `context_cumulativity_wf_local` before
being instantiated (which needed `csc_of_plain` and `cbt_of_plain`, the
transports from a PLAIN record, since a record that has crossed a context
conversion is plain), and `type_Fix` and `type_CoFix`, whose guard conditions
move by `guard_context_cumulativity` and whose bodies move by the same context
cumulativity. Everything else only had to thread the extra index.

**The payoff.** `conv_subslet2`, the list form at two contexts, and

    typing_subst_congr_list2 :
      wf_local Σ Γ -> wf_local Σ (Γ ,,, Δ') -> cumul_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ) ->
      conv_subslet2 Γ s s' Δ Δ' -> Σ ;;; Γ ,,, Δ |- u : A ->
      Σ ;;; Γ ⊢ subst0 s u ≤s[Conv] subst0 s' u : subst0 s A

which is what step 4 of section 145 needs and what the `assumption_context`
restriction of `conv_subslet_conv_ctx` was standing in for. That restriction
stays on the single-context transport, where it is correct; step 4 no longer has
to obey it.

The restriction section 141 records, on `ind_params ,,, ind_indices`, is
untouched: it lives in `conv_spine` having no let step, not here.

---

## 151. The transport at two contexts, and the one step left in it

With the two-source congruence of section 150 in hand,
`Typing/PCUICSubstCongr.conv_subslet2_of_ctx_rel` is the transport the branch
context needs, without the `assumption_context` restriction:

    wf_local Σ Γ -> conv_ctx_rel Γ Ξ0 Ξ1 ->
    wf_local Σ (Γ ,,, Ξ0) -> wf_local Σ (Γ ,,, Ξ1) ->
    cumul_ctx Σ (Γ ,,, Ξ1) (Γ ,,, Ξ0) ->
    context_subst Ξ0 args s0 -> context_subst Ξ1 args s1 ->
    subslet Σ Γ s0 Ξ0 ->
    conv_subslet2 Γ s0 s1 Ξ0 Ξ1

Two convertible contexts instantiated by the SAME arguments give two related
substitution lists. At an assumption the two entries are the same argument,
retyped at the primed declaration's type by `type_Cumul` along the
declaration's own conversion substituted (`conv_subslet_subst_conv`) composed
with the congruence on that type (`typing_subst_congr_list2`). At a LET the two
entries are the two BODIES substituted, which differ, and that is exactly what
`conv_subslet2` allows and `conv_subslet` does not: this is where the
restriction went. Four small inversion lemmas for `context_subst` and `subslet`
sit beside it, for the same reason `conv_subslet_ass_inv` does, so the proof can
name what `depelim` would rename.

**What is left for step 4.** The transport takes `conv_ctx_rel Γ Ξ0 Ξ1`, and for
the branch contexts the two sides are one declared context at two parameter
lists and two instances: `subst_context (List.rev pars) 0 Ξ@[u]` against
`subst_context (List.rev pars') 0 Ξ@[u']`. Building the relation between them is

  * `conv_ctx_rel_subst_instance` (section 143) for the instance half, already
    proved; and
  * substituting two RELATED substitutions into two RELATED contexts, which
    wants `conv_subst` extended by two DIFFERENT contexts rather than by one
    shared one. Concretely `conv_subst_Up`, `conv_subst_Up'`,
    `conv_subst_Up_gen` and `conv_subst_app` all currently add the SAME
    declaration to both sources, which is all the induction over a term needs;
    the two-declaration versions want, at an assumption, the two domains
    related by a conversion and both typed, and give the same records. At index
    zero nothing changes: both substitutions send the variable to `tRel 0` and
    the type is read off the unprimed declaration, so `cumul_Refl` still
    closes it. It is the last piece of machinery, and after it step 4 is
    assembly.

## 152. The record under two related context extensions

The machinery section 151 named is in place. `Typing/PCUICSubstCongr.v` now has

  * `conv_subst_Up2` and `conv_subst_Up2'`, the binder lemmas at TWO
    declarations: the two domains related by a conversion at the unprimed
    source AND at the unprimed target, the two judgements, and the sorts.
    Nothing changes at index zero, exactly as predicted: both substitutions
    send the variable to `tRel 0` and the type is read off the unprimed
    declaration, so `conv_subst_Up_gen` applies verbatim. What the two-decl
    versions have to build that the one-decl ones did not is the `cs_src`
    field, and that is where `context_cumulativity_cumulSpec0` earns its keep:
    the source conversion is given at the unprimed source and has to be moved
    to the primed one.
  * `conv_subst_app2`, the record under two related context extensions, by the
    induction of `conv_subst_app` over a `conv_ctx_rel` instead of over a
    `wf_local`. At each step the TARGET-level conversion the binder lemma wants
    is built on the spot, as `cumulSpec0_inst` of the declaration's own
    conversion composed with `typing_subst_congr` on the primed type: the
    congruence is spent inside the lemma that extends the record, which is why
    this one has to sit after the induction and the one-declaration versions
    do not.
  * `conv_ctx_rel_to_cumul_ctx` and `lt_cumul_ctx`, the two small readings the
    above needs: a `conv_ctx_rel` is a `cumul_ctx` in the direction its
    conversions are stated (the unprimed context on the left), and a judgement
    moves along one.

`Print Assumptions` on all of them reports the guard condition and nothing else.

**What is left of step 4, exactly two things.**

  1. `conv_ctx_rel_subst`: substituting two related substitutions into two
     related contexts. The induction is over the `conv_ctx_rel`, and at each
     declaration the conversion is `cumulSpec0_inst` of the declaration's own
     conversion composed with `typing_subst_congr` through `conv_subst_app2` of
     the base record. The only friction is notational: `conv_subst_app2` speaks
     of `inst_context (s ⋅n ids)` where the branch contexts speak of
     `subst_context s 0`, so the two have to be identified, which is
     `subst_inst` at the level of contexts.
  2. The assembly of `branch_spine_subst_stmt` itself, which beyond the
     transport wants three bookkeeping facts: that the substitution
     `conv_subslet2_of_ctx_rel` produces is `mk_ctx_subst` of the branch
     context (`context_subst_fun`, uniqueness), that `map2 set_binder_name`
     changes only names (`PCUICSubslet.subslet_eq_context_alpha`), and the
     second component, the conversion of `case_branch_type`'s second
     projection to the case's own type, which is `typing_subst_congr_list2` on
     that projection followed by the `ptm` and indices computation.

Nothing in either is blocked on anything open.

---

## 153. The context relation instantiates, and the last brick before assembly

Item 1 of section 152 is done, and one more brick with it.

  * `inst_context_subst_context`: `inst_context (ss ⋅n ids) Ξ = subst_context ss 0 Ξ`.
    Both are the same `fold_context_k` and `subst_inst` identifies the bodies;
    this is the notational friction section 152 predicted, and it is one line.
  * `conv_ctx_rel_inst`: a context relation INSTANTIATES.  Given
    `conv_ctx_rel Γ Θ0 Θ1` and a `conv_subst` out of `Γ`, the two instantiated
    contexts are related at the target.  The induction is `conv_subst_app2`
    read as a statement about the extensions rather than about the record: at
    each declaration the conversion is `cumulSpec0_inst` of the declaration's
    own composed with `typing_subst_congr` on the primed side, and the two
    typings are `type_inst` and `cs_prime`.  The one place it is not symmetric
    is the let's BODY on the primed side, which has to be retyped at the
    UNPRIMED type by `type_Cumul`, since that is the index
    `All_decls_alpha_pb` prescribes.
  * `conv_ctx_rel_subst`, the same with substitution LISTS, which is how the
    branch contexts are written.
  * `conv_subslet2_of_conv_subslet`: widening a `conv_subslet` to the
    two-context form along a context relation.  This is NOT
    `conv_subslet2_of_ctx_rel`: there the two lists are equal at the
    assumptions and this one has two genuinely different lists, so what moves
    is the primed entries' TYPE, from the unprimed declaration's to the primed
    one's.  At a let the primed entry would have to be the primed BODY
    substituted while a `conv_subslet` carries the unprimed one, so the
    assumption context is needed, and it is available where this is used: the
    PARAMETERS of an inductive, which the standing restriction already assumes
    let-free.

**With those, the chain to the branch contexts closes.**
`conv_ctx_rel_subst_instance` (section 143) gives
`conv_ctx_rel Γ ((Δp ,,, Ξbr)@[u]) ((Δp ,,, Ξbr)@[u'])` for the declared
parameters and branch context; `All2_fold`'s append inversion cuts it at the
parameters, leaving `conv_ctx_rel (Γ ,,, Δp@[u]) (Ξbr@[u]) (Ξbr@[u'])`;
`conv_subslet2_of_conv_subslet` turns the parameter relation
`construct_ind_spine_conv` returns into the two-context form; and
`conv_ctx_rel_subst` substitutes it, giving exactly

    conv_ctx_rel Γ (inst_case_context pars u Ξbr) (inst_case_context pars' u' Ξbr)

which is `conv_subslet2_of_ctx_rel`'s hypothesis and hence the branch context's
subslet.

**What is left is item 2 of section 152 alone**, the assembly: `context_subst_fun`
for the `mk_ctx_subst` identification, `subslet_eq_context_alpha` for the binder
names `map2 set_binder_name` puts on, and the second component, the conversion
of `case_branch_type`'s second projection to the case's own type.

---

## 154. The branch context's substitution, proved

Item 2 of section 152, the assembly, is half done: the FIRST component of
`branch_spine_subst_stmt`, the `subslet` for the branch context, is proved, at
no open assumption beyond the standing let-free restriction on the declared
telescope (section 141) and the two injectivity hypotheses
`Conversion/PCUICChainProdInj.v` already carries. The theorem is
`branch_ctx_conv_subslet2` of that file, and `branch_ctx_subslet` reads the
plain `subslet` off it.

**What had to be built to get there.**

  * `it_mkProd_or_LetIn_wf_local`: a telescope over a well typed body is a well
    formed context. Upstream this is
    `PCUICArities.isType_it_mkProd_or_LetIn_wf_local`, and neither
    PCUICArities.v nor PCUICSpine.v is built on this branch. The induction is
    from the OUTERMOST binder in, and the inversions of `tProd` and `tLetIn`
    carry exactly the declaration `wf_local` wants. The codomain's TYPE is left
    open, which is what lets the `tLetIn` case go through: `type_LetIn`
    concludes at a `tLetIn`, so the body's type is not a sort and a statement
    demanding one would not recurse. It and `ctor_telescope_wf_local` sit
    OUTSIDE the file's section and at an arbitrary environment, because the
    constructor's telescope has to be reached at the declaration's own
    environment `(Σ.1, ind_universes mdecl)` as well as at `Σ`.
  * `construct_ind_spine_conv` now also returns the constructor's instance
    (consistent), the spine's `subslet` for the telescope, and the telescope
    SPELLED OUT rather than existential. Without the last one the branch
    context cannot be recognised in it.
  * `cstr_args_subst_instance`: the constructor's argument telescope at `u`,
    once the `inds` substitution is performed, IS the declared branch context
    at `u`. This is the inner half of `cstr_args_branch_context`, before the
    parameters are substituted. `ctor_telescope_split` then splits the whole
    telescope at the parameters, the parameters being CLOSED so that the `inds`
    substitution is the identity on them.
  * `ctor_telescope_subst_instance`: the telescope at `u` is the telescope at
    the declaration's own instance, instantiated. Both the `inds` substitution
    and the context carry the instance and `subst_instance_id_mdecl` composes
    the two, so `conv_ctx_rel_subst_instance` (section 143) applies to the whole
    telescope. `branch_ctx_rel_halves` cuts the resulting relation at the
    parameters.
  * `conv_ctx_rel_sym` in `Typing/PCUICSubstCongr.v`: the context relation is
    SYMMETRIC. This was the one genuine gap. `conv_subslet2_of_ctx_rel` wants
    the `cumul_ctx` with the PRIMED context on the left, and
    `conv_ctx_rel_to_cumul_ctx` gives only the other direction, the relation's
    conversions being stated at the unprimed context and, at a let, at the
    unprimed declaration's TYPE. Reversing moves both: the conversion travels
    along the relation the induction hypothesis has already built, and the
    body's conversion changes its type index by `cumul_Cumul`. The induction is
    not circular, because at each step the context conversion it needs is the
    one the induction hypothesis produces.

**The assembly itself.** The spine splits at the parameters
(`context_subst_app`, `subslet_app_inv`); the parameter half of the
substitution is the reversed parameter spine, the parameters being an
assumption context; what is left is a `subslet` for the branch context at the
CONSTRUCTOR's parameters and instance. `conv_subslet2_of_conv_subslet` widens
the parameter relation to the two-context form, `conv_ctx_rel_subst` (section
153) substitutes it into the branch-context relation, and
`conv_subslet2_of_ctx_rel` produces the two substitutions, the second of which
is `mk_ctx_subst` of the case's branch context by uniqueness
(`context_subst_fun`, through `mk_ctx_subst_spec`). The degenerate branch of
`construct_ind_spine_conv`, where the two spines are equal, is closed by
`conv_subslet_refl` after identifying the case's parameters with the first
`ind_npars` arguments.

**What is left, and it is now precisely two things.**

  1. The binder NAMES. `case_branch_type ... .1` is
     `map2 set_binder_name (forget_types br.(bcontext))` of the context proved
     about here. `context_subst` and `make_context_subst` look only at the
     bodies, so the substitution is the same one; what is needed is that
     `context_subst` transports along `eq_context_upto_names`, and then
     `PCUICSubslet.subslet_eq_context_alpha` moves the `subslet`.
  2. The SECOND component, the conversion of `case_branch_type`'s second
     projection to the case's own type. This is `typing_subst_congr_list2` on
     that projection, plus the computation of `lift0 #|cstr_args| ptm`, of the
     constructor application `case_branch_type` writes at the CASE's instance
     against the one the goal writes at the CONSTRUCTOR's, and of the indices.
     The instance mismatch is the reason the statement is a conversion and not
     an equation, and it is the part that still has no proof.

---

## 155. The binder names, and the first component verbatim

Item 1 of section 154 is done. `branch_spine_subst_stmt` names the branch
context as `(case_branch_type ...).1`, which is `case_branch_context`, which is
the context section 154 proves about with the BRANCH's own binder names put on
by `map2 set_binder_name`. Names are all that separates the two, and nothing in
the substitution looks at them.

  * `eq_context_upto_names_sym`, since `eq_decl_upto_names` only carries
    `eq_binder_annot` and an equality on the types and bodies, both symmetric.
  * `context_subst_eq_context_alpha`: `context_subst` transports along alpha.
    The induction is over the `context_subst` and inverts the `All2` at each
    step: at an assumption nothing but the name differs, and at a definition
    the BODY is equal, which is the only thing `context_subst_def` reads.
  * `branch_ctx_subslet_alpha`, which has the type of
    `branch_spine_subst_stmt`'s first component verbatim, modulo writing
    `ind_npars mdecl` where the statement writes `ci.(ci_npar)`. The proof is
    `case_branch_context_eq` (of `Typing/PCUICRenameTyp.v`, which already
    identifies the two contexts up to alpha), then
    `PCUICSubslet.subslet_eq_context_alpha` to move the `subslet` and
    `context_subst_fun` to identify the two `mk_ctx_subst`s, the second
    identification being why `branch_ctx_conv_subslet2` now also returns the
    arity equation rather than leaving it inside its own proof.

**What the caller still has to supply**, none of it new: `ci.(ci_npar) =
ind_npars mdecl` and `#|p.(pparams)| = ind_npars mdecl`, both of which are
`wf_predicate`, which `type_Case` carries and which `iota_rhs_typing` of
PCUICIotaTyping.v already has in hand; `#|indices| = #|ind_indices idecl|`,
which is the same premise read off the predicate's context; and the standing
let-free restriction on the declared telescope (section 141).

**So the only thing left in `branch_spine_subst_stmt` is its SECOND
component**, the conversion of `case_branch_type`'s second projection to the
case's own type, item 2 of section 154.

---

## 156. The branch type: the shape, and the two congruences

Work on the second component of `branch_spine_subst_stmt`, item 2 of section
154. It is not closed; what is proved is the SHAPE of the goal and the two
congruences that will discharge it, so that what remains is three named facts
rather than an open-ended computation.

**The shape.** `case_branch_type_snd_subst` computes the branch type's second
projection under the branch's own substitution, outright and with no typing
hypothesis:

    subst0 ss (case_branch_type ind mdecl idecl p br ptm c cdecl).2
    = mkApps ptm (IDX ++ [mkApps (tConstruct ind c p.(puinst)) (p.(pparams) ++ aa)])

where `aa` is the spine the branch context was instantiated by and `IDX` is the
declared indices under three substitutions. `ptm` loses its lift and the
parameters lose theirs by `simpl_subst_k`; the constructor's argument variables
become `aa` because `to_extended_list` of the branch context is that of
`cstr_args` (`eq_context_upto_names_to_extended_list_k` for the branch's own
names, `to_extended_list_k_subst` and `to_extended_list_k_subst_instance` for
the rest) and `context_subst_subst_to_extended_list_k` reads them off the
`context_subst`. The `expand_lets_k` over the parameters disappears by the
standing let-free restriction. `subst_flatten3` then collapses the three
substitutions into one, exhibiting each entry of `IDX` as the DECLARED index,
at the case's instance, under a single substitution for the declaration's own
context `arities_context ,,, ind_params ,,, cstr_args`.

**The two congruences.**

  * `cumul_mkApps_conv_spine`: a `conv_spine` IS an application conversion. The
    exact inverse of `conv_spine_conv_subslet`, one `cumul_App` per entry, that
    rule's premises being the inductive's constructor verbatim.
  * `conv_arity_spine` and `cumul_mkApps_conv_arity_spine`: the same with the
    LET-INS kept. `conv_spine` has no let step (section 141) and the
    constructor's ARGUMENTS may have them, the standing restriction being on
    `ind_params ,,, ind_indices` and not on `cstr_args`. So the walk down a
    constructor's own telescope needs the conversion analogue of
    `PCUICValidityCase.arity_spine`, in which a let consumes no argument and
    only moves the type index. That move is `cumul_zeta` read at the TYPE
    rather than at the subject: with the body instantiated at a sort it says
    `tLetIn na a A B` converts to `B{0 := a}` at `tSort s`, and `cumul_Cumul`
    carries the judgement across.

**What the goal has become.** After the shape lemma, and with `f := ptm` on
both sides and `cumul_Refl` as the head conversion, the second component is
`cumul_mkApps_conv_spine` applied to a `conv_spine` over `ptm`'s own type,
which the standing restriction makes let-free, with two kinds of entry:

  1. each declared index at the CASE's parameters and instance against the
     corresponding entry of `indices`;
  2. the constructor application at the case's parameters and instance against
     the scrutinee.

**The three facts still missing.**

  * For 2: the inverse of `conv_spine_conv_subslet_gen` at the arity-spine
    level, turning the parameter `conv_subslet` that `construct_ind_spine_conv`
    returns back into a `conv_arity_spine`, with reflexivity on the argument
    block. Its sort premises are not new: they are the ones the LEFT
    application's own `arity_spine` already carries
    (`construct_app_arity_spine`). The head conversion is `cumul_Construct`,
    which exists and compares the two instances directly.
  * For 1, `conv_subslet2_app`: appending two-context substitution relations,
    the analogue of `PCUICSubslet.subslet_app`. The index needs one relation
    over the whole of `arities_context ,,, ind_params ,,, cstr_args` at the two
    instances, and what is in hand is the three blocks separately.
  * For 1 again: that the `inds` substitution at two RELATED instances is such
    a relation over `arities_context`. (CORRECTED in section 159: the plain
    `subslet` for `inds` IS in this branch, `PCUICValidityCtor.subslet_inds`.
    The claim here that it is absent was a bad grep.)

With those three, item 1 is `typing_univ_instance_congr_decl` (moving the
declared index from the constructor's instance to the case's) composed with
`typing_subst_congr_list2` (moving the substitution), and the remaining half of
item 1, that `indices` is convertible to the constructor's OWN indices, is
already available: it is the index block of the `conv_subslet` that
`construct_ind_spine_conv` returns, the block `conv_subslet_skipn` discards when
it keeps the parameters.

---

## 157. Appending two-context substitution relations

The second of the three facts section 156 named is proved:
`conv_subslet2_app` of `Typing/PCUICSubstCongr.v`, the analogue of
`PCUICSubslet.subslet_app`.

    conv_subslet2 Γ s s' (subst_context t 0 Δ0) (subst_context t' 0 Δ1) ->
    conv_subslet2 Γ t t' Ξ0 Ξ1 ->
    conv_subslet2 Γ (s ++ t) (s' ++ t') (Ξ0 ,,, Δ0) (Ξ1 ,,, Δ1)

The rewriting is `subslet_app`'s verbatim, `subst_app_simpl'` splitting the
composed substitution at the inner block's length. What is added is that the
same split moves the TYPE INDEX of each conversion, and that is why the two
blocks cannot be glued by a lemma about `subslet` alone. The two contexts do not
have to be given the same shape by hand: the relation forces it, and the four
declaration pairings reduce to two because `depelim` closes the mismatched ones.

**Used immediately.** The hypothesis' shape, a relation between two SUBSTITUTED
contexts, is exactly the shape the branch context has, so
`branch_ctx_conv_subslet2` now also returns

    conv_subslet2 Γ (ss0 ++ List.rev (firstn (ind_npars mdecl) args))
                    (mk_ctx_subst Ξ1 (skipn (ind_npars mdecl) args)
                     ++ List.rev p.(pparams))
                    (ctor_telescope ind mdecl cdecl u)
                    (ctor_telescope ind mdecl cdecl u')

one relation over the WHOLE constructor telescope, parameters and arguments
together, at the constructor's instance against the case's.
`ctor_telescope_split` is what turns the appended blocks back into the
telescope. That is what `typing_subst_congr_list2` needs to move a term over the
constructor's telescope from the constructor's parameters and instance to the
case's, which is how both entries of section 156's `conv_spine` will be built.

**What is left of the second component** is therefore section 156's first and
third facts alone: the inverse of `conv_spine_conv_subslet_gen` at the
arity-spine level, and the `inds` substitution at two related instances as a
relation over `arities_context`. The second of those is still the piece with
nothing to build on, the plain `subslet` for `inds` being absent from this
branch; note though that it is needed only for the INDICES, since the
constructor application mentions no inductive body and so lives over the
telescope this section now covers.

---

## 158. The arity-spine inverse

The first of the three facts section 156 named is proved:
`conv_arity_spine_of_conv_subslet_gen` and its corollary
`conv_arity_spine_of_conv_subslet` in `Conversion/PCUICChainProdInj.v`, the
inverse of `conv_spine_conv_subslet_gen` at the arity-spine level.

    assumption_context Ξ ->
    #|args| = context_assumptions Ξ -> #|args| = #|args'| ->
    conv_subslet Γ (List.rev args) (List.rev args') Ξ ->
    arity_spine Γ (it_mkProd_or_LetIn Ξ C) (args ++ aa) T ->
    conv_arity_spine Γ (it_mkProd_or_LetIn Ξ C) (args ++ aa) (args' ++ aa) T

**The two hypotheses divide the work exactly, and that is the point.** The
`arity_spine` supplies every sort premise, so nothing about validity or about
the telescope's well-formedness is assumed here; the `conv_subslet` supplies
every argument conversion, at the type the telescope prescribes. The
accumulator is the one `conv_spine_conv_subslet_gen` uses, the already-consumed
OUTER part of the telescope, and the two lemmas are mirror images: that one
walks the spine and builds the relation, this one walks the relation and builds
the spine. At each step the conversion is read off the accumulator by
`conv_subslet_skipn`, whose cut lands exactly at the outermost binder because
the telescope is let-free.

**The trailing block `aa` matters.** The consumer is a constructor application
whose PARAMETERS move and whose ARGUMENTS do not, and there is no lemma in this
branch that splits an `arity_spine` at a concatenation. Carrying the untouched
suffix through the induction costs nothing: the base case is
`conv_arity_spine_refl`, which maps an `arity_spine` to the congruence with both
argument lists equal, every conversion being `cumul_Refl` of a typing the spine
already carries. `conv_arity_spine_app` composes two blocks when a consumer does
have both.

`construct_ind_spine_conv` now also returns the constructor application's own
`arity_spine`, which is what this lemma's second hypothesis wants and which its
proof had until now discarded.

**What is left of the second component.** One fact: that the `inds`
substitution at two RELATED instances is a `conv_subslet2` over
`arities_context`. It is needed only for the INDICES; the constructor
application mentions no inductive body, so with this section and section 157 its
own entry is assemblable from `cumul_Construct` at the head and
`cumul_mkApps_conv_arity_spine` down the telescope. (The remark here that the
plain `subslet` for `inds` is absent from this branch is WRONG, and corrected in
section 159: it is `PCUICValidityCtor.subslet_inds`.)

---

## 159. The [inds] substitution at two instances, and the declaration-level relation

**First, a correction.** Sections 156 and 158 say that the plain `subslet` for
`inds` is absent from this branch. That is wrong: it is
`PCUICValidityCtor.subslet_inds`, proved there from `subslet_inds_gen`, and
`validity_Construct` in the same file already uses it. The claim came from a
mistaken search, and the two sections are annotated in place.

**What is added.** `conv_subslet2_inds_gen` and `conv_subslet2_inds`: the same
substitution at two RELATED instances, as a two-context relation over
`arities_context`. It is the cheapest of the three facts section 156 named,
because nothing has to be retyped across the two sides: every entry is a `tInd`,
so the conversion is `cumul_Ind`, which compares the instances positionwise at
`Conv` and needs nothing but the two consistencies; and every type is a closed
ARITY, so the accumulated substitution does nothing to it and the left and right
types stay `(ind_type x)@[u]` and `(ind_type x)@[u']` with no `type_Cumul`
anywhere. The closedness is read off the arity's typing in the EMPTY context,
which is where `type_closed` gives `closedn 0`; the judgements themselves are
taken at `Γ`, straight from `type_Ind`.

**The three facts of section 156 are now all proved**, and the declaration-level
relation follows: `branch_decl_conv_subslet2` returns

    conv_subslet2 Γ ((ss0 ++ List.rev pars0) ++ inds ... u ...)
                    ((ss1 ++ List.rev p.(pparams)) ++ inds ... u' ...)
                    ((arities_context ,,, ind_params ,,, cstr_args)@[u])
                    ((arities_context ,,, ind_params ,,, cstr_args)@[u'])

one relation over the context the declaration types `cstr_indices` in, at the
constructor's parameters and instance against the case's.
`conv_subslet2_app` glues the `inds` block under the telescope relation of
section 157 and `subst_instance_app_ctx` puts the instance back outside; the
telescope block is `subst_context (inds ...) 0` of the parameters and arguments
BY DEFINITION of `ctor_telescope`, which is why the gluing lemma's hypothesis
shape fits without any massaging. `branch_ctx_conv_subslet2` also returns the
three universe facts now, since the gluing needs them.

**What is left of the second component.** Only the composition, no new
infrastructure. For each declared index: `typing_univ_instance_congr_decl` moves
it from the constructor's instance to the case's, `typing_subst_congr_list2`
moves the substitution along the relation above, and the resulting entry is
compared with the case's own `indices` through the index block of the
`conv_subslet` that `construct_ind_spine_conv` returns. The one piece of
bookkeeping still to do is reading the individual typings of `cstr_indices` off
`on_cindices`, which is a `ctx_inst` and so has to be walked. The constructor
application's entry needs nothing further: `cumul_Construct` at the head and
`conv_arity_spine_of_conv_subslet` down the telescope, both in place since
section 158.

---

## 160. The composition, and both entries of the branch type's spine

The composition section 159 left is done, and with it BOTH entries of section
156's `conv_spine`.

**The composition itself**, `decl_term_conv_subst`: a term the DECLARATION types
in a context of its own travels to `Γ` in two steps. The universe instance moves
first, at the declaration's context instantiated (`conv_typed2_ui`, section 143),
and the substitution moves second, along a relation between the two
instantiations (`typing_subst_congr_list2`). The first step is then pushed
through the substitution by `conv_subslet_subst_conv` and `cumul_Trans`
composes. Both steps keep the type the UNPRIMED side prescribes, which is
exactly what makes the composition legal at all: `cumul_Trans`'s index is fixed,
and this is the same obstruction that section 141 met at the chain and answered
the same way, by never leaving the unprimed type.

Two small facts feed it:

  * `ctor_decl_wf_local`: the context the declaration types `cstr_indices` in,
    `arities_context ,,, ind_params ,,, cstr_args`, is well formed. This is
    `it_mkProd_or_LetIn_wf_local` (section 154) at the DECLARATION's own
    environment, applied to `on_ctype`, which types the constructor's type in
    `arities_context` alone, and `cstr_eq` exhibits that type as a telescope over
    the parameters and the arguments. The lemma of section 154 was stated outside
    the file's section and at an arbitrary environment for precisely this reuse.
  * `ctx_inst_all_typed`: walking a `ctx_inst` for the typings of its
    instantiating spine. The telescope's shape is irrelevant, so it is three
    lines, and it is what turns `on_cindices` into a per-index judgement.

**The index entries**, `cstr_indices_conv`: one `All` over `cstr_indices cdecl`
saying each declared index, at the constructor's parameters and instance,
converts to itself at the case's. It is `decl_term_conv_subst` at the typing
`on_cindices` carries, with the relation of section 159.

**The constructor application's entry**, `construct_app_conv_pars`: the
scrutinee converts to the constructor application `case_branch_type` writes,
which is the same constructor at the case's parameters and instance.
`cumul_Construct` compares the two heads, and
`conv_arity_spine_of_conv_subslet` (section 158) walks the parameters down the
constructor's own telescope, the argument block being untouched and so carried by
that lemma's trailing block. `branch_ctx_conv_subslet2` now also returns the
parameter `conv_subslet`, which is what the walk consumes.

**What is left of `branch_spine_subst_stmt`.** One step, and it is the OUTER
one: assembling the two kinds of entry into the `conv_spine` over `ptm`'s own
type and applying `cumul_mkApps_conv_spine`. That needs `ptm`'s type as a
telescope, which is the predicate context, let-free by the standing restriction,
and it needs the case's own `indices` to be matched with the declared ones, which
is the index block of the `conv_subslet` that `construct_ind_spine_conv` returns
and which `conv_subslet_skipn` discards when it keeps the parameters. Nothing
there is a new kind of fact.

---

## 161. The outer assembly: the tool, and why the STATEMENT has to change

The outer assembly is NOT closed. What this section adds is the congruence it
will be applied through, and an analysis that locates the obstruction precisely
and turns it into a decision about `branch_spine_subst_stmt` itself.

**The tool.** `conv_typing_spine`, with `cumul_mkApps_conv_typing_spine`,
`conv_typing_spine_refl` and `conv_typing_spine_app`. `PCUICCongrRight`'s
`typing_spine` is what an application's TYPING inverts to, and unlike
`arity_spine` it may change the type by a `tsp_cumul` step; the conversion
analogue mirrors that step with `cumul_Cumul`, which is the rule `tsp_cumul` is
on the conversion side. So the congruence's final type is the one the typing ends
at rather than one recomputed from a telescope.

**The obstruction, stated exactly.** `cumul_App` compares two arguments AT THE
DOMAIN of the head's product. Only `cumul_Cumul` can move a `cumulSpec0`'s type
index, and it demands a `Cumul` conversion between the two indices. So every
argument conversion has to be produced at the type the head's own type
prescribes, and a conversion produced at any OTHER presentation of that type
cannot be moved to it: doing so would need the two presentations related, which
for two types of the same term is uniqueness of types, and this branch does not
have it and is not getting it.

Three presentations of the index types are in play, and sections 156 to 160
produce the conversions at the wrong two:

  * the DECLARATION's, `subst0 σ0 (A_j@[u])` with `A_j` from `on_cindices`,
    which is what `cstr_indices_conv` gives;
  * the INDUCTIVE's telescope at the CONSTRUCTOR's instance, which is what the
    index block of `construct_ind_spine_conv`'s `conv_subslet` gives;
  * the PREDICATE CONTEXT's, which is what `cumul_App` wants, `ptm` being
    `it_mkLambda_or_LetIn predctx (preturn p)`.

The same rigidity settles the SORT. A conversion proved at the predicate's own
`ps` cannot be moved to an arbitrary `ss`, since that would need `ps ≤ ss`; and
`branch_spine_subst_stmt` quantifies over every `ss` at which the case's type
happens to be typed. As stated it is therefore not provable, and that is not a
gap in the proof but a defect in the statement.

**The decision.** `branch_spine_subst_stmt` should be restated to receive the
PREDICATE's data instead of an opaque sorting of the case's type: the sort `ss`
should come with `Σ ;;; Γ ,,, predctx |- preturn p : tSort ss` and
`ptm = it_mkLambda_or_LetIn predctx (preturn p)`, or equivalently with the
`spine_subst Γ (indices ++ [scrutinee]) _ predctx` that
`PCUICValidityCase.validity_Case` already builds from the case's own premises.
Nothing is lost: `iota_rhs_typing` has those premises in hand, it reaches its
`hss` through generic validity only because the statement asks for a bare sort,
and `validity_Case` shows the sort it would then get is `ps`. Two things are
gained: the statement becomes provable, and its consumer stops appealing to
validity for something the case's premises already give.

**What then remains is one fact, in the shape of everything above.** With the
predicate context in hand as a telescope, the assembly is
`conv_arity_spine_of_conv_subslet` (section 158) plus
`arity_spine_it_mkProd_or_LetIn_sort`, and what it consumes is

    conv_subslet Γ (List.rev (indices ++ [scrutinee]))
                   (List.rev (IDX ++ [constructor application])) predctx

the index conversions AT THE PREDICATE CONTEXT's types. Building it is sections
152 to 159 replayed for the INDUCTIVE's telescope rather than the constructor's:
the predicate context is `ind_predicate_context` instantiated at the case's
parameters and instance, exactly as the branch context is `cstr_branch_context`
instantiated at them, and the machinery does not care which declared context it
is given. The scrutinee's entry is `construct_app_conv_pars` of section 160,
already at the right type once the telescope is the predicate's.

---

## 162. SPEC CHANGE: `branch_spine_subst_stmt` takes the predicate, not a sort

The decision of section 161 is carried out. `branch_spine_subst_stmt` of
PCUICIotaTyping.v changes as follows.

**Out.** The parameters `ptm` and `ss`, and the premise

    Σ ;;; Γ |- mkApps ptm (indices ++ [scrutinee]) : tSort ss

**In.** A sort `ps`, with `predctx` and `ptm` pinned to the case's own

    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in

and the two premises `type_Case` carries about the predicate,

    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps
    case_side_conditions ... Σ Γ ci p ps mdecl idecl indices predctx

**And the sorting becomes an OUTPUT**, alongside the two components the
statement already had:

    Σ ;;; Γ |- mkApps ptm (indices ++ [scrutinee]) : tSort ps

**Why.** Section 161: only `cumul_Cumul` moves a `cumulSpec0`'s type index, and
it demands a `Cumul` conversion between the two indices. A conversion built at
the predicate's own sort therefore cannot be moved to an arbitrary sort at which
the case's type happens to be typed, and the old statement quantified over every
such sort. It was not provable. With the predicate's premises in hand the
statement is about one sort, the predicate's, and a prover that has the predicate
context as a TELESCOPE, which is what the assembly needs anyway, produces the
sorting for free: `PCUICValidityCase.validity_Case` already builds exactly it,
from exactly these premises.

**What it costs the consumer: nothing, and it removes an appeal to validity.**
`iota_rhs_typing` proves (G2a) from the premises of `type_Case`, so it has `ps`,
the predicate's sorting and the side conditions in hand and passes them straight
through. It used to build the case expression's own typing and run validity on it
only to reach a sort; both are gone, and with them the file's use of
`validity_global_of`. The header's account of what (G2a) assumes is corrected in
place.

**Everything still builds**, `make pcuic` and `make safechecker`, and nothing
else moved: `IotaRhsStatement` is unchanged, so `cumul_typing_gaps`'s
`gaps_branch_spine` field and its two consumers, `PCUICCumulTyping` and
`Conversion/PCUICWhredSR`, are untouched.

**What is left.** Exactly what section 161 named, and now with nothing in the
statement's way: the index conversions at the predicate context's types,
`conv_subslet Γ (List.rev (indices ++ [scrutinee])) (List.rev (IDX ++ [C1]))
predctx`, which is sections 152 to 159 replayed for the inductive's telescope;
then `conv_arity_spine_of_conv_subslet` and
`PCUICValidityCase.arity_spine_it_mkProd_or_LetIn_sort` close the assembly at
`tSort ps`, which is now the sort the statement asks for.

---

## 163. The predicate context

Sections 152 to 159 replay for the predicate context, and more cheaply than for
the branch context. The predicate context is `ind_predicate_context`
instantiated at the case's parameters and instance, exactly as the branch context
is `cstr_branch_context` instantiated at them, and none of the machinery cares
which declared context it is handed. What makes it cheaper is that the
INDUCTIVE's telescope is typed in the declaration's environment with NO arities
context and no `inds` substitution, which is exactly what the hypothesis every
consumer already carries says. So there is no `ctor_telescope_split` and no
closedness of the parameters to establish: the split at the parameters is
`subst_instance_app_ctx`.

  * `pred_ctx_indices_rel`: the INDEX part of the predicate context, at the
    constructor's parameters and instance against the case's, is a
    `conv_ctx_rel`. `conv_ctx_rel_subst_instance` (section 143) gives the whole
    telescope at the two instances, `All2_fold_app_inv` cuts it at the
    parameters, `conv_subslet2_of_conv_subslet` widens the parameter relation
    that `branch_ctx_conv_subslet2` now returns, and `conv_ctx_rel_subst`
    (section 153) substitutes it.
  * `conv_subslet_app_inv` in `Typing/PCUICSubstCongr.v`: splitting a
    ONE-context relation at a block, the inverse of `conv_subslet2_app` and the
    analogue of `PCUICSubslet.subslet_app_inv`. The outer block CANNOT come back
    as a one-context relation, and that is the content of the lemma: the two
    sides' entries are typed at the same declaration, but once the inner block is
    substituted the left uses the left substitution and the right the right, so
    the two types part company and what is left is a `conv_subslet2`. The
    conversion stays at the LEFT type, which is the index that relation
    prescribes. This is what makes the INDEX block of the relation
    `construct_ind_spine_conv` returns reachable at all: `conv_subslet_skipn`
    keeps the parameters and throws that block away.

**The one fact still missing, stated exactly.** Write `I0` for the constructor's
own indices, `I1` for the branch type's (the same declared indices at the case's
parameters and instance) and `I2` for the case's `indices`. Section 160 relates
`I0` to `I1` at the DECLARATION's types, the ones `on_cindices` prescribes;
`construct_ind_spine_conv` relates `I0` to `I2` at the INDUCTIVE's telescope
types. Composing them needs the two presentations of the type of `I0` identified,
and `cumul_App` then needs the result at a THIRD, the predicate context's. All
three are the inductive's index telescope with the parameters and the preceding
indices substituted, reached by different routes, so what is needed is a
SYNTACTIC IDENTITY and not a conversion:

    the type at which [on_cindices] types the j-th declared index, instantiated
    and substituted, IS the type the inductive's index telescope prescribes for
    the j-th entry under the accumulated substitution.

It is the `ctx_inst`-versus-`context_subst` bridge, upstream's
`ctx_inst_spine_subst` and the `cstr_indices` half of `wf_case_branch_type`: one
side counts with `subst_telescope` and a `lift_context #|cstr_args|`, the other
with `subst_context` and the accumulated list, and the lift is exactly what the
argument block of the substitution jumps over. Nothing about conversion or about
the specification enters, and no new assumption is needed; it is bookkeeping, and
it is the whole of what is left.

---

## 164. The `ctx_inst` bridge

The bridge of section 163 is crossed.

  * `ind_indices_wf_local_lift`: the inductive's index telescope, LIFTED over the
    constructor's arguments, is well formed in the declaration's own environment.
    This is `weakening_wf_local` of the standing hypothesis past `cstr_args`,
    with `wf_arities_context` and `weaken_wf_local` putting the arities
    underneath and `ctor_decl_wf_local` (section 160) supplying the other half.
    It is the one thing the bridge needed and this branch did not have.
  * `cstr_indices_spine`: the declared indices ARE a substitution for that
    telescope, both as a `context_subst` and as a `subslet`.
    `PCUICCasePredicate.ctx_inst_context_subst` and `ctx_inst_subslet` do the
    work; `ctx_inst_impl` maps `on_cindices`'s bundled predicate to plain typing
    through `unlift_TermTyp`.

**Why this is the bridge.** `on_cindices` presents the indices as a `ctx_inst`
over the REVERSED telescope, and that walk substitutes the preceding entries one
at a time, by `subst_telescope`; so the type it gives the j-th index is a
`subst_telescope` iterate, which matches nothing else in the development. Read as
a `subslet`, the SAME data gives each index's type as the telescope's own
declaration under the whole accumulated substitution, by
`PCUICSubslet.subslet_nth_error`, as `subst0 (skipn (S n) σ) (decl_type decl)`,
which is the presentation `cumul_App` and every `conv_subslet` in sections 152 to
163 use. The two presentations are the same data read two ways, and that is all
the bridge is.

  * `context_subst_subst_image`: and the reading survives a substitution. This is
    the half of upstream's `PCUICSpine.spine_subst_subst` that needs no typing at
    all: `context_subst` reads only the DEFINITIONS, and at one of them the two
    sides agree by `distr_subst`, the accumulated list having the length of the
    context.

**What is left, and it is arithmetic.** To identify route A's index types (the
inductive's telescope at the constructor's instance, from
`construct_ind_spine_conv` split by `conv_subslet_app_inv`) with route B's (the
declaration's, now the telescope's own by `cstr_indices_spine`), the
substitution `(ss0 ++ List.rev pars0) ++ inds` has to be pushed through, and its
two outer blocks cancel for two different reasons:

  * the ARGUMENT block `ss0` cancels against the `lift_context #|cstr_args|`, by
    `simpl_subst_rec` at the telescope's own level: the lift is exactly what the
    argument block jumps over, which is why `on_cindices` lifts at all;
  * the `inds` block acts trivially because `ind_indices` mentions no inductive
    body, being typed under `ind_params` alone, which is what the standing
    hypothesis says; so it goes by closedness, as it did for the parameters in
    `ctor_telescope_split` (section 154).

What then remains of the parameters is `List.rev pars0`, which is route A's
substitution exactly. Nothing here touches conversion or the specification.

---

## 165. The arithmetic

Section 164's two cancellations are proved, and with them the identity that was
the whole of what the branch type's index entries were waiting on. Everything
here is pure syntax: `Print Assumptions` on the last of them reports NO axioms at
all, not even the guard condition.

  * `subst_app_lift_cancel`: `subst (ss ++ rest) k (lift #|ss| k t) = subst rest k t`.
    The lift moves every free variable past the first block, so that block is
    never reached. `subst_app_decomp` peels it off and `simpl_subst_rec` is
    exactly the statement that a lift of the substitution's own length is undone,
    leaving `lift 0`.
  * `subst_context_lift_cancel`: the same at a context, by
    `fold_context_k_compose` and `fold_context_k_ext`, the two folds being at the
    same index.
  * `subst_app_closed_cancel`: `closedn (k + #|l|) t -> subst (l ++ l') k t = subst l k t`.
    `subst_app_simpl` splits the list and `subst_closedn` kills the outer block.
  * `subst_context_app_closed`: the same at a context, by induction, the
    per-declaration closedness being what `closedn_ctx` states at exactly the
    level `subst_context` substitutes at.
  * `subst_instance_lift_context`, since the consumer meets the telescope with the
    lift INSIDE the instance: `cstr_indices_spine` lifts in the declaration's
    environment and the instance is applied afterwards.

**The identity.** `ind_indices_presentations`:

    closed_ctx (ind_params mdecl ,,, ind_indices idecl) ->
    #|pars| = #|ind_params mdecl| ->
    subst_context ((ss ++ pars) ++ inds0) 0
      (subst_instance u (lift_context #|ss| 0 (ind_indices idecl)))
    = subst_context pars 0 ((ind_indices idecl)@[u])

The left is the DECLARATION's presentation of the index telescope, the one
`on_cindices` lifts over the constructor's arguments, instantiated and
substituted by the whole of `(ss0 ++ List.rev pars0) ++ inds`. The right is the
INDUCTIVE's telescope at the case's parameters, which is what
`construct_ind_spine_conv` and the predicate context speak in. The argument block
goes by the lift, the `inds` block by closedness, and what is left of the
substitution is the parameters alone.

**What is left is gluing, and no new fact.** The conversions of section 160 have
to be restated with `cstr_indices_spine`'s typings, which give each index's type
as the telescope's own declaration rather than as a `subst_telescope` iterate;
then pushing the substitution through is `distr_subst`, and identifying the
accumulated prefix with the one `construct_ind_spine_conv` carries is uniqueness
of `context_subst` (`context_subst_fun`) applied to `context_subst_subst_image`.
Both sides are then literally the same `conv_subslet` over
`inst_case_context pars0 u (ind_indices idecl)`, `cumul_Trans` composes at that
index, and `pred_ctx_indices_rel` (section 163) carries the result to the
predicate context, where `conv_arity_spine_of_conv_subslet` and
`arity_spine_it_mkProd_or_LetIn_sort` close the assembly at `tSort ps`.

---

## 166. The gluing: the two-context relation is symmetric and transitive

The gluing of section 165 needs the three lists composed, and the two facts that
do it are now proved, in `Typing/PCUICSubstCongr.v`.

  * `conv_subslet2_sym`: the two-context relation is SYMMETRIC. As for
    `conv_ctx_rel_sym` (section 154) what has to move is the TYPE: the
    conversion is stated at the unprimed context's declaration substituted by the
    unprimed list, and the reverse relation wants it at the primed one's
    substituted by the primed list. The two are convertible in the same two
    steps `conv_subslet2_of_ctx_rel` takes, the declaration's own conversion
    substituted (`conv_subslet_subst_conv`) and then the substitution moved
    (`typing_subst_congr_list2`).
  * `conv_subslet2_trans`: and TRANSITIVE, at the middle context. The composition
    is legal only because the two conversions can be brought to one index: the
    second is stated at the MIDDLE context's declaration, and the conversion to
    the first's is the same pair of steps, taken at `Conv` so that `cumul_Sym`
    flips it.

Both take the context relation and its `cumul_ctx` as hypotheses, which is what
distinguishes them from `conv_subslet_trans`: there the two lists live over ONE
context, so the two indices differ only in the substitution and
`typing_subst_congr_list` suffices; here the declarations differ too.

**Why these are exactly what the gluing wanted.** Write `I0` for the
constructor's own indices, `I1` for the branch type's, `I2` for the case's, and
`Ξ_A`, `Ξ_A'`, `Ξ_P` for the inductive's index telescope at the constructor's
parameters and instance, at the case's parameters and the constructor's instance,
and at the case's parameters and instance. Then

  * `construct_ind_spine_conv`, split by `conv_subslet_app_inv` (section 163),
    gives `conv_subslet2 Γ (rev I0) (rev I2) Ξ_A Ξ_A'`;
  * section 160, restated through `cstr_indices_spine` and section 165's
    identity, gives `conv_subslet2 Γ (rev I0) (rev I1) Ξ_A Ξ_P`;
  * `conv_subslet2_sym` on the first and `conv_subslet2_trans` compose them into
    `conv_subslet2 Γ (rev I2) (rev I1) Ξ_A' Ξ_P`,

the case's spine on the LEFT, which is the side the predicate's own
`arity_spine` is for. `cumul_Sym` at the end puts the branch type back on the
left of the goal, which is where `branch_spine_subst_stmt` wants it.

**What is left.** Two narrowings, both along a context relation between
ASSUMPTION contexts, which the standing restriction gives for the indices:
`Ξ_A'` to `Ξ_P` is a pure instance change, and turning the resulting
`conv_subslet2` into the one-context `conv_subslet` over `Ξ_P` that
`conv_arity_spine_of_conv_subslet` consumes is `conv_subslet_conv_ctx` at the
two-context relation, which is the one shape of that lemma the file does not yet
have. Then the restatement of section 160 through `cstr_indices_spine`, which is
`distr_subst` and `context_subst_fun` as section 165 says, and the assembly
closes.

---

## 167. The narrowings

Both narrowings section 166 named are proved.

  * `conv_subslet2_conv_ctx` in `Typing/PCUICSubstCongr.v`: the LEFT context of
    the two-context relation travels along a context relation. It is
    `conv_subslet_conv_ctx` at the two-context form and CHEAPER than it, because
    the right-hand entries are typed at the RIGHT context, which does not move;
    only the left entry's typing and the conversion's index have to travel. The
    `assumption_context` is needed for the same reason as there, a let's entry
    being the body substituted and so tied to the declaration that moves.
  * `ind_indices_rel_gen` in `Conversion/PCUICChainProdInj.v`: section 163's
    `pred_ctx_indices_rel` generalised so that the PARAMETER relation is an
    argument. That was the right move: the assembly needs two instantiations of
    the same chain, one where both the parameters and the instance travel (from
    the constructor's to the case's, which is `pred_ctx_indices_rel`) and one
    where only the INSTANCE does (the case's parameters on both sides, which is
    `pred_ctx_indices_rel_ui`, the parameter relation there being
    `conv_subslet_refl` of the subslet the first one already carries). Written out
    twice it would have been sixty lines twice; as one lemma with the relation as
    a parameter it is one.

**Why this finishes the shape.** The composed relation of section 166 is
`conv_subslet2 Γ (rev I2) (rev I1) Ξ_A' Ξ_P`, whose conversions sit at `Ξ_A'`'s
types, the inductive's index telescope at the case's parameters but the
CONSTRUCTOR's instance. `pred_ctx_indices_rel_ui` relates `Ξ_P` to `Ξ_A'`, and
`conv_subslet2_conv_ctx` moves the left context along it, giving

    conv_subslet2 Γ (rev I2) (rev I1) Ξ_P Ξ_P

with the conversions at the PREDICATE context's own types. That is the index
half of what `conv_arity_spine_of_conv_subslet` consumes, and it needs no
narrowing to a one-context relation after all: that lemma reads only the
CONVERSIONS out of the relation it is given, never the right-hand entries'
typings, so a two-context version of it is the same proof with
`conv_subslet2`'s inversion in place of `conv_subslet`'s.

**What is left.** Three mechanical steps, no new fact: the two-context reading of
`conv_arity_spine_of_conv_subslet` just described, with the [conv_subslet2] forms
of `conv_subslet_skipn` and `conv_subslet_ass_inv` it needs; the restatement of
section 160's conversions through `cstr_indices_spine` and section 165's
identity, which is `distr_subst` and `context_subst_fun`; and then the assembly
itself, `cumul_mkApps_conv_arity_spine` at `ptm` with
`arity_spine_it_mkProd_or_LetIn_sort` for the spine and
`construct_app_conv_pars` for the scrutinee's entry.

---

## 168. Finishing the second component: what closed, and the one thing that did not

An attempt to carry `branch_spine_subst_stmt` to the end. The INDEX entries are
now complete, and the attempt located the last obstruction, which is NOT where
sections 165 to 167 expected it.

**What closed.**

  * `type_of_constructor_shape` now also identifies what is left of the
    conclusion's spine after the parameters: the DECLARED indices, with the
    `inds` substitution merged into the spine's own by `subst_app_simpl`.
    `construct_ind_spine_conv` passes it on. This is the one place in the
    development where the conclusion's spine is still concrete, so it is the
    only place that identification can be made.
  * `decl_term_typed_subst` and `conv_subslet2_of_subslet_decl`: a substitution
    the DECLARATION carries, instantiated at two related instances and
    substituted on both sides, IS a two-context relation. The induction is over
    the `subslet`; at each entry the conversion is `decl_term_conv_subst` and the
    two typings are `decl_term_typed_subst`, and the only arithmetic is
    `distr_subst`, which splits the entry's type exactly as the target relation
    prescribes. At a definition the entry is itself the body substituted, so it
    splits the same way. This is what turns section 160's ENTRY-BY-ENTRY
    conversions into a relation, which is what the assembly consumes.
  * `cstr_indices_conv_rel`: the branch type's index entries as a
    `conv_subslet2` over the inductive's index telescope at the constructor's
    parameters and instance against the case's. `cstr_indices_spine` supplies the
    substitution, section 165's identity
    (`ind_indices_presentations_len`, the lift amount taken as a separate
    argument so that two substitutions of the same length do not clash under
    rewriting) turns the declaration's presentation of the telescope into the
    inductive's, and `context_subst_assumption_rev` turns the substitution into
    the reversed spine, the index telescope being let-free.
    `assumption_context_lift_context` is the small fact a lift keeps a context
    let-free.

With those, the index half of the predicate spine is entirely in place: route A
(`construct_ind_spine_conv` split by `conv_subslet_app_inv`), route B
(`cstr_indices_conv_rel`), and sections 166 and 167's symmetry, transitivity and
narrowing compose them into the relation over the predicate context's own types.

**The one thing that did not, and why it is not more plumbing.** The predicate
context's LAST declaration is the scrutinee's, and its entry asks for

    Σ ;;; Γ ⊢ scrutinee ≤s[Conv] (the branch type's constructor application)
              : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)

the AMBIENT type, because that is what the predicate context prescribes there.
`construct_app_conv_pars` (section 160) proves that conversion, but at the type
the constructor's own arity spine ENDS at, and those two types are related in
`construct_ind_spine_conv` by a `whred` and a `Chain`, never by a single
conversion at a sort. Moving the conversion across is therefore the
chain-collapse that section 141 ruled out, and no amount of further bookkeeping
reaches it.

**What WOULD reach it, and it is not chain collapse in general.** The chain in
question is not arbitrary. Its source is a let-only telescope over an applied
inductive (`arity_spine_ind_concl` leaves no assumptions) and its target is the
ambient applied inductive, and the two are separated by exactly two things:

  * ZETA. A let-only telescope over a SORTED body converts to its zeta-normal
    form at that sort: each step is `cumul_zeta` read at the type, with the
    body's type instantiated at a sort, so every step's index is the same sort
    and `cumul_Trans` composes them. This is the typing-side content of
    `arity_spine_whred_concl` and is the one shape of chain that does collapse.
  * the INDUCTIVE head. The zeta-normal form and the ambient type are two
    applications of `tInd` at comparable instances whose spines
    `construct_ind_spine_conv` already relates, so `cumul_Ind` and
    `conv_arity_spine_of_conv_subslet` compare them exactly as
    `construct_app_conv_pars` compares the two constructor applications, the
    inductive's telescope being let-free by the standing restriction. What it
    needs beyond that is an `arity_spine` for the zeta-normal form over
    `idecl.(ind_type)@[u]`, which is `PCUICCongrRight.ind_head_spine` at a typing
    of it.

So the second component is one lemma away, and that lemma is about the SHAPE of
this particular chain, not about chains.

---

## 169. The finish line, located exactly

Continuing section 168. The chain that stands between the scrutinee's entry and
the end is a REDUCTION, and reductions collapse:

  * `cumul_of_whred`: a `whred` between typed terms IS a conversion, at the type
    the subject has. Each step is (O2), `Whred1CumulSpecAtStatement`, and subject
    reduction (O1) carries the type to the next, so the index NEVER MOVES and
    `cumul_Trans` composes. That is exactly why a reduction collapses and a chain
    does not: a chain's steps carry sorts of their own, a reduction's steps are
    all at the subject's one type. Both statements are named open statements of
    this development and both are taken as explicit hypotheses OF THE LEMMA, not
    of the file's section, so the file's debt is unchanged; (O1) is moreover
    derived, not assumed, from the hypotheses this file already carries
    (`whred1_sr_from_named_debt`).

**What the scrutinee's entry now reduces to, and it is one sort.** Write `T0` for
the type the constructor's arity spine ends at, `T0'` for its weak head normal
form, which `arity_spine_whred_concl` exhibits as `mkApps (tInd ind u) (map
(subst0 s) l)`, and `A` for the ambient type `mkApps (tInd ind u') args'`. Then:

  * `T0'` and `A` are two applications of `tInd` at comparable instances whose
    SPINES `construct_ind_spine_conv` already relates. `cumul_Ind` compares the
    heads, `conv_arity_spine_of_conv_subslet` (section 158) walks the spines down
    the inductive's telescope, which the standing restriction makes let-free, and
    the `arity_spine` it needs is `arity_spine_it_mkProd_or_LetIn_sort` at the
    `spine_subst` the relation's own `subslet` gives, `ind_type_arity` putting
    the arity in telescope form. So `T0' ≤ A : tSort sI` is reachable with what is
    already proved, and `A : tSort sI` comes for free from it by
    `cumulSpec0_typing`. The sort at which the two are compared does not have to
    be prescribed: `cumul_Cumul` quantifies over it.
  * `T0 ≤ T0'` is `cumul_of_whred`, at any type of `T0`.

**The one thing missing is that those two are at the SAME sort**, that is
`Σ ;;; Γ |- T0 : tSort sI`. Validity gives `T0` some sort, and the congruence
gives `T0' ≤ A` at the inductive's; the typed conversion has no principality to
reconcile them, and `T0` reduces TO `T0'`, so subject reduction is the wrong way
round. What would settle it is a sorting of `T0` at the inductive's own sort,
which is available in principle where `T0` is built: `T0` is a let-only telescope
over `mkApps (tInd ind u) l'` (`arity_spine_ind_concl`), and `type_LetIn_sort`
carries a sort through a let unchanged, so it suffices to sort that applied
inductive under the telescope. `arity_spine_ind_concl` records only the LENGTH of
`l'`; strengthening it to carry a `typing_spine` for `l'` over
`idecl.(ind_type)@[u]` would give the sort, and it is the same strengthening that
`arity_spine_whred_concl` already performs for the SUBSTITUTION.

So the second component is one strengthening of `PCUICIndSpine.arity_spine_ind_concl`
away, and everything else for it is proved.

---

## 170. The strengthening of `arity_spine_ind_concl`

Section 169's strengthening is proved, in the form the scrutinee's entry wants.

  * `arity_spine_ind_concl_sorted`: the residual conclusion is sorted at THE SAME
    SORT the original was. `PCUICIndSpine.arity_spine_ind_concl` records the
    residual telescope and the LENGTH of the residual spine; the sort costs
    nothing more, because each step of the walk substitutes the telescope's
    outermost declaration away and the substitution theorem carries a sorting
    through unchanged, `tSort s` being closed. The `subslet` each step needs is
    the singleton the `arity_spine` constructor already carries, `subslet_def_tip`
    at a let and `subslet_ass_tip` at an assumption.
  * `it_mkProd_or_LetIn_sort_letonly`: a telescope with NO ASSUMPTIONS is sorted
    at its body's sort. A product would raise the sort and a let does not, which
    is `PCUICValidity.type_LetIn_sort`; and the residual telescope has no
    assumptions exactly when the spine is exhausted, which is what
    `arity_spine_ind_concl` counts.

Together: given the constructor's conclusion sorted at `s` under its own
telescope, the type `T0` the spine ends at is sorted at `s`, and section 169's
two conversions then compose at `s`.

**One input remains, and it is the last one.** The two must meet at the
INDUCTIVE's sort, because that is where `cumul_Ind` and the spine congruence run,
so what is needed is

    Σ ;;; Γ ,,, Δ |- mkApps (tInd ind u) l : tSort (ind_sort idecl)@[u]

with `Δ` the constructor's telescope and `l` its conclusion's spine. Inverting
`on_ctype`'s sorting of `cstr_type` does NOT give it: it gives some sort of its
own, and it would need `letin_sort_inv` to get past the argument context's lets.
The right route is the direct one, `type_arity_spine` at `type_Ind` and
`arity_spine_it_mkProd_or_LetIn_sort`, which asks for a `spine_subst` of `l` over
the inductive's telescope in `Γ ,,, Δ`. Under the standing restriction that
telescope is let-free, so the `context_subst` half is `mk_ctx_subst_spec` at the
length `construct_ind_spine_conv` already carries; the `subslet` half is the
constructor's conclusion applying its own inductive correctly, whose index block
is `cstr_indices_spine` (section 164) and whose parameter block is the statement
that `to_extended_list_k` is a substitution for the context it enumerates,
upstream's `spine_subst_to_extended_list_k`, which this branch does not have and
which for an assumption context is `type_Rel` and `nth_error` bookkeeping.

That is the whole of what `branch_spine_subst_stmt` is still waiting on.

---

## 171. A context's own variables instantiate it

The parameter half of section 170's missing input is proved, and cheaply, by
noticing that this branch already has the fact in a disguised form.

  * `smash_context_assumption_context`: smashing does NOTHING to a let-free
    context. The accumulator has to be generalised, and then it is six lines.
  * `subslet_weaken_ctx`: a substitution list survives an ambient context
    underneath, by `weaken_ctx` at each entry.
  * `subslet_to_extended_list_k`: a let-free CLOSED context is instantiated by
    its own de Bruijn indices, at any depth.
    `PCUICProjTypeValid.spine_subst_smash_inv` already says a context is
    instantiated by the extended list of its SMASHING, which for a let-free
    context is itself; `context_subst_assumption_rev` (section 154) identifies
    the substitution it produces with the reversed extended list, since a
    `context_subst` over a let-free context is the reversed spine; and
    `subslet_lift` puts it past an extension, the lift being the identity on the
    context because the context is closed (`closed_ctx_lift`) and on the list
    because it is `to_extended_list_k_lift`.

Upstream this is `PCUICSpine.spine_subst_to_extended_list_k`, which this branch
does not have; going through the smashing avoids the `all_rels` development that
proof rests on, and avoids proving that the identity substitution is the identity,
which has no lemma here and would be a term induction over every constructor.

**What is left of the input**, and it is the index half glued to this one. The
`spine_subst` of the constructor's conclusion over the inductive's telescope
splits by `subslet_app` into the parameter block, which is the lemma above at
`Δ := (ind_params mdecl)@[u]` and `Ξ := ` the argument block, and the index
block, which is `cstr_indices_spine` (section 164) moved from the DECLARATION's
environment to `Γ ,,, Δ`. That move is the one remaining computation: it
instantiates at `u` and substitutes by the substitution that is the CONTEXT'S OWN
VARIABLES on the parameters and arguments and `inds` on the arities, which
`subslet_to_extended_list_k` and `PCUICValidityCtor.subslet_inds` now both supply,
glued by `subslet_app`; what it then needs is that substituting a context's own
variables acts as a lift, so that the index telescope comes back as
`subst_context (List.rev (parameter block of the spine)) 0 ((ind_indices idecl)@[u])`,
which is the shape `subslet_app` asks for.

---

## 172. The index half, and why the gluing happens at the declaration

Substituting a context by its OWN variables is a lift. That is the identity
section 171 asked for, and it is now proved, as
`subst_context_to_extended_list_k_lift` of `Conversion/PCUICChainProdInj.v`:

```coq
assumption_context Δ -> closedn_ctx #|Δ| Ξ ->
subst_context (List.rev (to_extended_list_k Δ k)) 0 Ξ = lift_context k 0 Ξ
```

The route is short once the right base fact is isolated. For a let-free context,
`List.rev (to_extended_list Δ)` is literally `idsn #|Δ|`, the identity
substitution of the sigma calculus (`rev_to_extended_list_idsn`, through
`reln_alt_eq` and `reln_alt_lift`, the shift step being `idsn_cons_lift`). An
identity substitution is the identity on anything the context closes, at ANY
depth, because `⇑^n (idsn m ⋅n ids)` agrees with `ids` below `m + n`, which is
`subst_idsn_consn_lt` below the depth and `subst_consn_ge` above it; that is
`subst_idsn_id_k`, and `Conversion/PCUICInstConv.inst_ext_closed` turns the
agreement into the equation on closed terms. The context version follows
declaration by declaration, and the lift then comes out of
`distr_lift_subst_context`: lifting the identity substitution IS the substitution
by the lifted identity, and the telescope itself does not move because it is
closed (`closed_ctx_lift`).

This branch's `PCUICInstConv.subst_id` is the same statement at depth 0 only, so
it does not serve; the depth is exactly what a telescope needs, since its j-th
declaration is closed at `#|Δ| + j` and not at `#|Δ|`.

**Where the gluing happens.** Section 171 proposed to glue at `Γ ,,, Δ`, the
CASE's environment. That is the wrong place, and the reason is worth recording:
at `Γ ,,, Δ` the parameter block of the conclusion's spine has already been
instantiated at `u` and had `inds` substituted through it, so it is no longer
`to_extended_list_k` and `subslet_to_extended_list_k` does not apply to it
verbatim. In the DECLARATION's environment it is `to_extended_list_k` on the
nose, that being what `cstr_concl` is defined to be. So the gluing is done there,
as `cstr_concl_spine`:

```coq
declared_constructor Σ (ind, k) mdecl idecl cdecl ->
wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
assumption_context (ind_params mdecl) ->
∑ σ,
  context_subst (ind_params mdecl ,,, ind_indices idecl)
    (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl| ++ cstr_indices cdecl) σ
  × subslet (Σ.1, ind_universes mdecl)
      (arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,, cstr_args cdecl)
      σ (ind_params mdecl ,,, ind_indices idecl)
```

The parameter block is `subslet_to_extended_list_k` at
`Γ := arities_context (ind_bodies mdecl)`, `Δ := ind_params mdecl` and
`Ξ := cstr_args cdecl`, which is why that lemma and its two helpers moved out of
`Section ChainProdInj` and into `Section TelescopeWfLocal`, where the global
environment is a parameter and can be instantiated at
`(Σ.1, ind_universes mdecl)`. The index block is `cstr_indices_spine` (section
164), and the two meet through the identity above, `cstr_indices_spine` being
stated over the index telescope LIFTED past the constructor's arguments and
`subslet_app` asking for it SUBSTITUTED by the parameter block.
`context_subst_assumption`, the converse of `context_subst_assumption_rev`,
presents the parameter block on the `context_subst` side.

**What is left.** The conclusion's SORT, which is what section 169 needs. With
`cstr_concl_spine` the declared conclusion is a full spine over the inductive's
own telescope, so `ind_arity_eq` sorts it at `ind_sort idecl` in the
declaration's environment; the transport to the case's environment is then on a
TYPING and not on a spine substitution, which is the standard three steps
(`typing_subst_instance_decl`, then `substitution` by
`PCUICValidityCtor.subslet_inds`, then `weaken_ctx`), and a sort is closed so it
survives all three as `(ind_sort idecl)@[u]`. The context those steps produce is
`subst_context (inds ...) 0 ((ind_params mdecl ,,, cstr_args cdecl)@[u])`, which
is `ctor_telescope ind mdecl cdecl u` by definition, so the result lands exactly
where `arity_spine_ind_concl_sorted` consumes it.

---

## 173. The conclusion's sort, and the end of the constructor's spine

Section 169 needed the type at which the constructor's arity spine ENDS to be
sorted at `(ind_sort idecl)@[u]`, that being the sort at which the `cumul_Ind`
congruence of the scrutinee's entry is built. That is now proved, in four
steps, all of them in `Conversion/PCUICChainProdInj.v`.

  * `cstr_concl_head_typed`: the head of `cstr_concl` is the inductive's own
    variable of `arities_context`, and `nth_error_arities_context` says its
    declaration carries `ind_type idecl` unchanged. The lift `type_Rel` applies
    is the identity because the arity is closed
    (`PCUICClosedTyp.declared_inductive_closed`).
  * `cstr_concl_sorted`: the conclusion is the head applied to the FULL spine of
    the inductive's telescope, which is `cstr_concl_spine` of section 172, so
    `ind_arity_eq` plus `arity_spine_it_mkProd_or_LetIn_sort` walk the arity down
    to `tSort (ind_sort idecl)` in the declaration's environment. The sort's own
    well formedness comes from `onArity` through `it_mkProd_or_LetIn_body`, a
    companion of `it_mkProd_or_LetIn_wf_local` that reads off the body's typing
    rather than the context's well formedness.
  * `ctor_concl_sorted`: the transport to the case's environment, which is the
    three standard moves (`instantiate_minductive`, then `substitution` by
    `PCUICValidityCtor.subslet_inds`, then `weaken_ctx`). A sort is closed, so it
    survives all three as `(ind_sort idecl)@[u]`, and the context the middle move
    produces is `ctor_telescope` by definition. The statement is phrased against
    the equation `type_of_constructor ... = it_mkProd_or_LetIn (ctor_telescope ...) C`
    that `type_of_constructor_shape` hands its callers, so no component has to be
    added to that tuple: `type_of_constructor_body` redoes the same computation
    and stops one step earlier, and `it_mkProd_or_LetIn_body_inj` identifies the
    two bodies.
  * `ctor_spine_end_sorted`: the spine of a constructor APPLICATION consumes
    every assumption of the telescope, so what is left of the telescope at the
    end of the walk is let-only. `arity_spine_ind_concl_sorted` was strengthened
    to carry the count `context_assumptions Δ' + #|args| = context_assumptions Δ`
    along with the sorting, exactly as `PCUICIndSpine.arity_spine_ind_concl`
    does, which turns the length hypothesis into `context_assumptions Δ' = 0`;
    and `it_mkProd_or_LetIn_sort_letonly` (section 170) then sorts the residue at
    the same sort.

**What is left** is the scrutinee's entry itself, and then the assembly.
`construct_app_conv_pars` gives the conversion at `T0`, `cumul_of_whred` (section
169) collapses `T0` to its weak head normal form, and the two now compose because
both are at `tSort (ind_sort idecl)@[u]`: the first by the corollary above, the
second by subject reduction for `whred`. After that the predicate spine assembles
from the index entries (sections 165 to 167) and this one, and
`branch_spine_subst_stmt` closes.

---

## 174. The scrutinee's entry closes

Section 169's finish line is reached. `construct_app_conv_ambient` of
`Conversion/PCUICChainProdInj.v` relates the two constructor applications, the
scrutinee and the one `case_branch_type` writes, at the type the AMBIENT
judgement gives the scrutinee, which is what the entry of the predicate context
asks for:

```coq
Σ ;;; Γ |- mkApps (tConstruct ind k u) args : mkApps (tInd ind u') (pars1 ++ indices) ->
#|pars1| = ind_npars mdecl -> #|indices| = #|ind_indices idecl| ->
Σ ;;; Γ ⊢ mkApps (tConstruct ind k u) args
        ≤s[Conv] mkApps (tConstruct ind k u') (pars1 ++ skipn (ind_npars mdecl) args)
        : mkApps (tInd ind u') (pars1 ++ indices)
```

Only `cumul_Cumul` moves the type index, and it asks for the two TYPES to be
converted at one sort. That sort is the inductive's own, `(ind_sort idecl)@[u]`,
and all three pieces now live there:

  * `T`, the type at which `construct_app_conv_pars` relates the two
    applications, is sorted there by `ctor_spine_end_sorted` (section 173).
    `construct_app_conv_pars` was strengthened to hand that sorting out, along
    with the weak head normal form of `T` and the instances, since all of them
    are already in its proof; the lemma moved to the end of the section so that
    it can use section 172's and 173's material.
  * `T` converts to its weak head normal form `mkApps (tInd ind u) vals` at that
    same sort, by `cumul_of_whred`: a reduction's steps are all at the subject's
    one type, so the index never moves and `cumul_Trans` composes. This is the
    step for which the file takes (O2) and subject reduction as explicit
    hypotheses of the lemma rather than of the section.
  * the normal form converts to the ambient type by `cumul_Ind` on the heads and
    the spine congruence on the arguments, which `ind_type_arity` presents as a
    walk down the inductive's telescope ending at `tSort ((ind_sort idecl)@[u])`.
    The `arity_spine` that walk needs is `arity_spine_it_mkProd_or_LetIn_sort` at
    the `spine_subst` the relation's own `subslet` gives
    (`ind_telescope_spine_subst`), the telescope being let-free by the standing
    restriction so that `context_subst_assumption` supplies the other field.

The typing of the ambient type at that sort, which `cumul_Cumul` also asks for,
is read off the conversion itself by `PCUICCumulTyping.cumulSpec0_typing`, so no
appeal to principality or to validity is needed anywhere.

**What is left** is the assembly: the predicate context's entries are now all
proved, the index ones in sections 165 to 167 and the scrutinee's here, so
`branch_spine_subst_stmt`'s second and third components follow by
`typing_subst_congr` over the predicate context and the `conv_subst` those
entries build.

---

## 175. The second component closes, and the three steps left in the third

**The second component of `branch_spine_subst_stmt` is proved.** It is
`pred_spine_typed` of `Conversion/PCUICChainProdInj.v`, and it costs almost
nothing, because `PCUICCasePredicate.case_predicate_spine_subst` is DISCHARGED
on this branch and its premises are exactly the `case_side_conditions` and the
scrutinee's typing that the statement carries. With the spine substitution in
hand, `type_it_mkLambda_or_LetIn` (a plain induction, `type_Lambda` at an
assumption and `type_LetIn` at a definition) types the predicate at
`it_mkProd_or_LetIn predctx (tSort ps)`, and `arity_spine_it_mkProd_or_LetIn_sort`
walks that down to `tSort ps` along the predicate's own spine.

`case_predicate_spine_subst` is now derived from a strengthened
`case_predicate_spine_subst_split`, which returns the same proof's other
products: the SPLIT of the predicate context into its index block and the
scrutinee's declaration, and, for ANY instantiation of the index block, the
identity that makes that declaration's type the applied inductive. A consumer
that has to put a CONVERSION at that entry needs the identity, since the entry's
type is the index the relation prescribes there; the `spine_subst` alone only
records that the scrutinee is typed there.

**The shape of the third component**, worked out and recorded here because the
route is now fixed and only bookkeeping separates it from the end.
`case_branch_type_snd_subst` (section 156) already says the left-hand side is
`mkApps ptm (I1 ++ [c1])`, where `I1` is the branch type's index spine and `c1`
the constructor application it writes, and the goal's right-hand side is
`mkApps ptm (indices ++ [c])`. So the component is
`cumul_mkApps_conv_arity_spine` at `ptm`, with `cumul_Refl` of the predicate's
own typing for the head and a `conv_arity_spine` for the spine, and `cumul_Sym`
at the end to put the branch type back on the left. The spine splits in two:

  * the SCRUTINEE's step is one `cas_ass`, whose conversion is
    `construct_app_conv_ambient` (section 174) read through the identity above,
    and whose product sorting is read off the predicate's own `arity_spine` by
    `arity_spine_split`. That lemma, proved here, cuts an `arity_spine` at a
    LET-FREE block: the walk consumes one argument per declaration, so when the
    first block's arguments run out the telescope is exhausted, which is not so
    when there are lets. It is what lets the two blocks be treated separately.
  * the INDEX block is `conv_arity_spine_of_conv_subslet` at the relation
    sections 166 and 167 compose, transported to the predicate context's binder
    names by `conv_subslet_alpha` and read as a one-context relation by
    `conv_subslet_of_conv_subslet2_diag`, both proved here in
    `Typing/PCUICSubstCongr.v`. Note that the two-context relation cannot be
    avoided in favour of a one-context one over the whole predicate context: a
    `conv_subslet` at the scrutinee's entry would ask for the branch type's
    constructor application to be TYPED at the branch type's own index spine,
    which nothing in hand gives, whereas `conv_arity_spine` asks only for the
    conversion.

**What is left is three plumbing steps**, all of them identifications of
substitutions that two lemmas produce by different routes:

  1. `branch_ctx_conv_subslet2` returns its left substitution `ss0` only as the
     left-hand side of a relation, so it cannot be identified with the
     constructor spine's own `firstn #|cstr_args| s` that
     `construct_ind_spine_conv` produces. It should also return the
     `context_subst` it builds, and then `context_subst_fun` identifies them.
  2. Route A, the split of `construct_ind_spine_conv`'s relation by
     `conv_subslet_app_inv` at the parameter block, needs
     `List.rev (map (subst0 s) l) = List.rev I0 ++ List.rev P0` and the
     matching `firstn`/`skipn` computations, `P0` being `firstn (ind_npars mdecl) args`
     by that theorem's own parameter identification.
  3. The two presentations of the branch type's index spine, the one
     `cstr_indices_conv_rel` produces (`subst0 ((ss ++ rev pars) ++ inds)`) and
     the one `case_branch_type_snd_subst` produces (three nested substitutions),
     are the same by `subst_app_simpl` twice.

Nothing in those three needs a new fact about conversion or typing, and the
composition itself (`conv_subslet2_sym`, `conv_subslet2_trans`,
`conv_subslet2_conv_ctx` at `pred_ctx_indices_rel_ui`) is proved already.

---

## 176. The first plumbing step: the two substitutions are one

Section 175's first item is closed. `branch_ctx_conv_subslet2` builds its left
list by splitting the constructor spine's own substitution at the parameters,
but it returned that list only as the left-hand side of a relation, where
nothing tied it to the substitution `construct_ind_spine_conv` hands its own
caller. It now returns the two `context_subst`s it already has in its proof:

  * `context_subst (inst_case_context (firstn (ind_npars mdecl) args) u (cstr_branch_context ind mdecl cdecl))
       (skipn (ind_npars mdecl) args) ss0`, the argument block, which is the
    `context_subst_app` half the proof passes to `conv_subslet2_of_ctx_rel`;
  * `context_subst (ctor_telescope ind mdecl cdecl u) args (ss0 ++ List.rev (firstn (ind_npars mdecl) args))`,
    the whole of it, which is the spine's own `context_subst` written with
    `firstn_skipn` and `context_subst_assumption_rev`, the parameter block being
    the reversed parameters because the parameter context is let-free.

Neither costs anything: both are two lines at the end of a proof that had
already built them. With them `PCUICContextSubst.context_subst_fun` closes the
gap, since a context is instantiated by a given spine in exactly one way, and
`branch_subst_is_ctor_spine` states the consequence in the form the composition
wants: given the caller's own `Δ` and `s` from `construct_ind_spine_conv`,

    s = ss0 ++ List.rev (firstn (ind_npars mdecl) args),   #|ss0| = #|cstr_args cdecl|,

and the relation over the declared telescope restated AT that `s`. That is what
lets route B, whose left list is `subst0 ((ss ++ List.rev pars) ++ inds)` of the
declared indices, be recognised as route A's, whose left list is
`skipn (ind_npars mdecl) (map (subst0 s) l)`, which
`construct_ind_spine_conv` already identifies with
`subst0 (s ++ inds)` of the same declared indices.

Section 175's THIRD item needs no new code either: `subst_flatten3` (section
156) is already the identity in question, and what separates the two
presentations of the branch type's index spine is `app_assoc` and the two length
equations that `branch_subst_is_ctor_spine` now supplies.

**What is left is the second item alone**: route A, the split of
`construct_ind_spine_conv`'s relation by `conv_subslet_app_inv` at the parameter
block. Beside the `firstn`/`skipn` arithmetic it has one genuine gap, and it is
worth recording now rather than meeting it later: the relation exists only in
the NON-DEGENERATE branch of that theorem's disjunction. In the degenerate one
the two instances and the two spines are equal, so the relation wanted is
reflexivity, and reflexivity of `conv_subslet` needs a `subslet` of the
constructor's index spine over the inductive's index telescope, which nothing in
hand supplies there. The natural fix is to make `construct_ind_spine_conv`
return that `subslet` in both branches, its degenerate one getting it the same
way `ind_telescope_spine_subst` (section 174) gets one, from the typing of the
applied inductive the spine ends at.

---

## 177. Route A

Section 175's second item is closed, and the gap section 176 anticipated in its
degenerate branch turned out not to need filling: it needed restating.

`conv_subslet_index_split` is the cut itself, and it is pure arithmetic:

```coq
#|I0| = #|X| -> #|I1| = #|X| ->
conv_subslet Γ (List.rev (pars0 ++ I0)) (List.rev (pars1 ++ I1)) ((P ,,, X)@[u]) ->
conv_subslet2 Γ (List.rev I0) (List.rev I1)
  (subst_context (List.rev pars0) 0 X@[u]) (subst_context (List.rev pars1) 0 X@[u])
```

`conv_subslet_app_inv` (section 163) does the work; what is added is that
reversing an append puts the INDEX block first, so the `firstn` and `skipn` that
lemma takes are the two blocks, and that the substituted telescope it produces
is `inst_case_context` at each side's own parameters by definition. The
statement is over arbitrary `P` and `X` because nothing about the inductive
enters.

`construct_ind_index_rel` packages it against `construct_ind_spine_conv`, with
the left list already written in the form route B produces it: the constructor's
own spine substitution is the branch relation's left list followed by the
reversed parameters (section 176), so
`skipn (ind_npars mdecl) (map (subst0 s) l)`, which that theorem identifies with
`subst0 (s ++ inds)` of the declared indices, is
`subst0 ((ss0 ++ List.rev pars0) ++ inds)` of them, which is exactly what
`cstr_indices_conv_rel` has on its left.

**The degenerate branch.** Section 176 recorded that reflexivity there would ask
for a `subslet` of the constructor's index spine over the inductive's index
telescope, which nothing supplies, and proposed strengthening
`construct_ind_spine_conv` to return one. That is not needed. In that branch the
two instances and the two spines are EQUAL, so the composition has nothing to
compose: it uses route B alone. So the branch is returned as the three equations
it is,

    u' = u,  pars1 = firstn (ind_npars mdecl) args,  indices = I0,

read off by `app_inj_length_l` from that theorem's own parameter identification,
and the composition will case on them rather than on a relation. Returning a
relation would have been the more uniform interface and the more expensive one.

**What is left of the third component** is the composition itself, and it is
sections 166 and 167's material with no new fact: `conv_subslet2_sym` on route A
and `conv_subslet2_trans` with route B compose them at the constructor's index
telescope, and `conv_subslet2_conv_ctx` at `pred_ctx_indices_rel_ui` narrows the
left context to the predicate's own. Route B is one application of
`cstr_indices_conv_rel` to `branch_decl_conv_subslet2`, which section 160 already
built in exactly the shape it asks for. The context relations the symmetry and
the transitivity need are `ind_indices_rel_gen` (section 167) at the parameter
relation `branch_ctx_conv_subslet2` returns.

---

## 178. The composition

Sections 166 and 167's plan is carried out, as `pred_ctx_index_conv` of
`Conversion/PCUICChainProdInj.v`:

```coq
conv_subslet2 Γ (List.rev indices) (List.rev I1)
  (inst_case_context pars1 u' (ind_indices idecl))
  (inst_case_context pars1 u' (ind_indices idecl))
```

with `I1` the branch type's index spine in the form `case_branch_type_snd_subst`
produces it up to `subst_flatten3`. The case's indices are on the LEFT, which is
the side the predicate's own `arity_spine` is for, and both contexts are the
predicate's own, so `conv_subslet_of_conv_subslet2_diag` (section 175) reads it
as the one-context relation `conv_arity_spine_of_conv_subslet` consumes.

Nothing new was needed. Route B is one application of `cstr_indices_conv_rel`
(section 168) to the relation over the DECLARED telescope, which is route A's
telescope relation with the arities' block put back in front of it by
`conv_subslet2_app` and `conv_subslet2_inds`, exactly as
`branch_decl_conv_subslet2` (section 160) does; the reason that lemma is not
simply called is that its `ss0` is a fresh existential, whereas route A's is tied
to the constructor's own spine substitution by section 176. Then
`conv_subslet2_sym` on route A and `conv_subslet2_trans` compose the two at the
constructor's index telescope, and `conv_subslet2_conv_ctx` along
`pred_ctx_indices_rel_ui` narrows the left context to the predicate's own.

The three telescopes involved are all well formed by `inst_case_indices_wf_local`,
which is `ind_telescope_wf_local` (section 174) substituted by whichever
parameter spine is at hand; the case's parameters at the case's INSTANCE get
their `subslet` from `conv_subslet2_of_conv_subslet` at the parameter halves
`branch_ctx_rel_halves` relates, which is the only place the instance change
enters the well formedness. The two context relations the symmetry and the
narrowing are taken along are the two instantiations of `ind_indices_rel_gen`
that section 167 predicted: parameters move at a fixed instance for the first,
the instance moves at fixed parameters for the second.

**The degenerate branch costs nothing**, as section 177 said it would: there the
two instances and the two spines are equal, so route B IS the goal, and the whole
case is `destruct hA as [(-> & -> & ->)|hA]; [exact hB|]`.

**What is left of the third component** is the assembly: with the index relation
and the scrutinee's entry (section 174) in hand, the spine splits by
`arity_spine_split` (section 175), the index block goes through
`conv_arity_spine_of_conv_subslet` and the scrutinee's through one `cas_ass`,
`conv_arity_spine_app` joins them, and `cumul_mkApps_conv_arity_spine` at `ptm`
with `cumul_Refl` of `pred_spine_typed`'s own typing closes it, `cumul_Sym`
putting the branch type back on the left. The one identification still to make is
`case_branch_type_snd_subst`'s three nested substitutions against this section's
`(ss ++ List.rev pars) ++ inds`, which is `subst_flatten3` and `app_assoc`.

---

## 179. The assembly, and the one thing it does NOT yet close

`branch_spine_subst_of` of `Conversion/PCUICChainProdInj.v` proves
`branch_spine_subst_stmt Σ`, all three components, with no `Admitted` anywhere
and only the two guard-condition axioms under `Print Assumptions`.

**The assembly**, which is what sections 175 to 178 had reduced it to:

  * the FIRST component is `branch_ctx_subslet_alpha` (section 155) verbatim,
    modulo `ind_npars mdecl = ci_npar ci`;
  * the SECOND is `pred_spine_typed` (section 175);
  * the THIRD splits the predicate's own `arity_spine` at the index block with
    `arity_spine_split`, whose strengthened form says the residual type after a
    let-free block is that block substituted, so the type the scrutinee's entry
    is reached at is `subst0 (List.rev indices) ty`, which
    `case_predicate_spine_subst_split` identifies with the ambient applied
    inductive. The index block then goes through
    `conv_arity_spine_of_conv_subslet` at section 178's relation, read at the
    predicate context's own binder names (`conv_subslet_alpha`) and as a
    one-context relation (`conv_subslet_of_conv_subslet2_diag`); the scrutinee's
    step is one `cas_ass` whose conversion is `construct_app_conv_ambient`
    (section 174) and whose product sorting is read off the second half of the
    split; `conv_arity_spine_app` joins them; and
    `cumul_mkApps_conv_arity_spine` at `ptm`, with `cumul_Refl` of
    `pred_spine_typed`'s own typing, closes it, `cumul_Sym` putting the branch
    type on the left. The branch type's own shape is
    `case_branch_type_snd_subst` (section 156), and the two presentations of its
    index spine meet by `subst_flatten3` and `app_assoc`, as section 176 said
    they would.

Two facts that had been assumed all along turn out not to need assuming: the
standing well formedness of the inductive's telescope is
`ind_params_indices_wf_local`, read off `onArity` and `ind_arity_eq` through
`it_mkProd_or_LetIn_wf_local`; and binder names do not decide whether a context
is let-free (`assumption_context_alpha`).

**What the theorem still assumes, and the one assumption that is VICIOUS.**
Its hypotheses are the file's standing set (`gaps`, `hO8Ty`, `hO3`, `hO3D`,
`hSort`, `hRelExcl`), `telescope_chain_app`, (O2)
`Whred1CumulSpecAtStatement`, subject reduction for `whred1`, and the standing
let-free restriction of section 141, now stated once as

```coq
forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl)
```

All of those are fine EXCEPT `gaps`, and the appendix on circularity says
exactly why: `cumul_typing_gaps` has `gaps_branch_spine : branch_spine_subst_stmt Σ`
as a field, so deriving that statement from the record that contains it is
circularity of DISCHARGE, the one kind Rocq cannot see. The theorem is a
genuine conditional theorem and it compiles, but it does not yet CLOSE the gap.

**Where the dependence enters, exactly.** Every use of `gaps` in
`Conversion/PCUICChainProdInj.v`, all fifteen of them, is one use of
`PCUICCumulTyping.cumulSpec0_typing`: the two sides of a conversion are typed at
its index. That theorem is proved by induction over every rule of `cumulSpec0`,
and its `cumul_iota` case is where `gaps_branch_spine` is consumed
(`PCUICCumulTyping.v:862`, through `iota_rhs_typing`). So the circle is not
diffuse: it is one lemma, used for one purpose.

**What would break it**, in increasing order of ambition: state
`cumulSpec0_typing` as its own named statement and take THAT as the hypothesis
instead of the whole record, which at least makes the remaining question
precise; or prove the restricted form of it that the conversions built here
actually need, since none of them is built by `cumul_iota`; or remove
`branch_spine_subst_stmt` from `cumul_typing_gaps` altogether, which is what
this development has been working towards and which this theorem is the last
ingredient of.

---

## 180. Injectivity of the type constructors, stated

`PCUICInjectivity.v` states, as one named `Definition` of a `Type`
(`TypeCtorInjStatement`), the analogue of Property 1 of Meven Lennon-Bertrand's
"What Does It Take to Certify a Conversion Checker?" (FSCD 2025,
`10.4230/LIPIcs.FSCD.2025.27`, extended version `arXiv:2502.15500`), which that
paper isolates as the property the whole certification rests on. The file
compiles, admits nothing and declares no axiom.

**The statement.** Two weak head normal forms, each typed at a sort of its own,
related by `cumulSpec0` at a sort index, agree on their head in one of four
ways (`type_ctor_agree`): two sorts related by `compare_sort` at `pb`; two
products with `eq_binder_annot`, domains at `Conv` and codomains at `pb`; two
applications of the same inductive; or two neutrals, related at `Conv`.

**Six decisions, each recorded at length in the file's header.**

1. The reference's `Γ ⊢ T ≅ T'` becomes `Σ ;;; Γ ⊢ T ≤S[pb] T' : tSort S`, so
   the comparison direction is carried through: sorts at `pb`, a product's
   codomain at `pb` and its domain at `Conv`, which is `cumul_Prod` read
   backwards.
2. `isTy` becomes `whnf` plus a sorting. The four shapes those leave are
   `WhnfTypeShapeStatement`, and section 5 of the file PROVES that statement
   from the new one (`whnf_type_shape_of_inj`), by reading it at `T' := T` with
   `cumul_Refl` for the conversion. So the assumption subsumes an existing
   entry of the table rather than adding to it, and the lambda, constructor
   spine, cofix spine and primitive shapes do not have to be excluded twice.
3. **This is where the general inductive types enter.** The reference's
   `T = N = T'` is a syntactic equality, `N` being the one inductive of that
   theory, with no parameters, no indices and no universe instance. Here the
   case is `mkApps (tInd i u) args` against `mkApps (tInd i u') args'`: the
   inductive NAME is shared, the instances are compared positionwise at `Conv`
   as in `cumul_Ind` (no inductive cumulativity, so `pb` is inert), and the two
   spines are walked together by `conv_spine` against the DECLARED ARITY
   `idecl.(ind_type)@[u]`. Not an `All2` at a free list of types: that is the
   defect the note at `cd_Ind` already records, and the arity pins every
   argument's type by construction. The reference's separate `T = U = T'` case
   disappears into the sort case, PCUIC having a lattice of sorts.
4. The neutral case concludes at `Conv` even when `pb` is `Cumul`, which is a
   deliberate strengthening: slack is created by `cumul_Sort` and propagated by
   `cumul_Prod`'s codomain and `cumul_Cumul`, and a neutral is neither a sort
   nor a product, so subtyping between neutral types degenerates to conversion.
   Same shape as `cd_ne_type`, whose premise is at `Conv` and conclusion at
   `pb`.
5. The index is a SORT and not an arbitrary type, and that is not a
   convenience: at an arbitrary index `cumul_PI` refutes the statement outright,
   relating any two terms of an irrelevant type. At a sort index it cannot fire,
   and exactly because of `sort_not_irrelevant`.
6. Both sides carry their OWN sorting. `cumul_Ind` and `cumul_Construct` pin
   the conclusion type by typing the left side only (section 1), so the right
   side's sorting is not a consequence of the conversion. Requiring it makes
   this a weaker assumption, which is the direction to err in.

**Refutation attempted and failed, as it must.** The branch's standing
refutation is the beta redex: a universally quantified source is reached by
`cumul_beta` from an arbitrary contractum. It has no purchase here, both sides
being required `whnf`, and `beta_redex_not_whnf` is the machine-checked reason:
the head of `tApp (tLambda na A t) a` is the lambda, and a normal form with a
lambda head IS that lambda.

**What is proved from it**, all in the same file: injectivity at each head
(`inj_tSort`, `inj_tProd`, `inj_tInd`), no-confusion in one statement
(`conv_type_same_head`) and as six individual facts, and
`whnf_type_shape_of_inj`.

**What it does NOT give.** The CHAIN forms, `chain_tProd_inj` and
`chain_rigid_not_tProd` of `PCUICTelescopeChain.v`, relate the two ends of a
sequence whose intermediate terms are arbitrary; Property 1 says nothing about
a step between two terms that are not normal, and closing that gap is weak head
normalisation of the intermediates plus subject reduction. Both are in any case
already proved, in `Conversion/PCUICChainProdInj.v`. What the assumption does
give of them is their one-step instances: `inj_tProd` is the first, and
`no_conf_sort_ind` with `no_conf_prod_ind` are the second at the two
`rigid_concl` shapes.

Nothing assumes `TypeCtorInjStatement` yet, so it adds nothing to the open
surface as it stands. The prose list of
`Conversion/PCUICOpenStatements.v` names it, with the note that it subsumes
`WhnfTypeShapeStatement`.

---

## 181. `no_prod_chain_to_sort`, proved from injectivity

Section 7 of `PCUICInjectivity.v` proves `no_prod_chain_to_sort` of
`Conversion/PCUICWhnfTypeShape.v`, as `no_prod_chain_to_sort_of_inj`, and with
it `no_lambda_at_sort`. That was the LAMBDA residue: the one thing
`Conversion/PCUICWhnfTypeShape.v` says `WhnfTypeShapeStatement` costs beyond
what the development already assumes, the other two residues of that statement
having been reduced to `arity_reach_not_sort`.

**What it rests on**, beyond `TypeCtorInjStatement` of section 180:

* `WhnfOfStatement`, which is not a gap: it is `red_typed_to_whnf_whnf` of
  `Conversion/PCUICNoBlock.v`;
* (O2) `Whred1CumulSpecAtStatement`, that a strategy step is a conversion;
* `SpecTypedStatement`, which is `cumulSpec0_typing` of `PCUICCumulTyping.v`;
* `relevance_exclusive`, which is what makes `whred1` deterministic and hence
  the weak head normal form unique.

**Where the work is.** `conv_whnf_agree` is Property 1 for types that are not
already normal: reduce both sides, compose the three conversions and read the
assumption at the two normal forms. The composition is `cumul_Trans` alone, all
three conversions being at the SAME sort index, so no `Chain` appears and none
of the machinery of `Conversion/PCUICChainProdInj.v` is needed. This is the
only place the whnf restriction of Property 1 has to be crossed, and crossing
it costs exactly weak head normalisation plus (O2).

The rest is one induction over `lam_type` with one invariant, "the weak head
normal form of this term is a product", carried across each step by the
NO-CONFUSION half of Property 1 and failing at the endpoint because a sort is
already normal and is not a product. `whnf_unique` is what identifies the
normal form the induction hypothesis names with the one `WhnfOfStatement`
produces.

**Why this works where the general chain statements do not.** `lam_type` has a
rigid shape at its base and the invariant speaks of NORMAL FORMS rather than of
the chain's own terms, so nothing has to be said about an intermediate term
that is not normal. `chain_tProd_inj` and `chain_rigid_not_tProd` accumulate
relations along the chain instead, which is why they needed the route through
(O8) that `Conversion/PCUICChainProdInj.v` takes.

The table of `Conversion/PCUICOpenStatements.v` now records the residue as
proved and names what the proof costs.

---

## 182. `arity_reach_not_sort`, proved from injectivity, and without `telescope_chain_app`

Section 8 of `PCUICInjectivity.v` proves `arity_reach_not_sort` of
`PCUICRecordEta.v`, as `arity_reach_not_sort_of_inj`, and with it the three
consumers that file already derives from it:
`no_ctor_spine_type_at_sort_of_inj`, `no_constructor_at_sort_of_inj` (which is
(O4)'s `hConstr`) and `no_cofix_at_sort_of_inj`.

That was the other residue of `WhnfTypeShapeStatement`, and the larger one:
the constructor spine, the bare cofixpoint and the cofixpoint spine all reduce
to it, and five files assume it. With section 181 both residues are now
theorems, so `whnf_type_shape` rests on nothing this development has not
proved.

**Why section 181's invariant does not work here.** `lam_type` has no step
that looks under a binder; `arity_reach` does. Its `ar_app` moves from
`tProd na A B` to `B {0 := a}`, and "the weak head normal form is not a sort"
is FALSE across it, `tProd na A (tSort s)` being a counterexample. The
invariant has to say something about the codomain, so it has to be recursive.

**The invariant.** `arity_norm Σ Γ T`: the weak head normal form of `T` is an
applied inductive, or it is a product every instance of whose codomain is
again `arity_norm`. That is classification of normal forms for the one class
of types this family produces, written as an inductive rather than as a
recursive function because the recursion is on the derivation, not on the term.
Its three uses are one per `arity_reach` constructor:

* `ar_arity`: `arity_norm_telescope`, by induction on the LENGTH of the
  telescope rather than on the telescope, since a `tLetIn` binder zeta-reduces
  into a telescope that is substituted and so is not a sub-list of the
  original one;
* `ar_step`: `arity_norm_conv`, stability under conversion, which is where
  Property 1 is used, once per shape;
* `ar_app`: inversion of `arity_norm` at a `tProd`, which is `whnf_unique` and
  then the stored function applied to the argument.

**What it costs, and what it does not.** Beyond section 181's inputs, exactly
one more: the substitution congruence for the specification conversion at a
sort index, which moves `tca_Prod`'s codomain comparison under the
instantiation. That is `cumulSpec0_subst0_sort` of
`Conversion/PCUICAlgoConvSubst.v`, proved there, and it is why section 8 takes
`cumul_typing_gaps` where section 7 takes the weaker `SpecTypedStatement`: the
same record discharges both, through `cumulSpec0_typing`.

`telescope_chain_app` is NOT used. The route the tree already had,
`arity_reach_not_sort_of_telescope`, goes through it and through
`ind_arity_upto_not_sort`, and it has to: `ind_arity_upto` relates a term to a
SYNTACTIC telescope through a `Chain`, so surviving `ar_app` needs injectivity
of `tProd` ALONG a chain, which is `ind_arity_upto_tProd_inv`. `arity_norm`
relates nothing to anything syntactic and no chain appears in it, so one-step
injectivity, which is Property 1 itself, is enough. The chain machinery of
`Conversion/PCUICChainProdInj.v` is simply not on this path.

---

## 183. `telescope_chain_app`, proved from injectivity, without (O8) or (O3)

Section 9 of `PCUICInjectivity.v` proves `PCUICIndSpine.telescope_chain_app`,
as `telescope_chain_app_of_inj`, and through
`PCUICValidityFull.ind_params_of_telescope_chain` also `IndParamsStatement`,
as `ind_params_of_inj`. That is validity's residue: (G5), (G2a), the parameter
subslet of `cd_eta_record` and the eight files that used to assume
`ValidityProjStatement` all converge on it.

**What drops out.** The tree reaches `telescope_chain_app` already:
`PCUICTelescopeChain.telescope_chain_app_of` reduces it to `chain_tProd_inj`,
`chain_rigid_not_tProd` and `letin_sort_inv`, and
`Conversion/PCUICChainProdInj.v` proves the first two from `gaps`, `hO8Ty`
((O8) at a sort index), `hO3` and `hO3D` ((O3) at both checking layers),
`hSort` (`no_sort_at_sProp`) and `hRelExcl`. The route here costs `wfΣ`,
`relevance_exclusive`, `TypeCtorInjStatement`, (O2), `WhnfOfStatement`,
`cumul_typing_gaps` and `letin_sort_inv`. So **(O8), (O3) at both layers and
`no_sort_at_sProp` are not used**, and `WhnfOfStatement` is not a gap: it is
`red_typed_to_whnf_whnf` of `Conversion/PCUICNoBlock.v`.

**Why not go through `chain_tProd_inj`.** Its conclusion is a chain in the
EXTENDED context `Γ ,, vass na0 A0`. Accumulating it along the chain means
moving each step's codomain relation, which `tca_Prod` delivers in that step's
own `Γ ,, vass nk Ak`, into the fixed one. That is context conversion for
`cumulSpec0`, and this branch does not have it.

**What is done instead.** `telescope_chain_app`'s own conclusion is a chain in
`Γ`, to `B {0 := a}`. So the accumulation is done ALREADY SUBSTITUTED:
`chain_prod_inst` carries, along the chain, the weak head normal form of the
source as a product, the argument retyped at that product's domain, and a
chain between the two codomains INSTANTIATED at the argument. Each step's
codomain relation is then substituted in the very context it was produced in,
by the same `cumulSpec0_subst0_sort` section 182 uses, at the argument retyped
along that step's own domain comparison. No context ever moves. That is the
whole of the conversion content of the theorem.

**The other half mentions no conversion.** `telescope_walk` zeta-reduces the
telescope's leading `tLetIn` binders, by the same induction on the LENGTH as
`arity_norm_telescope` of section 182, and produces the `arity_spine` and the
weak head reduction sequence together. `whnf_unique` then identifies the
product it stops at with the one `chain_prod_inst` produces, and if it stops at
the rigid codomain instead, that contradicts the product by no-confusion.

**`letin_sort_inv` is still needed, and only here.** `arity_spine_def` carries
the let's body typed at a sort in the EXTENDED context, which is exactly what
that statement provides and what inversion of `type_LetIn` does not. Nothing
else in the section uses it.

---

## 184. `letin_sort_inv` is not needed after all, and `telescope_chain_app` no longer assumes it

`telescope_chain_app_of_inj` of `PCUICInjectivity.v` now takes six hypotheses
and `letin_sort_inv` is not among them: `wfΣ`, `relevance_exclusive`,
`TypeCtorInjStatement`, (O2), `WhnfOfStatement` and `cumul_typing_gaps`. With
section 183 that means validity's residue, and `IndParamsStatement` with it,
costs none of (O8), (O3) at either checking layer, `no_sort_at_sProp` or
`letin_sort_inv`.

**The standalone statement is NOT proved, and this is the honest reason.**
`letin_sort_inv` says that a `tLetIn` typed at a sort has its body typed at a
sort in the extended context. Inverting the typing gives the body typed at
some `A'` in `Γ ,, vdef na b A`, and a chain in `Γ` from `tLetIn na b A A'` to
a sort. Property 1 then says, exactly as in sections 181 and 182, that the
weak head normal form of `A' {0 := b}` in `Γ` is a sort. What is missing is
the step from there to `A'` in `Γ ,, vdef na b A`, and that step is not about
conversion at all: it is a substitution simulation for weak head reduction,
that a reduction in a let-extended context maps to one in the substituted
context and back. That is an induction over every rule of `whred1`, several of
which carry typing premises, and Property 1 contributes nothing to it. Trying
to route around it through a delta congruence for `cumulSpec0` in a
let-context runs into the same wall from the other side.

**What replaces it.** The statement is only ever used for the body of a
TELESCOPE, and there the sort can be read off the body's own SHAPE rather than
off its type. `telescope_sorted` is that: a telescope with at least one
ASSUMPTION is typed at a sort in any context where it is typed at all. The
outermost assumption hands `type_Prod` its own premises back, through
`typing_prod_type` and `prod_type_chain` of
`Conversion/PCUICWhnfTypeShape.v`, and every `tLetIn` above it is re-typed by
`type_LetIn` at the sort the induction returns, plus one `cumul_zeta` step to
turn `tLetIn na b A (tSort s)` into `tSort s`. No conversion theory beyond
that one rule, and no reduction at all.

The induction bottoms out at the outermost assumption and so never reaches the
codomain. That is why "at least one assumption" is exactly the right
hypothesis: the empty telescope, where the codomain could be an applied
inductive whose sorting is not readable from its shape, is vacuous. And it is
the right hypothesis for the client too, because `telescope_walk` builds an
`arity_spine` only in its right branch, which is reached precisely when the
telescope has an assumption; the branch now carries
`context_assumptions Δ <> 0` for `telescope_sorted` to consume, and the left
branch, where the telescope stops at its rigid codomain, needs nothing.

`letin_sort_inv` has no other consumer in the tree: `PCUICTelescopeChain.v`
and `Conversion/PCUICChainProdInj.v` use it only for the two packagings of
`telescope_chain_app` that this route replaces.

---

## 185. (O8) at types: what injectivity closes, and the three things it does not

`SpecImpliesAlgoTypeStatement` is **not** proved, and this entry says exactly
why, with the part that injectivity does close proved in section 10 of
`PCUICInjectivity.v`.

**What it reduces to.** Every algorithmic derivation is a `cc_red`, so the
statement reduces the type index and both sides to weak head normal form and
then has to produce a `conv_whnf` comparison of the two normal forms. Property
1 IS the head dispatch of that step: it says which of the four rules applies
and rules out the other twenty-odd. It supplies nothing else, and the four
branches need three different further things.

**Closed here: the `cd_Sort` branch.** Beyond the shape it needs only the
re-indexing bound `compare_sort Σ Cumul (Sort.super s') S`, which is
`sort_chain_leq` of `Conversion/PCUICWhnfTypeShape.v`, the statement that file
calls the whole of what `cd_Sort` costs (and what `cd_Prod` costs in
reflexivity, through `sort_of_product`). `sort_chain_leq_of_inj` proves it, by
the same chain propagation as sections 181 and 183 with one difference worth
naming: here the INJECTIVITY half of Property 1 does work, not just the
no-confusion half. No-confusion carries "the weak head normal form is a sort"
across each step; injectivity carries the `compare_sort` relation, and the
bound accumulates by transitivity. `cd_Sort_of_inj` then closes the branch
outright.

**Not closed, one obstruction per branch, and each is a property the reference
lists separately from Property 1:**

* `cd_Prod` needs the statement AT THE COMPONENTS. The recursion stays inside
  the statement, since domains and codomains are types compared at sorts, but
  it needs a TERMINATION MEASURE, and `Acc (cored Σ Γ)` of `PCUICSN.v` is not
  one. The components are subterms of the NORMAL FORMS, not of the subjects: a
  reduct is `cored`-smaller and a subterm is not, and the two do not combine
  lexicographically because taking a subterm changes the term the first
  component is about. The measure that works keeps the whole term fixed and
  descends a POSITION inside it, which is upstream's `R_aux` of
  `safechecker/PCUICSafeConversion.v` over `PCUICPosition.v`; neither file is
  on this branch. This is the reference's Property 11, deep normalisation,
  which is strictly stronger than `NormalizationIn`.
* `cd_Ind` needs (O8) for TERMS, so the restriction to types is not
  self-contained. The rule compares the two argument spines by `conv_spine` at
  the checking layer against the declared arity, and the arity's successive
  domains are arbitrary types, not sorts. `tca_Ind` delivers those comparisons
  at the specification, so closing the branch is (O8) at each of them.
* `cd_ne_type` needs COMPLETENESS OF NEUTRAL COMPARISON: the rule asks for
  `Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ M` and what Property 1 gives is
  `Σ ;;; Γ ⊢ t ≤S[Conv] u : tSort S`. That is the reference's Property 7
  (Property 9 at positive types), which it proves separately and observes its
  logical relation does not give directly at negative types.

So the shape of the remaining debt matches the reference exactly: its
Propositions about conversion checkers assume injectivity of type constructors
AND deep normalisation AND the neutral completeness properties, and this
development is missing the same three.

---

## 186. A cleanup pass: the shape of a chain, four more statements, and one that is false

Sections 181 to 185 each ran the same argument by hand: propagate a weak head
normal SHAPE along a chain of `Cumul` steps, using the no-confusion half of
Property 1 at each step. Section 11 of `PCUICInjectivity.v` does it once.

`shape_of` reads the four shapes off a term's head as a VALUE (`shSort`,
`shProd`, `shInd`, `shNe`), so agreement composes by transitivity of equality
instead of by a sixteen case analysis; `agree_shape` is Property 1's
no-confusion half as one equation and `chain_shape` is then three lines.

**Three more statements proved.**

* `no_type_former_at_prod` of `Conversion/PCUICNoBlock.v`, one of that file's
  five progress residues. A sort and a product both have a SORT for a type up
  to a chain, by `sort_typing_chain` and `prod_type_chain`, and a chain out of
  a sort does not reach a product.
* `ind_arity_upto_not_sort` of `Conversion/PCUICTypeShape.v`, at once from
  section 182: `ind_arity_upto` lands inside `arity_reach` with no hypothesis
  at all, since each step of its chain is an `ar_step`. (The other half of
  that pair, `ind_arity_upto_tProd_inv`, does not follow: its conclusion is an
  `ind_arity_upto` and `arity_reach` is the larger family.)
* `no_sort_at_sProp` of `Conversion/PCUICSortRelevance.v`, which is
  `sort_not_irrelevant` and the `hSort` of five files. As in section 185 this
  is the INJECTIVITY half of Property 1 doing the work, not the no-confusion
  half: the chain from `tSort (Sort.super s)` that `sort_typing_chain` reads
  off the derivation accumulates a `compare_sort Σ Cumul`, and `Sort.super s`
  is a `sType`, which `leq_sort` puts below no `sProp`.

**And a statement that is FALSE as written.** `no_junk_at_ind` of
`Conversion/PCUICNoBlock.v` is guarded by `ind_junk t`, which reads the HEAD of
`t`. So it holds of `tApp (tLambda na A b) a`, and a beta redex at an inductive
type is perfectly well typed in any environment that declares an inductive.
The statement is refutable by the same redex that refutes
`PCUICIndSpine.arity_spine_chain_app` in `PCUICPiInjectivity.v`.

The repair is one premise, `whnf Σ Γ t`, and section 6's `beta_redex_not_whnf`
is exactly why it is the right one. Nothing is lost: `Conversion/PCUICNoBlock.v`
applies the statement at four shapes only and proves a lemma for each
(`ind_junk_tSort`, `ind_junk_tProd`, `ind_junk_tLambda` at a BARE lambda,
`ind_junk_tInd`), and all four are weak head normal forms. Three of the four
are now proved, as `no_tSort_at_ind`, `no_tProd_at_ind` and
`no_tLambda_at_ind`. The fourth, an applied inductive at an inductive type, is
not: its type is the declared arity instantiated, a telescope over a SORT, and
ruling out an inductive application there is section 182's argument at the
other codomain, `arity_norm` with `an_ind` replaced by "the normal form is a
sort". That is a copy of section 182 and is left undone rather than
duplicated.

**Running total.** What Property 1, with (O2), `WhnfOfStatement`,
`relevance_exclusive` and `cumul_typing_gaps`, now discharges:
`WhnfTypeShapeStatement`, `no_prod_chain_to_sort`, `no_lambda_at_sort`,
`arity_reach_not_sort` (hence `no_ctor_spine_type_at_sort`, (O4)'s `hConstr`
and `no_cofix_at_sort`), `telescope_chain_app` and `IndParamsStatement`,
`sort_chain_leq`, `no_type_former_at_prod`, `ind_arity_upto_not_sort` and
`no_sort_at_sProp`. `letin_sort_inv` is no longer needed by anything on this
route.

---

## 187. The fourth shape of `no_junk_at_ind`, and the invariant parameterised

The last shape `Conversion/PCUICNoBlock.v` applies `no_junk_at_ind` to, an
applied INDUCTIVE at an inductive type, is now proved as `no_tInd_at_ind`, and
with it the repaired statement `no_junk_at_whnf_ind` is proved outright.

**Section 8's invariant is parameterised rather than copied.** Section 186
said the fourth shape was "section 182's argument at a sort codomain, a copy of
section 182, left undone rather than duplicated". It is not a copy now:
`arity_norm` becomes `tele_norm P`, the weak head normal form satisfies `P` or
is a product every instance of whose codomain is again `tele_norm P`. All the
generic argument asks of `P` is three things, and they are proved once per
instance:

* `P C` implies `C` is a weak head normal form;
* `P` survives a substitution (this is what the telescope base case needs, at
  the zeta step into a substituted telescope);
* Property 1 carries `P` across an agreement, which is no-confusion read at
  that shape.

The two instances are the two `rigid_concl` shapes: `ind_concl` (section 8a,
for `arity_reach_not_sort`) and `sort_concl` (section 8b, for this). The
generic lemmas `tele_norm_inv`, `tele_norm_step`, `tele_norm_telescope`,
`tele_norm_whnf` and `tele_norm_conv` are stated once. The telescope base case
came out cleaner for it: where the old proof pushed the substitution into the
inductive spine by hand with `subst_mkApps`, the generic one hands it to
`hPsubst`.

**The fourth shape.** `ind_spine_type` is `ctor_spine_type` of
`Conversion/PCUICTypeShape.v` at the other head: the closure of the declared
arities under the two moves `type_App` and `type_Cumul` make. Its inversion,
`typing_ind_spine_type`, is `typing_ctor_spine_type` line for line, with
`ind_clash` for `ctor_clash`. `PCUICIndSpine.ind_type_arity` says the declared
arity instantiated is a telescope over a SORT, so `tele_norm sort_concl` is the
invariant, and a term whose weak head normal form is a sort or a product is not
an applied inductive.

**The repair, discharged.** `whnf_ind_junk_shape` says a weak head normal form
whose head is one of the four IS one of the four: the neutral case is excluded
because all four heads are `whnf_former`s, and the constructor spine,
cofixpoint spine and primitive cases by their own heads. With the four lemmas
that gives `no_junk_at_whnf_ind`, which is `no_junk_at_ind` with the one
premise that repairs it.

---

## 188. `ind_arity_upto_tProd_inv`, and a correction to section 186

Section 186 said of the pair `ind_arity_upto_not_sort` and
`ind_arity_upto_tProd_inv` that the second "does not follow". That is true of
the route it was talking about and misleading as it stood. Both are now proved,
as `ind_arity_upto_not_sort_of_inj` and `ind_arity_upto_tProd_inv_of_inj`, and
with them `no_ctor_spine_type_at_sort_of_pair`: the route
`Conversion/PCUICTypeShape.v` takes to (O4)'s `hConstr` is closed as well as
the `arity_reach` route section 182 takes.

**Why the second does not follow from `arity_reach`.** `ind_arity_upto` relates
its subject to a SYNTACTIC telescope through a chain; `arity_reach` is the
closure of the same telescopes under one more move, `ar_app`. So the inclusion
runs one way only, `ind_arity_upto` into `arity_reach`, and a conclusion
phrased as an `ind_arity_upto` cannot be read back off an `arity_reach`. That
asymmetry is precisely why `PCUICRecordEta.v` replaced the pair by the single
`arity_reach_not_sort` in the first place.

**Where it comes from instead: section 183.** Getting from a chain that ends at
a product to a chain that ends at the product INSTANTIATED is exactly
`telescope_chain_app`, read at the inductive `rigid_concl`; and that the type
the spine lands at is again a telescope over the SAME inductive is
`PCUICIndSpine.arity_spine_ind_concl`. `PCUICRecordEta.v` already assembles the
two, as `ind_arity_upto_tProd_inv_of_telescope`, so supplying section 183's
theorem is all there is to do. Two lines.

The moral is the same one section 183 recorded: `telescope_chain_app` is the
statement all of these are instances of, at one codomain or another, and once
it is proved the instances cost nothing.

---

## 189. `ind_telescope_chain_ind`, the third member of the family

`PCUICConstructSpine.ind_telescope_chain_ind` is proved, as
`ind_telescope_chain_ind_of_inj`. With sections 183 and 188 all three members
of the family are now theorems: `telescope_chain_app`,
`ind_arity_upto_tProd_inv` and this one.

**It does not go through `telescope_chain_app`,** and that is the interesting
part. The other two are about INSTANTIATING a product, which is what that
statement provides. This one is about reading the two ends of a chain, so it is
section 186's shape propagation refusing to forget its payload. The three
things it asks for come from three different places:

* the ASSUMPTION COUNT from `chain_shape`: a telescope with an assumption has a
  PRODUCT for a weak head normal form, and the chain's other end is an
  inductive application, so the shapes would disagree;
* the inductive's NAME from `tca_Ind`, which shares it between the two sides by
  construction, so propagating it along the chain is one `etransitivity`;
* the argument list's LENGTH from `conv_spine_length`, the spines of `tca_Ind`
  being walked together against the declared arity.

`ind_telescope_whnf` is the syntactic half and mentions no typing and no
conversion at all: the weak head normal form of a telescope over an inductive
spine is that spine substituted when the telescope has no assumption, and a
product when it has one. It is the same induction on the LENGTH of the
telescope as `tele_norm_telescope_n` and `telescope_walk`, for the same reason:
a `tLetIn` binder zeta-reduces into a substituted telescope.

**What it does not give, and could not.** Nothing here asks the two universe
INSTANCES to agree. `cumul_Ind` compares them positionwise at `Conv` and does
not make them equal, so no propagation along a chain can produce an equality of
instances. That is exactly the restriction `ind_telescope_chain_ind` records in
asking for the name and the length and nothing else, and it is the same reason
`tca_Ind` of Property 1 carries `cmp_universe_instance` rather than an
equation.

---

## 190. `chain_rigid_not_tProd` and `chain_tProd_inj`, and a correction to section 183

Both are proved, as `chain_rigid_not_tProd_of_inj` and `chain_tProd_inj_of_inj`.
`Conversion/PCUICChainProdInj.v` proves them from (O8) at a sort index, (O3) at
both checking layers, `no_sort_at_sProp` and `cumul_typing_gaps`; from Property
1 they cost none of the first three, and `no_sort_at_sProp` is itself section
186.

The first is two lines of `chain_shape`: a sort and an applied inductive are
weak head normal forms whose shapes are not `shProd`.

**The correction.** Section 183 said of `chain_tProd_inj` that accumulating it
"is context conversion for `cumulSpec0`, a lemma this branch does not have".
The branch DOES have it:
`Typing/PCUICContextConversionTyp.context_cumulativity_cumulSpec0`, over `wfΣ`
alone. What I had actually run into was a different obstruction, and the
correction is worth stating precisely because the repair follows from it.

The move cannot be made in ONE jump. The conclusion is a chain in the fixed
`Γ ,, vass na0 A0` while `tca_Prod` delivers each step's codomain relation in
that step's own `Γ ,, vass nk Ak`, and what relates `A0` to `Ak` is a CHAIN,
not a single conversion, which is precisely what `cumul_ctx` would need.

But between CONSECUTIVE steps the domains ARE related by a single conversion:
`tca_Prod`'s own. So the induction carries, as part of its invariant, the
FUNCTION that moves a judgement from the current extended context back to the
fixed one, and extends it by one context conversion at each step. A chain of
contexts is walked one declaration at a time, which is the same move `Chain`
itself makes on types and for the same reason: nothing composes at unrelated
indices, but everything composes step by step.

Section 183's route is untouched by this. It still needs no context move at
all, because `telescope_chain_app`'s conclusion is a chain in `Γ` and the
accumulation there is done already substituted. `chain_tProd_inj` remains not
the way in to that theorem; it is now a theorem in its own right.

---

## 191. A comment pass: eleven files whose headers had gone stale

Sections 180 to 190 proved a dozen statements that the rest of the tree still
describes as open, and several of those descriptions had become false rather
than merely out of date. This pass corrects them in place. No code changed;
all eleven files were rebuilt.

**Corrected because they were FALSE.**

* `PCUICRecordEta.v`: "What is NOT done: `arity_reach_not_sort` is not proved,
  and this file does not claim it is within reach." It is proved. The
  paragraph's analysis of WHY it looked out of reach, that it needs an
  inversion of `cumulSpec0` at a right-hand side `tSort S` against which
  `cumul_Sym`, `cumul_Trans` and every reduction rule can fire, is kept,
  because it is exactly right about what was needed: the injectivity
  assumption IS that inversion, restricted to two weak head NORMAL forms, and
  the restriction is what makes it assumable.
* `PCUICTelescopeChain.v`: "It does not prove `telescope_chain_app`; it says
  what proving it costs. The route now open is ... (O8) ... (O3)". That route
  is no longer the only one, and the one now taken uses none of the three
  facts that file reduces the statement to.
* `Conversion/PCUICTypeShape.v`, twice: "Neither is proved here" about
  `hConstr`/`hRelUniq` (the first is now proved) and about the pair
  `ind_arity_upto_not_sort`/`ind_arity_upto_tProd_inv` (both are).
* `Conversion/PCUICWhnfTypeShape.v`: "the only residue this file adds is the
  LAMBDA one", which is now proved along with every other residue that file
  names.
* `Conversion/PCUICSortRelevance.v`: "Not proved here", of
  `sort_not_irrelevant`, which is now proved.
* `Conversion/PCUICNoBlock.v`: the bullet on the two ill typed shapes, where
  the first is now proved and the second is FALSE as stated, with the
  one-premise repair proved instead.
* `PCUICIndSpine.v`: "the residue of the whole file is
  `telescope_chain_app`", now proved.
* `Conversion/PCUICChainProdInj.v`: "the whole of validity's residue now sits
  behind `letin_sort_inv` and the hypotheses of this section", which it no
  longer does.

**Annotated, not corrected.** `Conversion/PCUICAlgoConvComplete.v`'s four
`Context` hypotheses `hArityReach`, `hProdChain`, `hSortChain` and `hSort` are
all proved now; they stay hypotheses there because `PCUICInjectivity.v` is
downstream, and each carries a note saying where its proof is.
`PCUICConstructSpine.v` gains a second proof reference for
`ind_telescope_chain_ind`.

**And one header rewritten rather than annotated.** `PCUICPiInjectivity.v`'s
subject is closed by the injectivity assumption, but its analysis is not
obsolete: it is what says why the assumption has to be shaped the way it is.
Sections 5 to 8 of that file are the one-step inversion Property 1 packages;
its section 2 beta redex is exactly what the `whnf` premises exclude; and its
section 8, that "is syntactically a `tProd`" is false on both sides of a single
step, is why the assumption speaks of weak head NORMAL forms and not of the
subjects. The header now says so.

---

## Current state of affairs, 2026-09-14

The entry below, dated 2026-09-10, says that everything is blocked on one
cluster: "**inversion** (injectivity of the type constructors), **validity**,
and **uniqueness of types**". Two of those three have moved.

**Inversion is now assumed, once, and named.** `PCUICInjectivity.v` states
`TypeCtorInjStatement`: two weak head normal TYPES related at a sort index
agree on their head, in one of the four ways `WhnfTypeShapeStatement` allows.
That is Property 1 of Meven Lennon-Bertrand's "What Does It Take to Certify a
Conversion Checker?" (FSCD 2025), transported to a typed and oriented
conversion and to general inductive types. Sections 180 to 190 record the
transport and what follows from it.

**Validity's residue is closed.** `telescope_chain_app` is proved, and through
`PCUICValidityFull.ind_params_of_telescope_chain` so is `IndParamsStatement`,
which the 2026-09-09 inventory calls "validity's ONE remaining residue"
(`vgp`, `vg_ind_params`). It costs neither (O8) nor (O3) nor `letin_sort_inv`.

**Uniqueness of types is untouched.** `hRelUniq` / `RelSortUniqueStatement` is
where it was.

### What rests on the one assumption

Twelve named statements, all in `PCUICInjectivity.v`, over Property 1 together
with (O2), `WhnfOfStatement` (not a gap: it is `red_typed_to_whnf_whnf` of
`Conversion/PCUICNoBlock.v`), `relevance_exclusive` and `cumul_typing_gaps`:

`WhnfTypeShapeStatement`; `no_prod_chain_to_sort` and `no_lambda_at_sort`;
`arity_reach_not_sort`, hence `no_ctor_spine_type_at_sort`, (O4)'s `hConstr`
and `no_cofix_at_sort`; `telescope_chain_app` and `IndParamsStatement`;
`ind_arity_upto_not_sort` and `ind_arity_upto_tProd_inv`;
`ind_telescope_chain_ind`; `chain_rigid_not_tProd` and `chain_tProd_inj`;
`sort_chain_leq`; `no_sort_at_sProp`; `no_type_former_at_prod`; and the
REPAIR of `no_junk_at_ind`, which is false as stated.

`letin_sort_inv` is needed by none of this.

### Where the frontier is now

**(O8), and it is not reachable from Property 1.** Section 185 says why, and
the shape of what is missing matches the reference exactly: Property 1 is the
head DISPATCH of the `conv_whnf` step, and the three branches it dispatches to
need three further things, each of which that paper lists separately from
Property 1.

1. The **recursion** at `cd_Prod`, which is not structural: the components
   are subterms of the NORMAL FORMS, not of the subjects. **A correction to
   section 185 here.** That section says the measure for it cannot be built
   from `Acc (cored Σ Γ)` and that upstream's position order is needed. That
   is wrong, and this tree already had the right measure written down: the
   note on `AlgoReflStatement` in `Conversion/PCUICOpenStatements.v` gives it,
   for the same recursion, as the lexicographic pair

       (the ordinal height of `Acc (cored Σ Γ) t`,  size t)

   which works because normalising takes at least one `whred1` step, hence a
   `red1` step, hence strictly decreases the first component, while passing to
   a strict subterm leaves it no larger (`red1` is a congruence, so a
   reduction out of the subterm lifts to one out of the whole of the same
   length) and strictly decreases the second. So this branch does not want a
   measure. It wants the recursion built over that measure, which is the same
   recursion `AlgoReflStatement` stands for, and which that note says is
   blocked on INVERSION OF TYPING at a weak head normal form rather than on
   termination.
2. **(O8) for TERMS** at `cd_Ind`'s argument spine, so the restriction to
   types is not self-contained.
3. **Completeness of neutral comparison** at `cd_ne_type`, the reference's
   Property 7.

**And the `gaps` circularity of section 179**, which is unchanged: every
result above takes `cumul_typing_gaps`, and `cumulSpec0_typing` is what all of
them use it for.

---

## Appendix: inventory of open hypotheses, 2026-09-14

This is the 2026-09-09 inventory below with the deltas of sections 180 to 191
applied, entry by entry. **Entries not named here are unchanged and were not
re-audited**; the 2026-09-09 list remains the baseline and should be read
first.

### Restated but proved, so not debt

Unchanged, and one addition: `hWhnfOf` was already on it, and everything
`PCUICInjectivity.v` proves belongs on it too, from the point of view of the
files that still take those statements as a `Context`. They do so only because
that file is downstream of all of them.

### A. The root set

Seven entries, now six.

- `vgp`, called there "validity's ONE remaining residue": **CLOSED**. It is
  `IndParamsStatement`, proved as `ind_params_of_inj` through
  `telescope_chain_app`.
- `hbeta` and `hCtorParams`, `gaps`, `hNeTypeEq`, `hCoFixReindex`, `hRelExcl`:
  unchanged. `hRelExcl` is now also an input to everything Property 1 proves,
  so it is used in more places than before, not fewer.

### B. What (O5) adds

- `hProd` (`no_type_former_at_prod`): **CLOSED**.
- `hInd` (`no_junk_at_ind`): **FALSE AS STATED**. Its guard reads the HEAD of
  its subject, so it holds of a beta redex, which is well typed at an
  inductive type. The repair is one premise, `whnf Σ Γ t`, and the repaired
  statement is proved. The four shapes `Conversion/PCUICNoBlock.v` applies it
  at are all weak head normal forms, so nothing downstream is lost, but the
  statement itself should be amended where it stands.
- `hSort` (`no_sort_at_sProp`): **CLOSED**.
- `hCase`, `hProj`, `hFix`: unchanged, and they are the canonicity-flavoured
  residue, not inversion.
- `hO8Ty`: unchanged, and it is now the frontier; see the state of affairs
  above for the three things it needs beside Property 1.
- `hProjTy`, `hConstSym`, `hCaseTy`, `hCaseCtx`, `hCoFixSymReindex`:
  unchanged.

### C. What transitivity at the whnf layer adds

Unchanged. The ten alignment statements and `hCaseTrans`, the one hypothesis
that still assumes what is being proved, are where they were.

### D. What (O8) adds

- `WhnfTypeShapeStatement`: **CLOSED**. It was listed as "discharged down to
  one residue of its own, the lambda one"; that residue,
  `no_prod_chain_to_sort`, is proved, and the statement is also proved
  directly as the reflexive instance of Property 1.
- `NeutralAtProdStatement`, "blocked on a measure": unchanged, and NOT the
  same obstruction as the `cd_Prod` recursion above. Its natural measure, per
  the note beside it, is the number of products in a normal form of the TYPE,
  which this development cannot speak of; the `cd_Prod` recursion has a
  measure and wants inversion of typing instead.
- `ConvWhnfTransStatement`, `ConvCheckSubstLetStatement`,
  `ConstBodyInstanceStatement`, `EtaRecordConverseStatement`,
  `NeutralIndTypeStatement`, `ProjIrrelevantStatement`,
  `ProjTypeRedStatement`, `ProjStepStatement`: unchanged.

### Not in the 2026-09-09 list, and new

`TypeCtorInjStatement` of `PCUICInjectivity.v`, which is where the debt of
everything marked CLOSED above now sits. It is assumed by nothing in the
development: the theorems that use it are conditional theorems in that file,
and their consumers still take the old statements as `Context`s. Moving the
consumers over to it is the next bookkeeping step, and it is a `Require`
ordering question, not a mathematical one.

---

## Current state of affairs, 2026-09-10

This supersedes both summaries below, which are kept for the record. Everything
here was checked against the tree rather than carried forward.

**TLDR.** The specification is finished and sound: 29 rules mirroring their
typing counterparts, an induction principle for `cumulSpec0`, and
`cumulSpec0_typing` closing 58 of 58 half-obligations under one record of named
gaps, now down to EIGHT fields, of which (G5) rests on the parameter subslet
alone. Validity costs nothing at all: all three of its own cases are theorems. Validity is down to ONE open fact. On the
algorithmic side ten of the fifteen open statements are proved, transitivity
needs no confluence, the eta recursion turned out not to need a logical
relation either, and completeness (O8) stands at 23 of its 29 cases. Every open
assumption is now stated once, in `Conversion/PCUICOpenStatements.v`, with a
table of statement, kind and consumers. Both builds exit 0; there is no `admit`
and no `Admitted` in the conversion development at all, and no axiom beyond the
two guard axioms and Rocq's primitives.

### Two corrections to the direction, both from the owner

These changed the shape of the system and both were the same mistake twice: a
rule justified by what it made easy rather than by the reference, which was not
saving work but hiding it.

- **`cd_Refl` is gone** (sections 86, 87). A generic reflexivity rule is absent
  from `Conversion.agda` and destroys syntax-directedness, since it is guarded
  by nothing and so overlaps every other rule. Reflexivity is now a THEOREM
  resting on the normalization assumption. It was hiding reflexivity at a
  neutral of function type, which no other rule derives. `cd_PI` stays, and the
  owner confirmed it corresponds to `_⊢_~_↑%_^_`; the line is that a rule may
  overlap others when a decidable condition on the TYPE says when it applies.
- **`cumul_Ind` and `cumul_Construct` are bare** (sections 88, 89). Their
  argument spines existed only for cumulative inductive types, which are out of
  the specification, so they now mirror `type_Ind` and `type_Construct`. Two
  gap fields fell out, both of them previously unreachable. The algorithmic
  rules keep spines, now tied by `conv_spine` rather than by an untied `All3`.

### What was found, as opposed to built

- **Transitivity needs no confluence** (section 63). `cc_red` is the only rule
  of the checking layer, so two composable derivations reduce the same type and
  the same middle term to weak head normal form, and `whnf_unique` makes those
  equal.
- **A real gap in the rules** (section 65), repaired in section 79: two
  cofixpoints were related by nothing, since a cofixpoint is a weak head normal
  form that never steps and is not neutral.
- **The eta recursion does NOT need a logical relation** (section 90). This
  retracts sections 74, 77 and 78. The measure is the accessibility height
  under `cored` paired with the size, which needs no canonical normal form; the
  earlier claim reached for the wrong measure, and, worse, let the reference's
  architecture stand for ours, when the reference builds a logical relation in
  order to PROVE normalization and this branch ASSUMES it.
- **The spine hypotheses cannot be imported** (section 67), because
  `PCUICSpine.v` and `PCUICInversion.v` are dead files here. One of them,
  `vg_proj_type`, has since been reconstructed outright (section 82).
- **Seven statements of the refutable shape have been caught**, one of them
  before it was written down (sections 47, 56, 58, 81, 83, 84).

### Where to look

The authoritative list of what is still open is the table at the head of
`Conversion/PCUICOpenStatements.v`: every statement, its kind (RESTATEMENT,
REDUCTION, PLACEHOLDER or REFUTED) and its consumers. The appendix below gives
the argument that the assumptions are not circular, which the table does not
carry. Sections 86 to 91 are the current work.

## Appendix: the dependency map, and whether anything is circular

Written because the record had grown to the point where it was no longer
possible to see, by reading it, whether the parked hypotheses form a cycle.
Since section 91 the authoritative, maintained version of this is the table at
the head of `Conversion/PCUICOpenStatements.v`, which lists every statement,
its kind and its consumers; what follows is the argument, which that table does
not carry.
This is the answer, checked against the tree rather than remembered. It is
accurate at the commit that introduces it; two changes were in flight when it
was written, so refresh it after they land.

### 1. Circularity INSIDE the proofs is impossible, and this is not an opinion

Every result in `pcuic/theories` is a closed Rocq term. A `Context` hypothesis
inside a section is not an axiom: when the section closes it becomes an
ordinary lambda-bound argument of every theorem that used it, so a theorem
carrying hypotheses is a CONDITIONAL theorem and nothing more. Two consequences:

- Rocq's file dependency graph is a DAG, enforced at compile time. A file
  cannot use a result from a file that comes after it. So no two theorems can
  be proved from each other.
- The only things that could hide a cycle are axioms and `Admitted`. The whole
  of `pcuic/theories/Conversion` has NEITHER. In the rest of the tree there are
  exactly two axioms, `guard_checking` and `guard_checking_correct`, both about
  the guard condition and both inherited from upstream, and two `Admitted`, in
  `PCUICConsistency.v` and `PCUICCanonicity.v`, both pre-existing upstream files
  that nothing in the conversion development depends on.

So the question is not whether the PROOFS are circular. They cannot be.

### 2. The question that does make sense: circularity of DISCHARGE

The real risk is different, and it is what the record has been calling a
placeholder. A hypothesis `X` assumed while proving `Y` is vicious if
discharging `X` would need `Y`. Rocq cannot see this, because both are
conditional theorems and both compile. It has to be tracked by hand, which is
what this map is for.

### 3. The assumption graph, and it is ACYCLIC

**This section was WRONG in its first version, and the error is instructive.**
It claimed, in bold and twice, that `PCUICAlgoConvComplete.v` requires
`PCUICAlgoConvSym.v`, and rested the acyclicity argument on that. It does not,
and never did. The claim came from grepping the file's first ninety lines for
file names, which matches COMMENTS as readily as `Require` lines: the same
mistake this appendix warns against elsewhere. The authority is `coqdep`, whose
output is `.Makefile.rocq.d`, and it says:

- `PCUICAlgoConvSym.v` requires `AlgoConv`, `Ctx`, `Props`, `Rename`, `SymFix`
  and `Type`;
- `PCUICAlgoConvComplete.v` requires `AlgoConv`, `Props`, `Rename`, `Type`,
  `NoBlock`, `WhnfTypeShape` and `Eta`;
- so **`Sym` and `Complete` are INDEPENDENT**: neither requires the other.

That is stronger than what was claimed, and still gives what was wanted. The
edges, read off the `Context` declarations at the commit that records this:

```
  assembly (O1, O2, O3, O4, O10)  <-  vgp, hbeta, hCtorParams, hCtorSpine,
                                      gaps, hNeTypeEq (O14), hRelExcl,
                                      hConstructReindex, hCoFixReindex
  O4    <-  gaps, hSort, hArityReach, O3, hConstructReindex, hCoFixReindex,
            hProjIndices
  Eta   <-  O2, O1, hProd, validity, O3, hSort, hShape, hNeTypeEqA, gaps,
            hRelUniq, hArityReach, the two reindexings, hProjIndices
  O8    <-  the same set as Eta, plus hRefl
  O5    <-  O1, hProd, gaps, O3, hSort, validity, hRelUniq, hArityReach,
            the two reindexings, hProjIndices, hCoFixSymReindex, hO8Ty,
            hProjTy, hConstSym, hCaseTy, hCaseCtx, the two spine swaps, hRefl
  Trans <-  gaps, O3, and ten alignment statements
```

**O8 does not assume O5, and O5 does not assume O8**, so there is no cycle.

### 4. The ONE latent cycle, and where it would appear

`O5 <- hO8Ty`, and `hO8Ty` is (O8) restricted to two types compared at a sort.
So if (O8)'s `cumul_Sym` case (goal 2) were ever closed by invoking (O5), the
two would become mutually dependent. **That is why goal 2 is open**, and it is
the only place where closing a case would create a cycle. Section 77 traces
`hO8Ty`'s real content to congruence of the ALGORITHMIC relation under
substitution, which neither implies nor is implied by (O8); restating it that
way makes the latent cycle disappear rather than routing around it.

Nothing else is close. `hRefl` is shared by (O5) and (O8) but is a LEAF in
both. A second near miss was caught during the eta proof and is worth
recording: the plan for it called for `refl_at_tRel`, which is proved IN
`PCUICAlgoConvComplete.v` FROM `NeutralAtProdStatement`, so using it there
would have closed a circle. It was caught by looking at who proves what, not at
the statements, which is the argument for keeping this map at all.

### 5. How to read a hypothesis: three kinds, and only one is debt

- **RESTATEMENT.** Proved in another file, restated as a hypothesis because the
  build order runs the wrong way or to avoid inheriting a whole context. Not
  debt. These are `hO3A`/`hO3D` (O3), `hO4` (O4), `hSR` (O1), `hO2` (O2),
  `hWhnfOf` (`whnf_of`), `hSpecTyped` (`cumulSpec0_typing`), `hValid`
  (validity), and `vg_case_spine` (`case_predicate_spine_subst`). Counting
  these as open is what made earlier estimates of the remaining work too
  pessimistic.
- **REDUCTION.** Genuinely open, and strictly smaller than what it serves.
  Everything else, and each one carries on the spot the refutation that was
  tried against it. This is the honest debt.
- **PLACEHOLDER.** Its conclusion IS the served goal restricted to a case, so
  it does not reduce anything. There are exactly two, both labelled as such
  where they stand: `hCaseTrans` (section 75) and `CaseNeutralStatement`
  (section 83). They are the reason `cumul_Case` is recorded as reduced rather
  than closed and the reason transitivity's account says what it says.

**A SECOND latent cycle, found in section 128 and CLOSED in section 129.**
Eight files of `Conversion/` took `hProjSort : ValidityProjStatement`, which was
discharged only from `IndParamsStatement`, which is `telescope_chain_app`, so
any discharge of `telescope_chain_app` through (O8), (O5), transitivity or the
algorithmic substitution congruence closed a loop, and section 8 of
`PCUICPiInjectivity.v` names (O8) as the resolution. `ValidityProjStatement` is
a theorem now, `PCUICRecordEta.validity_proj_of_telescopes`, so no file assumes
it and the loop is gone. What to watch: it returns at one remove if
`ctor_param_telescope` or `record_proj_telescope`, which that theorem runs on
and which are leaves today, is ever proved through the parameter subslet.

`hRefl` deserves a note. Its statement coincides with (O8)'s goal 3, so by the
letter of the rule above it looks like a placeholder. It is classified as a
reduction instead, for two reasons: goal 3 is a base case with no premises, so
no induction hypothesis is being discarded, and eleven OTHER cases go through
it, so it is doing work far beyond its own. Three of its branches are proved.

### 6. What to check when this changes

When a case is closed or a hypothesis added, the two questions are: does the
new hypothesis appear anywhere upstream of the theorem it serves, and is its
conclusion the served goal restricted to a case. The first is answered by the
build order plus the `Context` lists above. The second has to be read.


## Appendix: inventory of open hypotheses, 2026-09-09

A raw count of `Context` lines across `pcuic/theories` overstates the debt
badly, because the same hypothesis is threaded through many files and because
several files restate, as a `Context`, something that is PROVED elsewhere and
merely inconvenient to import. What follows is the curated list, grouped by
what depends on it. It was read off the tree, not carried forward.

### Restated but proved, so not debt

These appear as `Context` in some file and are proved in another:
`hO2` (O2), `hO3A` and `hO3D` (O3), `hO4` (O4), `hSR` (O1), `hWhnfOf`
(`whnf_of`), `hSpecTyped` (`cumulSpec0_typing`), `hValid` (validity),
`case_predicate_spine_subst` (`PCUICCasePredicate.v`). `hO6` used to be on this
list and is now discharged in place. Counting these as open was what made an
earlier estimate of the remaining work too pessimistic.

### A. The root set, which O1, O2, O3, O4 and O10 rest on

`Conversion/PCUICConvAssembly.v` is written to expose exactly this, and it has
seven entries:

- `vgp`, validity's ONE remaining residue, `vg_ind_params` (section 82;
  `vg_proj_type` is now proved outright, and section 67 says why these must be
  reconstructed rather than imported);
- `hbeta` and `hCtorParams`, (O2)'s two non-validity gaps;
- `gaps`, the `cumul_typing_gaps` record, twelve fields of which one is
  redundant (section 76);
- `hNeTypeEq`, which is (O14);
- `hCoFixReindex`, new with the cofixpoint repair (section 79);
- `hRelExcl`, relevance exclusivity.

### B. What (O5) adds

Beyond the root set: the five progress residues `hProd`, `hInd`, `hCase`,
`hProj`, `hFix` of `Conversion/PCUICNoBlock.v`; `hSort`
(`no_sort_at_sProp`); `hO8Ty`, whose real content section 77 traces to the algorithmic substitution
congruence; `hProjTy`, `hConstSym`, `hCaseTy`, `hCaseCtx`; and
`hCoFixSymReindex`.

### C. What transitivity at the whnf layer adds

Eight alignment statements, `hProdTrans`, `hArgsAlign`, `hConstructMid`,
`hCoFixMid`, `hEtaProjsMove`, `hNeEtaRecord`, `hAppArg`, `hMfixSortAlign` and
`hMfixBodyAlign`, plus `hCaseTrans`, which is the only hypothesis in the
development that still assumes what is being proved (section 75).

### D. What (O8) adds

Five statements, each stated where it is used and each carrying the refutation
tried against it:

- `ConvWhnfTransStatement`, discharged by `conv_whnf_trans`;
- `WhnfTypeShapeStatement`, discharged by `whnf_type_shape` down to one residue
  of its own, the lambda one (sections 68 and 79);
- `NeutralAtProdStatement`, the eta recursion, blocked on a measure (section
  74);
- `ConvCheckSubstLetStatement`, the substitution congruence at a `vdef` binder
  (section 70);
- `ConstBodyInstanceStatement`, congruence under universe instance
  substitution (section 74);
- `EtaRecordConverseStatement`, the converse of (O10) (section 80);
- from `cumul_Proj` (section 83): `NeutralIndTypeStatement`, whose naive form
  is refutable; `ProjIrrelevantStatement`, about the declaration only;
  `ProjTypeRedStatement`; and `ProjStepStatement`;
- from `cumul_Case` (section 83): `CaseStepStatement` and `CaseMixedStatement`,
  the latter confined to proof irrelevance and record eta, plus
  `CaseNeutralStatement`, which is a PLACEHOLDER for that goal's neutral
  branch rather than a reduction of it, and is counted as such.

### How to read this

The list is longer than it was, and that is the point of the exercise rather
than a regress: every entry is a statement someone can read, argue with and
attack, and every one added since section 58 is stated over the derivations it
serves so that no variable is quantified in a conclusion alone. Seven statements
of the other kind have been refuted (sections 47, 56, 58, 81, 83, 84), which is
what the convention exists to prevent.


## Current state of affairs, 2026-09-08

**TLDR.** Steps 1 to 4 of the plan are done. The specification is sound, its 29
rules mirror their typing counterparts, and there is an induction principle for
`cumulSpec0` where there was none; none of that existed at the start, and both
milestone lemmas were false. **43 of 58** half-obligations are proved.
Renaming, instantiation, substitution, context conversion, weakening,
closedness and the universe-instance congruence are all restored, none of them
admitting anything. The 15 that remain need validity, `wf_sort` from typing,
spine lemmas, inversion and subject reduction. On the algorithmic side there is
now a deterministic weak head reduction with uniqueness of normal forms, which
discharges one of O4's two obstructions without confluence, together with
termination and progress for that strategy. Build green, PCUIC and
SafeChecker.

### Proved

| | |
|---|---|
| `Conversion_implies_typing`, `Cumulativity_implies_typing` | 41 of 58, 17 admits, each naming its missing lemma |
| `cumulSpec0_is_open` | all 29 rules |
| `weakening_env` for typing | with the seven `on_declared_*` corollaries |
| `typing_rename`, `cumulSpec0_rename` | `cumul_iota_irrel` parked |
| `weakening_typing`, `weakening_cumulSpec0`, `shift_typing` | |
| `type_inst`, `cumulSpec0_inst`, `substitution`, `substitution0`, `substitution_let`, `substitution_cumulSpec0` | `cumul_iota_irrel` parked |
| `context_cumulativity_typing`, `context_cumulativity_cumulSpec0` | nothing parked |
| `typecheck_closed` and the closedness family | |

Twelve rules are complete on both sides: `cumul_Trans`, `cumul_Sym`,
`cumul_Refl`, `cumul_Cumul`, `cumul_Sort`, `cumul_Prod`, `cumul_Fix`,
`cumul_CoFix`, `cumul_PI`, both eta rules, and `cumul_rel`.

### What steps 1 to 4 actually gave

| step | result | count |
|---|---|---|
| 1, renaming | the critical path, everything else rests on it | 37 |
| 2, weakening | `cumul_rel` right; also `shift_typing`, which unblocked `subslet_well_subst` early | 38 |
| 3, instantiation and substitution | `cumul_beta` and `cumul_zeta` right | 40 |
| 4, context conversion | `cumul_Prod` right only, against a predicted four | 41 |

Step 4 came in at the bottom of its range, and the useful output was
correcting three admit comments that were wrong. `cumul_Lambda` right needs
**validity alone**, not the `tProd` congruence previously blamed, since
`cumul_Prod` supplies that once the codomain has a sort. `cumul_LetIn` right
needs validity **and** `wf_sort`; the congruence does exist, through
`cumul_LetIn` and `cumul_zeta`. `cumul_Case` right needs a spine lemma
relating the two `inst_case_predicate_context`s, retyping of the scrutinee,
and validity.

### Infrastructure

Three induction principles for `cumulSpec0`, registered and audited 29 of 29
against negative tests, plus `typing_cumulSpec0_ind`, the simultaneous
principle over `typing` and `cumulSpec0`. That one is needed because
`type_Cumul` stores a conversion derivation and most conversion rules store
typing derivations; upstream avoided this through the untyped `ws_cumul_pb`
bridge, which is not available here as it stands. It has three helper families
and now supplies
well-formedness of `Γ ,,, fix_context mfix` in the fixpoint cases, which saved
82 lines per client from step 3 onward.

### Parked and deferred

`cumul_iota_irrel` is parked by team decision, pending the shape of the rule.
It appears as two isolated admitted lemmas, `cumul_iota_irrel_rename` and
`cumul_iota_irrel_inst`, so the theorems that use them stay `Qed`. Context
conversion did not need to park it, since that client keeps terms fixed.
`make_projections_length` is proved twice, in `PCUICOnFreeVarsSpec` and in
`PCUICRenameConv`, since the latter must not depend on the former.

### On factorisation, decided

Renaming, instantiation and context conversion each pay for per-extension
transport and for commutation lemmas identifying a mapped context extension.
An abstract substitution algebra would remove that, and has been **declined**:
the sigma calculus already serves that purpose. The measured cost of writing
step 3 plainly was about 400 lines, of which some 250 is a line-for-line image
of the renaming proof. Recorded because the estimate given at the time was 150
and was wrong by a factor of nearly three, not to reopen the decision.

### What most needs your eye

1. **`make_projections`**, sections 7 and 8. Three defects in one small
   encoding. Each fix is justified individually; whether the device is right
   at all is the question.
2. **The let-free restriction on `cumul_iota_irrel`**, the one place a
   provably-sound reading was chosen over a guess at intent.
3. **The fourth conjunct of `usubst`**, section 9, a change to a definition
   rather than to a rule.
4. **`red_iota_irrel`** in `PCUICReduction.v`, which disagrees with
   `cumul_iota_irrel` about irrelevant iota.
5. The judgement call in section 1 and the `cumul_Const` alternative in
   section 4.

### Next, and a correction to earlier entries

**Earlier notes in this file and in commit `3c65b097` claimed the
`cumulAlgo_gen` to `cumulSpec` bridge could not be rebuilt**, because
`cumul_PI`, the eta rules and `cumul_iota_irrel` are not generated by untyped
reduction combined with `eq_term_upto_univ`. That reasoning assumed
`compare_term` stays as it is, and is **withdrawn**.

The intended route, from Nicolas, is to **extend `compare_term` so that it
handles the eta rules and proof irrelevance**, and then show `cumulAlgo_gen`
coincides with `cumulSpec`. Reduction keeps only the genuine reduction rules,
while eta and proof irrelevance become part of the structural comparison,
which therefore has to become type-directed. This is the decomposition
`logrel-mltt` uses, realised inside MetaRocq's existing architecture rather
than by building a logical relation.

A consequence is that confluence is needed only for the reduction part, so the
strong normalization assumption in `PCUICSN.v` becomes usable: it gives
well-foundedness of `red1` on well-typed terms, and Newman's lemma turns that
plus local confluence into confluence, avoiding the parallel reduction and
`rho` machinery. Note `typed-equality.md` still describes the older
confluence-of-typed-reduction plan and is out of date on this point.

Useful facts already established for a type-directed comparison, proved in
Rocq: `mkApps t (l ++ [u]) <> tSort s`, so `cumul_Case`, `cumul_iota_rel` and
`cumul_iota_irrel` can never conclude at a sort; `Sort.super s <> Sort.sProp`;
and `relevance_of_sort s = Irrelevant` exactly when `s = Sort.sProp`.

---

## Where the algorithmic conversion stands

**Superseded by the 2026-09-09 summary above, and kept for the record.** It was
written when O4 was still being assembled. Several of its claims have since
been overtaken: O4 and O5 are proved, O8 is at 21 of its 29 cases, and its
statement that everything is blocked on inversion, validity and uniqueness of
types is no longer the whole picture, since the deterministic strategy turned
out to replace confluence for transitivity (section 63) and for moving
derivations along reductions (section 72). What follows is the note as written.

Sections 10, 13, 14, 15, 17, 18, 19 and 20 are all on the road to **O8,
completeness of algorithmic conversion**. This is where that road now is.

**The decision has been taken: route B, a deterministic weak head reduction
rather than confluence of `red1`.** The reason given was that upstream's
`safechecker/PCUICSafeReduce.v` is not on this branch and will have to be built
regardless, so the weak head machine is work the project needs anyway. Sections
19 and 20 are that work.

**Done.** The four judgements exist (`Conversion/PCUICAlgoConv.v`, admit-free).
O6 and O13 are proved. O3 (soundness) is proved modulo two named lemmas. The
two rules that refuted O4, O5 and O12 are repaired. And **uniqueness of weak
head normal forms is proved**, which was the second of O4's two obstructions.

**All of O4's named ingredients are now proved**: injectivity of Pi and of
applied inductive types (section 22), the neutral case (section 23), and O12
(section 25). What is left of O4 is the mutual induction that assembles them.
O5 and O8 are downstream of it. The price of the `cd_ne` change is that O3 is
now conditional on O14, principality of the inferred type of a neutral.

**What everything else is blocked on** is one cluster, and it is the same three
things in every file: **inversion** (injectivity of the type constructors),
**validity**, and **uniqueness of types**. Concretely:

- `whred1_cumulSpec` (O2) needs inversion on `tLambda`, validity, and
  uniqueness of types, one each for `wh_beta`, `wh_zeta` and `wh_fix`;
- O4's `cd_eta_fun` needs injectivity of Pi;
- 12 of the 15 remaining half-obligations of `PCUICCumulTyping.v` need
  inversion onto a spine or validity;
- `record_eta_spine`, the other lemma O3 rests on, needs the spine machinery
  (`PCUICSpine.v`, not on this branch).

So the next question is not which route to take but **where to attack that
cluster**, and the honest answer is that it wants the same conversation the
route question did.

**The machine is built** (sections 19, 20, 21): determinism, uniqueness of
normal forms, termination, progress, and the two together. What is left of it
is one canonicity statement plus the relevance premises, see section 21.

**What would finish the machine:**

1. **Canonicity for normal forms**: a well typed weak head normal form whose
   type is an inductive application is a constructor application or neutral.
   That kills three of the four leaves of `whblocked`.
2. **The relevance premises**, which Nicolas is revising in `cumul_fix` (see
   the OPEN entry above). That is the fourth leaf, and it is the same premise
   that makes `wh_fix` the third obstacle in `whred1_cumulSpec`. Fixing the
   rule may close both at once.

Neither is needed for O4, which is now down to injectivity of Pi alone.

**Other things not gated on any of this:**

- `cumul_Prim` and `type_Prim`, if the primitive rules are wanted back
  (section 16 says what that costs).
- The three remaining half-obligations of `PCUICCumulTyping.v` that need only
  the substitution congruence for typed conversion.
