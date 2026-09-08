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

## Current state of affairs, 2026-09-07

**TLDR.** Steps 1 to 4 of the plan are done. The specification is sound, its 29
rules mirror their typing counterparts, and there is an induction principle for
`cumulSpec0` where there was none; none of that existed at the start, and both
milestone lemmas were false. **41 of 58** half-obligations are proved.
Renaming, instantiation, substitution, context conversion, weakening and
closedness are all restored, none of them admitting anything. The 17 that
remain need validity, `wf_sort` from typing, spine lemmas, inversion and
subject reduction, which is step 5 and wants a conversation first. Build green,
53 files.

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
