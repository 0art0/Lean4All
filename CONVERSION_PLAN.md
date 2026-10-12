# Weak head conversion, and what to do about substitution

Two items from the "closer to Rocq or Lean" list need design before code:
conversion builds full normal forms, and every reduction step copies a term.
This is the analysis. Nothing here is implemented yet; the branch holds the
document so the work can be split.

Everything below was read in this tree. Upstream MetaRocq's reducer and
conversion are in this repository's own history, deleted by `80081469`
("start minimal spec"), so `git show 80081469^:safechecker/theories/…` is the
primary source for what upstream does, not recollection.

## 1. Where the cost is today

`isconv_term` is three layers.

- `isconv_term_view` tries `eq_dec t u`
  (`PCUICSafeConversionView.v`, `isconv_term_view`).
- `isconv_view_at budget` runs a view loop,
  `Fixpoint … {struct budget}`, over `conversion_viewc`.
- Whatever the view cannot place falls to `isconv_term`, and that one is
  `isconv_normalized left right (normalize …) (normalize …)` with
  `compare_normalizations = normal_form_eqb` on the two results
  (`PCUICSafeConversion.v`). It builds FULL normal forms of both sides.

The view has five cases (`PCUICSafeConversionView.v`, `conversion_view`):

| view | fires when |
| --- | --- |
| `ViewReflexive` | `t = u` syntactically |
| `ViewProof` | the TYPE's sort is `sSProp`, so proof irrelevance applies |
| `ViewReduceLeft` / `ViewReduceRight` | one shallow head step on either side |
| `ViewSort` | both sides are sorts |
| `ViewDeep` | everything else, which means full normalization |

What is missing from that table is **congruence**. There is no view for two
terms with the same head, so `P x` against `P y` is not decomposed into
`P ≡ P` and `x ≡ y`: it goes to `ViewDeep`. That is the concrete reason the
`SProp` irrelevance example needed the normalizer even though `ViewProof`
exists. `ViewProof` is type-directed and correct, but it can only fire on the
pair the loop is currently looking at, and nothing ever makes the argument of
an application be that pair.

So the first thing to fix is not weak head reduction. It is that the loop
cannot descend.

## 2. What upstream does

`PCUICSafeReduce.v` at `80081469^`, 2115 lines. `_reduce_stack Γ t π h reduce`
is a zipper: a term and a stack of frames (`App_l a :: π`, `Fix_app …`), with
`red_viewc t π` dispatching on both. The cases are the kernel's:

- `red_view_App f a π := rec reduce f (App_l a :: π)`, so an application pushes
  and descends into the head;
- beta is `rec reduce (subst10 a t) args`, zeta is `subst10 b c`, delta unfolds
  the constant body with `subst_instance`;
- a fix unfolds only after reducing its recursive argument and finding a
  constructor (`construct_viewc`), which is the demand-driven part;
- `RedFlags` switch each rule off.

It stops at weak head normal form and never builds a normal form.

`PCUICSafeConversion.v`, 6236 lines, is a state machine:
`Inductive state := Reduction | Term | Args | Fallback` with `stateR`, and
`_isconv` dispatching to `_isconv_red`, `_isconv_prog`, `_isconv_args`,
`_isconv_fallback`. `prog_view` enumerates like-headed pairs (App/App,
Const/Const, Lambda/Lambda, Prod/Prod, Case/Case, Proj/Proj, …) and
everything else drops to `Fallback`. `isconv_full` is `Fix_F` over `R Γ`, where
`R_aux` is a five-fold `dlexprod` on the left zipped term ordered by `cored`,
then the left stack position, then the right term, then its position, then the
state. The `cored` component is well founded by the normalization assumption.

Two details worth copying and one worth not copying:

- `isconv_full`'s accessibility goes through `Acc_intro_generator … 1000`,
  for exactly the reason `PartialFixpoint.v` in this tree now does the same:
  without a transparent prefix, in-kernel reduction stops on the opaque
  accessibility proof. The convergence is a good sign.
- the `Args` state compares a spine pointwise, which is the shape this tree
  already wants (`cumul_spine_inst_*`).
- upstream substitutes EAGERLY, in every reduction rule. It is usable anyway.
  That is the strongest available evidence that eager substitution is not what
  makes a checker slow; building normal forms is.

What does not transfer: upstream's conversion is untyped. It carries
`welltyped` side conditions, not types. This tree's conversion is typed,
`isconv_term ht hu hA` concluding `cumulSpec0 typing Σ Γ Conv t u A`, and its
three distinctive rules are all type-directed: proof irrelevance needs the
type's sort, function eta needs a product type, record eta needs a record type.
The snapshot of upstream in this history has no view for any of the three. So
the skeleton transfers and the views do not: they have to be MetaLean's own,
and they need the type threaded through the machine.

## 3. Item one: a conversion that descends

### What is already in place

- Steps with certificates: `shallow_head_step` and `shallow_step_sound`.
- Weak head normal forms with certificates: the normalizer record already
  carries `normalize_annotated_head : forall Γ A, ∥ ∑ s, typing Σ Γ A (tSort s) ∥
  -> ∑ u, ∥ whred Σ Γ A u * whnf Σ Γ u ∥` (`PCUICSafeConversion.v`), used today
  only by annotation recovery.
- Every certificate the loop would need is already a constructor of the spec
  (`pcuic/theories/PCUICCumulativitySpec.v`): congruence as `cumul_App`,
  `cumul_Lambda`, `cumul_Prod`, `cumul_LetIn`, `cumul_Case`, `cumul_Proj`,
  `cumul_Fix`, `cumul_CoFix`, `cumul_Ind`, `cumul_Construct`, `cumul_Const`,
  `cumul_Sort`; reduction as `cumul_beta`, `cumul_zeta`, `cumul_rel`,
  `cumul_delta`, `cumul_iota_rel`, `cumul_iota_irrel`, `cumul_fix`,
  `cumul_cofix_proj`, `cumul_proj`; the Lean rules as `cumul_PI`,
  `cumul_η_fun`, `cumul_η_record`; and the plumbing as `cumul_Trans`,
  `cumul_Sym`, `cumul_Refl`, `cumul_Cumul`, `cumul_spine_inst_*`.
- A recursion measure: `isconv_view_at` is already structural on `budget`.

That last point removes upstream's hardest piece. Congruence recursion also
decreases the budget, so the machine stays a `Fixpoint` on fuel and needs no
well founded order, no `cored`, no five-fold lexicographic product. The
unbounded wrapper already exists in the partial normalization layer
(`FuelSearch.v`, `PartialFixpoint.v`): a bounded loop plus a doubling search.

### Milestones

**M1, congruence views. DONE for applications** (`ViewApp`, with its
preparers and certificate in `PCUICConversionCongruence.v`). A like-headed
pair recurses on its components at their own types and returns the matching
`cumul_*` certificate. The annotated syntax is what makes this possible:
`cumul_App` takes `na na' t t' u u' A A' B B' sA sA' sB sB'`, and those
annotations are on the node, so the component types do not have to be
re-derived; they are only RETARGETED, since the right node's domain and
codomain are sorted at the right node's own annotations
(`app_right_domain` moves a sort, `app_right_codomain` moves a binder).

The application is the node that mattered, because it is the one a stuck head
accumulates. The other like-headed pairs still fall to `ViewDeep`:
`tProd`/`tLetIn` (their congruences exist and would be the same shape),
`tCase`/`tProj`/`tFix`/`tCoFix`, and the saturated `tInd`/`tConstruct`/`tConst`
nodes, whose congruences compare a context instantiation rather than
components. The `SProp` case needs no congruence at all: the recursion
delivers each argument pair to `ViewProof` at its own type.

**M2, the two etas. DONE** (`ViewEta`, `ViewRecord`, `ViewProjLeft`,
`ViewProjRight`).

The function case needed no syntactic condition on the two sides at all: at a
product type the view expands BOTH sides and compares the expansions, so two
lambdas are covered too (their expansions beta reduce to their bodies, which is
the abstraction congruence, so no `cumul_Lambda` view is needed).

The record case came in three pieces, and the first was the one the plan
expected: a projection of a constructor had to become a reduction the view can
take. It could NOT go into the shallow step relation, for a reason worth
recording: a `shallow_step` stores `elementary_reduction`, which for this rule
is the projected argument's typing at the redex's type, and that is a `Type`,
so the squashed `wf Σ` the checker holds cannot produce it, and the step
relation is built before that hypothesis is in scope at all. So the view stores
the decidable syntax and the loop builds the certificate under the squash,
where `computation_step_sound` gives the reduct's typing and the conversion
together, with no residual premise for the caller to discharge. The
consequence is that only a redex at the TOP of a side is recognized; one under
a spine would have to go through the step record.

Then `ViewRecord`, keyed on the type's inductive being a declared record, so a
record with no fields is covered: the walk over its projections is empty and
the two expansions are the same constructor node.

Last, the two expansions are `tConstruct` nodes, which the plan read as needing
a constructor congruence. It does not: `cumul_ctx_inst_of_All2` builds the
telescope walk out of the LEFT list's `ctx_inst` and a pairwise comparison, and
`record_eta_instantiation` supplies that walk, so the fields' comparisons are
all `cumul_Construct` needs. The two expansions share the parameters and the
instance, which the rule fixes to the type's, so the parameters compare by
reflexivity.

The view asks for a constructor on one side. Two STUCK record values convert
exactly when their fields do, which is what one deep check on the pair
decides, so expanding them would spend one deep check per field where one for
the pair would do. Against a constructor the expansion pays: the other side's
projections meet the constructor's fields by iota, which is what the new
reduction is for.

One case is declined rather than wrong: a field whose two instantiated types
differ, which happens exactly when the field's type depends on the scrutinee.
There the two sides' types are related by the EARLIER fields' conversions, and
the walk does not carry that relation, so the view hands the pair to the deep
checker. Fields with independent types, and the first field of any record, are
unaffected. Lifting the restriction means a two-sided version of
`projection_prefix_conv_subslet2`, which relates the prefixes of two
scrutinees' projections instead of one scrutinee's at two instances.

**M3, a spine machine.** Replace "take one shallow step, rebuild the node" by
a zipper over the annotated syntax, so that reducing under a spine does not
rebuild annotations once per step. This is where `PCUICAnnotatedSpine` and
`app_spine_tel` belong, together with the rule that a spine's annotations are
computed from the telescope rather than stored twice. Keep fuel as the measure.

**M4, shrink the fallback.** Once M1 to M3 are in, `ViewDeep` should be
reachable only when the heads genuinely differ and a delta or iota step is
needed, which is the one place a normal form is still a reasonable answer.

### What M1 and M2 cost, as built

Both views answer, with an ARBITRARY normalizer, pairs that previously reached
the deep checker; the two examples in `PCUICSafeConversionViewTests.v`
(`application_congruence_skips_normalization`, budget 1, and
`function_eta_skips_normalization`, budget 2) hold by `reflexivity`, which is
the proof that no normal form was built.

Three things decided themselves while writing it:

- A view NEVER has to refute a conversion. A component that fails to convert
  does not refute the node, since the two sides may still meet after a
  reduction, so every failing branch falls back to `isconv_term`. That is what
  removes the inversion obligation from M1: no completeness proof is touched,
  and the fallback's own completeness still covers the pairs the views decline.
- The decidable half of the annotation comparison belongs in the view, not in
  the certificate: `congruence_view` settles the binder annotation, the two
  sort comparisons and the well formedness of the four sorts, and hands them to
  `cumul_App` as data. The sort decisions read the ambient constraints, which
  is why the congruence test has to fix a concrete environment while the eta
  test does not.
- The existing `{struct budget}` recursion is enough. None of upstream's
  `cored`/`dlexprod` well founded machinery is needed, because a declined node
  costs budget rather than requiring a measure to decrease.

### What each milestone has to prove

Soundness is mechanical: each view returns an existing spec rule. The work is
completeness, the statement that the view loses no answers, and it will touch
the files that case on conversion answers (`TemplateElaborationCompleteness.v`
and the per-node completeness files). Budget M1 by the number of views, not by
the number of lines: each view is a small lemma plus a case in the existing
induction.

## 4. Item two: eager substitution

Today every beta, zeta and delta step copies a term, and because the fallback
normalizes, the copies are made over the whole term rather than the part the
comparison would have looked at. The second factor is the one that hurts, and
M1 to M3 remove it without touching substitution at all.

Three options, to be chosen with measurements rather than now:

- **(a) keep eager substitution.** Upstream does, and it is usable. After M3
  the number of substitutions is proportional to the steps the comparison
  actually demands.
- **(b) add sharing.** Hash-consing with a physical-equality fast path, and a
  weak head normal form memo keyed on the pair being reduced. No change to the
  syntax or the spec, and it is the cheapest multiplier once the algorithm is
  demand-driven. Note that "cache" in this tree already means a stored
  annotation (`PCUICCacheArguments.v`), so a memo table needs a different word.
- **(c) closures inside the evaluator.** What Rocq's kernel does with
  `CClosure` and explicit substitutions. This is the only option that touches
  the standing rule against a substitution algebra, and it would touch it only
  inside the evaluator, leaving the syntax and `cumulSpec0` alone. It should be
  recorded as a decision if and only if measurements after M3 demand it.

I have not inspected Lean's kernel, so I am not claiming what it does here.

## 5. Measure before writing code

Numbers 1 and 2 are now taken, on the build with the three views
(`res_budget` is the budget `isconv_term_view` is called with, so 0 makes
every pair fall straight to "normalize both sides and compare"; the examples
are the quoted environments of `TemplateEtaSPropTests.v`, checked by
`vm_compute`, and all eight answer `true`):

| example | `res_budget := 100` | `res_budget := 0` |
| --- | --- | --- |
| function eta | 0.097 s | 4.50 s |
| record eta | 0.003 s | 1.78 s |
| `SProp` transport | 0.003 s | 0.663 s |
| proof index positivity | 0.119 s | 1.50 s |

Taken on Rocq 9.4+alpha in the `rocq-dev` switch. The same comparison on the
previous `rocq-dev` gave the same figures to within two percent, so the ratio
is the checker's, not the toolchain's.

One row IS attributable to a single change. Before record eta and the
projection's iota, with the same toolchain and the same budget, the record
example took 0.079 s; with them it takes 0.003 s. That is the difference
between reaching the deep checker once and not reaching it at all, and it is
the same 0.003 s the `SProp` example costs, which is what a pair that never
leaves the view loop looks like.

So the view loop is worth one to two orders of magnitude on every example
measured, and the normalizer is what the examples were paying for. Two
cautions about reading this as the value of M1 and M2:

- it is the value of the WHOLE loop, reduction views included, not of the
  congruence and eta views alone. Isolating those needs a clean build of the
  pre-M1 view, which has not been made; the pre-M1 worktree's artifacts are
  older than its sources, so measuring against them would not be attributable.
- what IS attributable to the new views is in the tests rather than in a
  timing: three examples in `PCUICSafeConversionViewTests.v` answer by
  `reflexivity` against an ARBITRARY normalizer, which no normalizing path
  can do.

Number 3 is still open: how often `ViewDeep` is reached. Make it return an
error in a scratch copy and see which tests fail. That is the list the
remaining congruences have to shorten.

## 6. Risks

- Annotation repair has no upstream analogue: every step must produce the
  annotations the next node expects, and a view that compares two nodes has to
  compare whole annotations rather than erase them.
- A typed spine comparison is quadratic if the type is re-derived per argument.
  `cumul_spine_inst_*` is the intended shape and should be used as such.
- M1 can regress completeness proofs that currently rely on the fallback being
  the only path. Expect to touch them in the same change.
