# Weak head conversion, and what to do about substitution

This document records the design and implementation history of the conversion
view. Congruence and eta views are implemented. The complete deep normal form
checker remains the fallback for cases the view declines.

Everything below was read in this tree. Upstream MetaRocq's reducer and
conversion are in this repository's own history, deleted by `80081469`
("start minimal spec"), so `git show 80081469^:safechecker/theories/…` is the
primary source for what upstream does, not recollection.

## 1. Where the cost is today

`isconv_term` is three layers.

- `isconv_term_view` tries `eq_dec t u`
  (`PCUICSafeConversionView.v`, `isconv_term_view`).
- `isconv_view_at budget` delegates to a well-founded view loop over
  `conversion_viewc`; the numeric argument is ignored.
- Whatever the view cannot place falls to `isconv_term`, and that one is
  `isconv_normalized left right (normalize …) (normalize …)` with
  `compare_normalizations = normal_form_eqb` on the two results
  (`PCUICSafeConversion.v`). It builds FULL normal forms of both sides.

The initial view had five cases (`PCUICSafeConversionView.v`,
`conversion_view`):

| view | fires when |
| --- | --- |
| `ViewReflexive` | `t = u` syntactically |
| `ViewProof` | the TYPE's sort is `sSProp`, so proof irrelevance applies |
| `ViewReduceLeft` / `ViewReduceRight` | one shallow head step on either side |
| `ViewSort` | both sides are sorts |
| `ViewDeep` | everything else, which means full normalization |

The table describes the starting point before the congruence work below.
Without congruence, `P x` against `P y` was not decomposed into
`P ≡ P` and `x ≡ y`: it went to `ViewDeep`. That was the concrete reason the
`SProp` irrelevance example needed the normalizer even though `ViewProof`
exists. `ViewProof` is type-directed and correct, but it can only fire on the
pair the loop is looking at, and no view then made the argument of an
application be that pair.

Congruence views now make that descent possible.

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
- A recursion measure: the public driver uses retained normalization premises
  for connected congruence and eta views. Its structural fallback uses the
  maximum syntax size of the exposed pair.

The view driver no longer consumes a recursive budget. `PCUICPosition.v`
gives positions for this fork's
annotated nodes and proves accessibility of valid subterm positions.
`PCUICComparisonOrder.v` supplies the positional lexicographic order.
`PCUICCertifiedComparisonOrder.v` proves an unconditional order on retained
normalization certificates: every recursive premise is smaller, and descent
through several wrappers remains smaller. Contracting a head step and
rebuilding its residual certificate also decreases the measure. The two
comparison sides use a lexicographic order, while their contexts, types and
transported typings may change. Function eta bodies and record eta walks are selected premises of
their parent certificates. `DeepNormalizationIn` supplies accessible starting
certificates for a well-typed comparison, and the module exposes a recursion
principle without a fuel parameter.

The public driver normalizes heads at every comparison using accessibility
from deep normalization, checking reflexivity after each contraction. Retained
certificates now govern application and projection congruence, product
components, inductive and nonrecord constructor arguments, case parameters,
indices, scrutinees, returns and branch bodies, fixpoint and cofixpoint blocks,
recursive application components, function eta bodies and record eta fields. Requests retain their original left source while head
reduction changes the visible syntax. Each edge must select a smaller residual
from every certificate representing its parent; obtaining a fresh normalization
witness for the child is not a decrease proof. The evaluator uses this relation
through accessibility, keeping the certificates themselves in proof arguments.

Case branch descent retains the constructor index and predicate through the
branch walk. Motive beta and zeta reductions expose the assigned type by
dropping the consumed part of its retained type-reduction certificate. The
remaining certificate records its original universe sort; typing uniqueness
aligns its relevance with the requested sort. Relevant stuck cases and empty
SProp eliminations have computational head views. Irrelevant singleton cases
whose head status needs a comparison of type forms use complete deep comparison.

Recursive blocks now retain both their definition walk and application spine.
The spine's function prefixes are traversed structurally; each annotation and
argument comparison selects a retained premise. At the bare head, declared
types are compared before bodies, using the existing block conversion rules and
typing's guard hypotheses. Function eta exposes recursive heads until their
result type permits the opaque head comparison.

The structural fallback still handles unsupported type heads and other views
whose child requests have not been connected to retained premises. It descends
when the exposed child's maximum syntax size decreases and otherwise invokes
complete deep comparison. There is no numeric recursion limit. In particular,
let congruence can inspect a definition that zeta normalization omits.

### Milestones

**M1, congruence views. DONE for applications, products and the two saturated
nodes** (`ViewApp`, `ViewProd`, `ViewInd`, `ViewConstruct`, with their
preparers and certificates in `PCUICConversionCongruence.v`). A like-headed
pair recurses on its components at their own types and returns the matching
`cumul_*` certificate. The annotated syntax is what makes this possible:
`cumul_App` takes `na na' t t' u u' A A' B B' sA sA' sB sB'`, and those
annotations are on the node, so the component types do not have to be
re-derived; they are only RETARGETED, since the right node's domain and
codomain are sorted at the right node's own annotations
(`app_right_domain` moves a sort, `app_right_codomain` moves a binder).

The application was the node a stuck head accumulates; the product is the pair
a checker meets most often; and the saturated inductive is the one the
`ViewDeep` measurement named, so those three are in. A saturated node is a
different shape of congruence from the others: its arguments are walked along
the declared telescope, each comparison at the type the telescope gives it, so
it needed a two sided walk (`isconv_args`) and one new brick, below.

`tConstruct` came in behind `tInd` for the price of its data and certificate
alone, since the walk is generic in the telescope: `cumul_Construct` differs
from `cumul_Ind` only in walking the constructor's telescope and concluding at
`cstr_node_type`. It also let the record eta gate be sharpened from "a
constructor on a side" to "a constructor on EXACTLY one side": two constructor
nodes need no expansion, since the congruence compares their fields directly
instead of comparing projections that then have to iota reduce.

`tCase` is in, in the shape where the two nodes agree on the predicate and on
every branch and differ only in the SCRUTINEE: the pair a checker meets when
one match is applied to two convertible terms. That shape needs no walk, since
the predicate's and the branches' comparisons are reflexivity and there is one
recursive call. `case_comparison_step` is what discharges the rule's hard
premise, the RIGHT node read at the LEFT node's result type, which a dependent
motive makes depend on the predicate, the indices and the scrutinee at once;
it takes its premises whether they come from reflexivity or from walks, so the
general shape is an extension rather than a rewrite. Three things the rule's
own design hands the checker: `case_side_conditions` carries
`p.(pindices) = indices` and `p.(psort) = ps`, so the node's annotations are
used and the inversion's existentials are never computed; the predicate's
return and each branch's body are typed in the DECLARED contexts while
`cumul_predicate` and `cumul_branch` want the INSTANTIATED ones, which
`case_predicate_context_eq` and `case_branch_context_eq` bridge; and the three
stored parts are compared with the boolean `eqb`, since a predicate and a
branch each carry a context.

The step relation also descends into a match's scrutinee now, which is what
exposes its iota. Unlike the projection's iota that one fits the step record:
`dn_step_case` inherits its premise from the step it carries, and its side
conditions are a lookup and a relevance. It is not free, though:
`PCUICCacheAbsence.v` proves that a shallow step introduces no occurrence of a
kernel name by case analysis on `shallow_head_step`, so a new case there is a
new goal to prove.

`tProj` walks its stored parameters along the declared parameter context and
compares the scrutinees, and the walk's own result is what retypes the right
scrutinee, since the two sit at types differing in those parameters. `tConst`
is the one congruence whose instances are compared MODULO the constraints
rather than decided syntactically, since syntactically equal instances make
the two terms equal and reflexivity settles them: what it adds is the pair the
constraints identify, which was delta unfolded before. `tFix` and `tCoFix`
share everything but the guard and the well formedness of a block, which each
side's own typing supplies because neither travels along a conversion; they
take the shape where the two blocks agree on every field but the BODIES, which
is what makes the block's context the same on both sides.

The walk over a saturated node's arguments is now TWO SIDED, and that removed
machinery rather than adding it. Its state is the declared telescope together
with the prefix already consumed and the two substitutions built from the two
argument lists, related by `conv_subslet2`; each side's head type is read off
its OWN substitution, so the two tails stay where they are and only the right
endpoint's head is moved, by `typing_subst_congr_list2` along the relation the
earlier comparisons built. Each step extends that relation with its own
comparison, which is exactly what `conv_subslet2_ass` takes, and a let
contributes its body on each side while consuming no argument.

What it replaced was the one sided walk, which declined any step whose two
arguments left DIFFERENT telescope tails, that is, exactly a dependent
argument. It and the `sorted_telescope` inductive written for it are gone: the
two sided walk reads each declaration's sorting out of the telescope's
`wf_local` directly. `tInd`, `tConstruct` and `tProj` all go through it.

Two mechanical facts the code records, since both cost a debugging cycle:
splitting a substituted telescope at its head is a LEMMA and not a reduction,
so the walk moves its inputs across it and moves its RESULT back behind `Qed`
(a transport in the view's own term would hide the option's constructor and
stall the loop); the same holds for the empty substitution at the start.

One pattern recurs in all of them and is worth stating once: whatever the view
decides is carried as a PREMISE and never rewritten with inside the view,
because the proof of a decided equality does not compute and a dependent
rewrite on it blocks the loop. The fixpoint walk shows the sharpest form of
this: the two blocks' agreement is carried as an equality of their field
LISTS, not as a pairwise relation, because a pairwise relation would have to
be matched on to walk it.

`tCase` descends through its scrutinee and its branch BODIES. The branches
needed no context move, for a reason that is a fact about the rule rather than
about the checker: a branch's type reads its context and the predicate and not
its body, so with the predicate equal and the contexts equal the two sides'
branch contexts and types are the same term. What remains of `tCase` is the
differing PREDICATE, which is the dependent half: the two predicate contexts
are built from the nodes' own parameters, so they have to be related by the
parameters' comparisons. The bricks for it are in place, and name each other:
`alpha_predicate_ctx_cc_names` consumes exactly a `conv_subslet2` over the
parameters, which the two sided walk now produces, and the right node's return
is then moved across that relation and retargeted to the left's sort.

### The differing predicate, and the theorem it was missing

This shape was blocked, and on a theorem rather than on plumbing, so it is
worth keeping the statement of what was missing.

`cumul_branch` compares two branch bodies in the LEFT branch's context at ONE
type. Each body is typed at its own branch type, so comparing them needs the
two branch types related. And `case_branch_type_gen` reads the predicate's
parameters, instance, sort and context names, and the motive built from its
RETURN: so any difference in the predicate at all changes every branch type.
The one field it does not read is `pindices`.

The relation needed is therefore

    conv (Γ ,,, inst_case_branch_context p br)
         (case_branch_type ci md id p  br  ptm  i cdecl).2
         (case_branch_type ci md id p' br' ptm' i cdecl).2
         (tSort p.(psort))

from the predicate's own comparison. Nothing in the tree proved it: the
lemmas about `case_motive` are renaming, instance substitution and
substitution, with no congruence for it under conversion. The missing theorem
was, as predicted, a congruence for `it_mkLambda_or_LetIn` followed by one for
the application spine, and that is what it took:

- `it_mkLambda_or_LetIn_conv` abstracts a body's conversion over a context.
  Every annotation the abstraction stores is the SAME on the two sides, so
  each step's sort comparisons and domain conversions are reflexivity and only
  the body's conversion travels; a let step concludes at its zeta reduct,
  which is what the annotated `tLetIn` records. `it_mkLambda_or_LetIn_conv_prod`
  retypes that at the product the application walks, since the fold reports
  its own type and `annotated_lambda_type_prod` relates the two.
- `cumul_app_spine_sort` carries a conversion of two HEADS along one shared
  spine whose walk returns a sort, out of `cumul_app_spine_tel`.
- the spine's own walk is not handed over by the branch judgement, so it is
  read BACK off the branch type's sorting with `ctx_inst_of_app_spine`: the
  branch type is an application, and an annotated application records the
  telescope it walked. Its one arithmetic premise, that the spine carries one
  argument per index of the inductive plus the scrutinee's slot, is
  `branch_type_spine_arity`, which is why the walk now carries each branch's
  `declared_constructor` (`all2i_declared` does that index arithmetic once, so
  that none of it reaches the checker's recursion).

`case_branch_type_conv` is the relation above, and the view uses it through
`branch_body_moved_frame`: the right branch's body is retyped at the LEFT
branch's type by `type_Cumul` across it. So a predicate may now differ in its
RETURN, and `pred_shape` is replaced by `pred_frame`, the four fields a branch
type reads directly; the two fields it does not are the indices, which only
the scrutinee's type carries, and the return, which reaches it through the
motive alone and therefore only up to conversion. The returns are compared by
`isconv_return`, which asks for a call only when they are not the same term,
so the shape where they agree costs exactly what it did before.

The CONTEXT half of the same step is not missing:
`alpha_branch_ctx_cc_names` relates the two branch contexts, and
`alpha_predicate_ctx_cc_names` relates the two predicate contexts, both from
the parameters' own relation, which the two sided walk produces. Feeding them
needs the walk split at the parameters/indices boundary, which is assembly.

The sub-shape the missing theorem does NOT block is now in: a predicate
differing only in its INDICES, which is the one field `case_branch_type`
ignores. It took exactly what was predicted. The two sided walk returns the
TYPED form, since `case_predicate_conv_subslet` consumes that and every step
already had both typings; the three saturated node consumers map down with
`cumul_ctx_inst_impl`. A `pred_shape` names the five fields a branch's type
reads, and three lemmas say that the predicate's context, its motive and a
branch's type are THE SAME TERM when the shape agrees. The right scrutinee is
moved to the left's type by `cumul_Ind` over the walk, which is the
projection's move again, since a scrutinee's type carries the indices.

### The differing frame

A predicate's FRAME, the fields a branch's type reads directly, differing is
now in as well, for branches that are the same list, and it cost almost
nothing: every brick was already in `PCUICAlphaCase`, and the checker's own
walk is literally the hypothesis they want.

`alpha_case_params_conv_subslet` splits the walk at the parameters/indices
boundary and returns the parameters' `conv_subslet2`;
`alpha_predicate_ctx_cc_names` turns that into the two predicate contexts'
`conv_ctx`; `case_cumul_predicate` assembles `cumul_predicate` from the walk,
the instance comparison and the returns' conversion;
`case_predicate_conv_subslet` and `case_comparison_step` were already general
in the two predicates. So the checker's new pieces are only
`case_predicate_ctx_conv` (those three, fed from the node's own side
conditions) and `case_right_return_frame`, which reads the right return in the
LEFT predicate context, since a typing moves along a context conversion.

Two things are worth recording. The cached binder names need no decision at
all: both caches are alpha equal to the DECLARED predicate context, hence to
each other, which is the only thing `cumul_predicate` asks of them. And the
BRANCHES are asked to be the same list, because a branch's type reads the
parameters twice over, through the motive and through the constructor's
indices, so two different parameter blocks leave the two branch types only
convertible. A body that is the same term is compared with itself at the LEFT
branch's type, where the branch typing already puts it, and nothing has to be
moved.

The view therefore has two match shapes, tried in order: the frames agree and
the branch BODIES are walked, or the frames differ and the branches are the
same list. The first is the pair a checker meets when a match is applied to
two convertible terms; the second is the pair it meets when the same match is
read back with a reducible parameter.

### The branch types when the parameters differ

This is the last piece of `tCase`, and the route is the one predicted: BETA,
not a spine congruence. The two spines differ in their arguments AND in the
telescope those arguments are annotated from, which is one difference too many
for a congruence over the application; but the motive applied to its own spine
REDUCES to the return substituted by that spine
(`annotated_beta_telescope`), and the reduct has no application node left, so
no annotation the two sides could disagree about. What is left is two
substitutions applied to two returns, which is a substitution congruence.

`case_branch_type_params_conv` is that assembly, and it is proved. It takes
the returns' own conversion, each branch type's sorting, the branch contexts'
relation, the lifted predicate contexts' relation, and one premise: the
relation between the two substitutions the two spines make. The chain is
beta on the left, then the returns' conversion weakened past the branch's
context and substituted (`substitution_cumulSpec0`), then the same return
carried from one substitution to the other (`typing_subst_congr_list2`), then
beta on the right, backwards.

`case_branch_spine_relation` reduces that premise to ONE walk. The two spines'
substitutions factor through the LEFT telescope: the two argument lists walked
along it give two related substitutions of it (`cumul_ctx_inst_subslet`), the
RIGHT list read along each telescope gives two related substitutions because
the two telescopes are related (`conv_subslet2_of_ctx_rel`, which is one
declared context instantiated twice by the SAME arguments), and
`conv_subslet2_trans` composes them at the middle telescope. It also needed
`conv_ctx_rel_refl`, which the tree did not have.

So all that a differing parameter block still has to supply is the two-sided
WALK of the branch's spine:

    cumul_ctx_inst typed_cumul (Γ ,,, brctx)
      (the constructor's indices and node, at the LEFT parameters)
      (the same, at the RIGHT parameters)
      (List.rev (lift_context #|cstr_args| 0 predctx))

and the bricks for it are in the tree, in the Template readback's own case
development, which faces the same two parameter blocks:

- `TemplateCaseTyping.recovered_declaration_term_conversion` is the two sided
  substitution congruence for ONE declared term beneath #|Θ| binders, which is
  exactly the shape a branch's index has: the parameters are substituted at the
  constructor's arity, not at zero.
- `TemplateCaseTyping.lift_recovered_predicate_context` is the commutation
  that identifies the branch's telescope, `lift_context n 0 predctx`, with the
  predicate context at the LIFTED parameters.
- `TemplateCaseTyping.reconstructed_branch_conclusion_conversion` relates the
  two scrutinee TYPES, and
  `TemplateCaseCompleteness.reconstructed_branch_constructor` relates the two
  constructor NODES and the two branch contexts, both from the parameters'
  walk alone. The second file imports the view, so the congruence library
  cannot import it: that one would have to be ported down.

### The shape that needs no walk at all

A predicate whose RETURN reads nothing of the predicate's CONTEXT does not
need that relation. The substituted return cannot see WHICH substitution was
applied, because the two substitutions have the same length and every variable
the return does read lies above them, so the carrying step is an EQUALITY and
not a conversion. `subst_above_free` is that equality, out of the sigma
calculus: `subst0_inst` turns both sides into instantiations and
`inst_ext_cond` compares two substitutions on the variables a term actually
reads. `case_branch_type_nodep_conv` is the branch types' conversion for that
shape, and it takes no spine relation.

That is the common motive, a match that does not read its scrutinee or its
indices, and it is ONE boolean on the return, which is why the view can decide
it. So `tCase` now has three shapes, tried in order: the frames agree and
everything is walked; the frames differ and the branches are the same list;
the frames differ, the branch CONTEXTS agree and the return is not dependent,
and then the branch BODIES are walked as well, with the right body moved twice
(`branch_body_moved_params`), along the branch contexts' conversion and then
across the branch types'.

### The walk, and the DEPENDENT shape

The walk is not assembled by hand: the INJECTIVITY the view already assumes
delivers it. `ind_node_conv_walk` is that reading. Property1 takes a
conversion of two weak head normal types that are both sorted and returns
`deep_type_ctor_agree`; at a saturated inductive node that is `dtca_Ind`,
whose last field IS the `cumul_ctx_inst` of the two argument lists along the
declared telescope. `PCUICConstructorObserver` reads a constructor's
parameters off a conversion exactly this way, with `dn_whnf_ind` for the two
normality premises and `deep_whne_not_ind` to kill the neutral case.

What it is applied to is the two CONSTRUCTOR nodes' own conclusions, whose
conversion comes from the parameters' substitutions alone
(`reconstructed_branch_conclusion_conversion_sub`): the two conclusions are
ONE declared term under two parameter substitutions, which is the substitution
congruence again and not a congruence over an application.

From there the branch's spine relation is the NODE's own proof, applied in the
branch's context to two LIFTED predicates. `lift_recovered_predicate_context`
says the branch's telescope IS the predicate context of the predicate whose
parameters are lifted, `lifted_side_conditions` rebuilds the node's side
conditions for it, the constructor's node is typed at its conclusion because
the spine's split (`predicate_spine_subst_split`) says which declaration the
last argument fills, and `case_predicate_conv_subslet` then relates the two
spines. `case_branch_spine_params` is that assembly, and it also returns the
two lifted predicate contexts' own relation, which the branch types'
conversion needs and which `alpha_predicate_ctx_cc_names` gives from the same
walk.

So `case_branch_type_params_conv` is now fed, `branch_body_moved_dep` moves a
branch's body across it, and the view's third shape asks nothing of the
RETURN: `tCase` descends through every field of a predicate except its
instance and its sort, which are compared syntactically by design.

The layering had to be fixed for this: the lemmas about the parameters'
instantiation lived in `TemplateCaseTyping` and `TemplateCaseCompleteness`,
both of which import the view, so they could not be used by the view's own
certificate library. They now live in `PCUICCaseParameters`, below both, and
both import them from there.

`case_branch_type_nodep_conv` stays, although the general route subsumes it
for the view, because it needs NO injectivity assumption: for a non dependent
motive the carrying step is an equality and the branch types are related with
nothing assumed.

### `tFix` and `tCoFix` with differing types

`cumul_mfixpoint` compares the two declared TYPES at the sort the LEFT
definition stores, so they never had to be the same term. What keeping them
equal bought was the two blocks' CONTEXTS: a body is checked under the block's
own types, lifted. With the types only convertible the contexts are only
convertible too, and that relation is `alpha_fix_context_cc`, which the alpha
theorem already proves declaration by declaration from the types' own
comparisons. So the walk over the definitions runs in two passes, the TYPES
first and then the bodies, each body read in the left block's context
(`def_body_moved`, a context move and then a retyping across the two types'
conversion). The decision is now the two blocks' FRAMES, the recursive
argument, the sort and the name's relevance, and `fix_shape` with everything
that read it is gone.

### `tLetIn`, where a step is NOT the cheaper route

The plan said a let needs no congruence, since the reduction view already
takes its zeta step. That was wrong, and in the one way that matters: the step
COPIES the definition into every occurrence of the bound variable, and the
comparison then meets the two definitions once per occurrence. So the view now
tries a congruence first, and takes the step only when the congruence declines.

It declines on two grounds. If the body does NOT mention the variable the step
deletes the definition, which no congruence beats, so the boolean
`noccur_between 0 1` on the body is part of the decision. And the shape stops
at the let's BODY and its result type, which it asks to be the same term:
`type_LetIn` QUANTIFIES the sort of the result type and the node does not
store it, unlike `tLambda`, which stores both of its sorts, so nothing names
the sort a recursive call on the two result types, or on the two bodies, would
be made at. That is a gap in the annotated syntax rather than in the checker,
and closing it means giving `tLetIn` the sort its rule quantifies.

What the congruence does compare is the definition and the definition's type,
each once. `cumul_LetIn` was already general enough to take it: it compares
the binder annotations and the sorts, and concludes at the let's zeta reduct,
which is what the node records.

Still falling to `ViewDeep`: a `tCase` whose two predicates
differ in their INSTANCE or their SORT, which the view compares
syntactically; and two lets whose bodies or result types differ, for the
reason just given. Dependent record fields now use the two sided telescope
walk. The `SProp` case needs no congruence of its own: the
recursion delivers each argument pair to `ViewProof` at its own type, which is
how two of the five examples the measurement named are now settled.

The walk needed one statement the tree did not have: every declaration of a
telescope has its type sorted AT THE SORT THE DECLARATION STORES, as the walk
substitutes the earlier arguments. The annotated syntax keeps that sort in the
declaration, and a term substitution does not touch a sort, so the stored one
stays right; `sorted_telescope` is that fact in the shape a walk consumes it,
and `wf_local_sorted_telescope` proves it for a declared telescope by
induction on the LENGTH, since a substituted telescope is the same length but
not a subterm.

The initial one-sided walk declined when two substitutions left different
tails. The current `isconv_prefix` carries both substitutions and handles
that dependent case, including record fields. Inductive and constructor
views accept instances equal under constraints when their instantiated
telescopes are syntactically equal. If the telescopes differ, the view still
uses the fallback.

One trap, found the hard way and worth not rediscovering: `eq_dec` on a
`context` does not reduce. Its `ReflectEq context_decl` instance closes the
reflection obligation with `Qed`, and the `EqDec` derived from it matches on
that proof, so `vm_compute` gets stuck on a decision that looks decidable.
Terms, sorts and the empty context are fine; a non-empty context is not. The
walk therefore uses the BOOLEAN `eqb` and gets the equality from `eqb_eq`.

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
record with no fields is covered. Both eta expansions are `tConstruct` nodes.
`record_eta_instantiation` supplies each expansion's typing along the full
constructor telescope. `isconv_telescope` compares the two argument lists,
carrying the conversion of earlier fields into later field types. The resulting
walk is passed directly to `cumul_Construct` and then `cumul_η_record`.

The view expands against a constructor: the other side's projections then meet
the constructor's fields by iota. It also expands two stuck values of a record
with no fields, where eta settles the pair without recursive field checks.
For records with fields, two stuck values still go to the deep checker so a
failed comparison does not spend one deep check per field.

The dependent two-field record test checks that this path answers without
evaluating its arbitrary deep normalizer.

**M3, a spine machine. IN PROGRESS.** `shallow_head_step_at` now searches with
an explicit zipper of application, projection and case frames, and
`lift_frames_step` lifts a certified redex through those frames.
`shallow_head_steps_at` keeps the same frames across consecutive syntactic
head contractions and packages their certificates as one `whred` derivation.
The conversion view uses this batch and its soundness follows from
`comp_whred_comparison_sound`. The small computation tests cover two steps
at the root and under a projection frame. A contraction that exposes a redex
in a surrounding frame starts another search; the full term is still rebuilt
for each contraction's certificate. Deriving application annotations from
the telescope and a persistent ascent through frames remain to be done.
`isconv_term_view` now performs unbounded shallow head reduction on both inputs
at every recursive comparison. Its accessibility comes from
`DeepNormalizationIn`: a nonproof deep normalization contains a weak-head
reduction to a weak-head normal term with a deep-normal certificate. Step
determinism makes every shallow step follow that terminating path. The
transparent accessibility prefix preserves in-kernel computation without
making its depth an algorithmic bound. A budget-zero test contracts twelve
nested lets without calling the deep normalizer.

**M4, shrink the fallback.** The annotation checker now uses
`isconv_term_view_normalized`. It reduces both heads through accessibility,
accepts reflexivity and proof irrelevance immediately, then walks congruence
through retained normalization premises for the connected views, with the
structural driver for the remaining ones. This settles nested conversions
without computing deep normal forms when the view succeeds. The optional
`isconv_view_at` retains an ignored numeric argument for compatibility.
In the structural fallback, complete deep comparison handles children whose
exposed size does not decrease. Deep comparison remains part of the total
decision procedure, including
when a component comparison fails and conversion might still succeed by reduction.
Inductive and constructor congruence now also accepts distinct universe
instances when the environment equates them and their instantiated telescopes
are syntactically equal; tests exercise both paths.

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
- The initial implementation used `{struct budget}` recursion. The current
  public driver follows retained normalization premises, while its structural
  fallback checks a syntax-size decrease. Head steps use accessibility;
  a declined node invokes the complete comparator.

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

The measurements below record the earlier budgeted driver. In the current
driver the compatibility argument is ignored; zero no longer forces deep
comparison. Backend computation tests call the deep comparator directly. The
annotation checker no longer carries a conversion allowance at all: the
`conversion_budget` parameter and the `res_budget` field named below have been
removed from the elaboration layer, so the table reads as a record of the
budgeted driver rather than of a setting that still exists.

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

Number 3 is taken, and it is the useful one. Method: in a scratch copy, every
call to the deep checker inside the loop returns an unconditional rejection
(its refutation is an axiom, which is sound to compute with because a
rejection's proof field is never inspected), then `make -k safechecker`. What
still compiles is what the view loop decides on its own; what fails is the
list the remaining congruences have to shorten.

Of the 116 files, 90 recompiled and exactly two failed. One is by design:
`PCUICPartialNormalizationTests.conversion_backend_computes_beta` sets the
budget to 0 precisely to exercise the fallback. The other is
`TemplateEtaSPropTests.v`, where 8 of the 13 checked examples still answer and
5 do not:

| decided by the views alone | needs the deep checker |
| --- | --- |
| `function_eta_is_accepted` | `recovered_inductive_argument_...` |
| `record_eta_is_accepted` | `recovered_nested_inductive_argument_...` |
| `sprop_equality_elimination_is_accepted` | `recovered_irrelevant_proof_index_...` |
| `recovered_application_...` | `..._with_zero_head_budget` |
| `recovered_nested_application_...` | `..._aliases_are_positive_with_zero_head_budget` |
| `recovered_application_domain_...` | |
| `recovered_lambda_...` | |
| `recovered_let_...` | |

All three examples of `TemplateQuoteCheck.v` answer without the deep checker,
and every other file in the safechecker compiles unchanged.

The five that failed had one thing in common: what they asked conversion to do
was compare two SATURATED nodes. `PositivityCacheBox (let unused := _ in A)`
against `PositivityCacheBox A` is two `tInd` nodes whose arguments differ by a
zeta step, and `PositivityCacheProofBox (f X)` against
`PositivityCacheProofBox (proof_index _)` is two `tInd` nodes whose argument is
an irrelevant proof. The view had no congruence for a saturated node, so it
could not reach either argument, and the pair went to the normalizer.

So the measurement named the next target instead of guessing it: `cumul_Ind`.
It is in (`ViewInd`), and the experiment was then re-run on the same corpus:

**Of the 116 files, exactly ONE now fails, and it is the one that exists to
exercise the fallback** (`conversion_backend_computes_beta`, budget 0).
`TemplateEtaSPropTests.v` compiles in full with the deep checker unreachable:
all 13 examples, the five above included. Two of them are settled by
irrelevance alone, once the arguments are reachable, which is what the claim
that the `SProp` case needs no congruence of its own amounts to.

So on this corpus the normalizer is no longer on the path of any check. That
is M4's goal reached for the examples the repository has, and it says nothing
about a check whose heads genuinely differ and need a delta or iota step: the
fallback stays, and the next measurement worth taking is one on a corpus large
enough to reach it.

## 6. Risks

- Annotation repair has no upstream analogue: every step must produce the
  annotations the next node expects, and a view that compares two nodes has to
  compare whole annotations rather than erase them.
- A typed spine comparison is quadratic if the type is re-derived per argument.
  `cumul_spine_inst_*` is the intended shape and should be used as such.
- M1 can regress completeness proofs that currently rely on the fallback being
  the only path. Expect to touch them in the same change.
