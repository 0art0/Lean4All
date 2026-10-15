# Weak head conversion, and what to do about substitution

This document records the design and implementation history of the conversion
view. Congruence and eta views are implemented. The complete deep normal form
checker remains the fallback for cases the view declines.

Everything below was read in this tree. Upstream MetaRocq's reducer and
conversion are in this repository's own history, deleted by `80081469`
("start minimal spec"), so `git show 80081469^:safechecker/theories/…` is the
primary source for what upstream does, not recollection.

## 1. Where the cost is today

The annotation checker's conversion path has three layers.

- `isconv_term_view` tries `eq_dec t u`
  (`PCUICSafeConversionView.v`, `isconv_term_view`).
- `isconv_view_retained` delegates to a well-founded view loop over
  `conversion_viewc`.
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
tails. The current `isconv_prefix_result` carries both substitutions and handles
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
constructor telescope. The telescope result walk compares the two argument
lists, carrying conversion of earlier fields into later field types. The
resulting walk is passed to `cumul_Construct` and then `cumul_η_record`.

The retained driver expands both neutral and constructor record values.
Projections of constructors reduce by iota, and an empty record settles the
pair without recursive field checks. Failed field comparisons propagate
through the inverse record-eta rule described below.

The dependent two-field record test checks that this path answers without
evaluating its arbitrary deep normalizer.

**M3, a spine machine.** `shallow_head_step_at` searches with an explicit
zipper of application, projection and case frames, and `lift_frames_step`
lifts a certified redex through those frames. `recursive_computational_head_step`
searches the same frames by recursion on the term's size, so it finds a head
step without a fuel bound, and it runs in front of both drivers.

The fuel-driven batch that used to sit in the view dispatcher is gone. It was
measured first: replacing it with a batch that never reports a step left the
whole development compiling with every computational example intact, because a
pair reaching the dispatcher has already been head normalized by the certified
step. With the batch deleted, nothing produced the view's two reduction
constructors, so they went too, along with the dispatcher branches that
spliced a syntactic reduction into a comparison. The full term is still
rebuilt for each contraction's certificate, and deriving application
annotations from the telescope remains to be done.

`isconv_term_view` performs unbounded shallow head reduction on both inputs
at every recursive comparison. Its accessibility comes from
`DeepNormalizationIn`: a nonproof deep normalization contains a weak-head
reduction to a weak-head normal term with a deep-normal certificate. Step
determinism makes every shallow step follow that terminating path. The
transparent accessibility prefix preserves in-kernel computation without
making its depth an algorithmic bound.

### A type head the driver does not dispatch on

The retained driver reads the comparison's type to pick a view: eta needs a
product, record eta needs an inductive, and two types meet at a sort. The
exposure step before it contracts a type that is a visible redex. Everything
else, a variable headed application, a constant that does not unfold, a
neutral match or projection, fell to the structural driver, which descends
only when the exposed pair's maximum syntax size decreases.

That gap was measured rather than guessed. Replacing every deep-comparator
call inside the driver with an unconditional rejection leaves the whole
safechecker compiling, so no successful check in the repository needs the
fallback; making the same stand-in opaque breaks exactly one example, a
rejection. The shapes the driver still declines therefore had to be probed
directly, and one pair settled it: the growing argument behind nested neutral
applications is answered at `tSort`, and the identical pair at
`tApp _ _ _ _ _ (tRel 0) (tRel 1)` was not, while two stuck applications that
differ in a stored binder name are answered at that same type. So the residue
was not congruence at all, it was a child whose head reduction makes it larger
than the node it sits in, at a type head the retained order was not allowed to
govern.

The retained congruence never reads the type's head: the order it decreases is
the LEFT term's own certificate. Only eta and record eta need the type. So the
two retained steps now run at any undispatched head, with the obligations that
the type is not a product and not a record inductive discharged from the head
itself. What the certificate inversion did need was that the type does not
reduce, so that a premise taken at the certificate's type is a premise at the
requested type. That condition was stated as "the type is a value former",
which is exactly the three dispatched heads plus lambdas and constructors; it
is now stated as "the type is in weak-head normal form", which a neutral type
also satisfies. `whnf_of_value_former` keeps the old callers, and
`red_from_whnf_type` replaces `red_from_value_former` in the one inversion that
consumed the fact.

Deciding that a variable headed type is stuck reads the context, which a
comparison at a dispatched head never had to do. Two fixtures that compared
two blocks at a type reducing to `tRel 0` under an abstract context are now
stated at a fixed context for that reason. A type that is neither dispatched,
nor a visible redex, nor weak-head normal, a constant with a body for
instance, still goes to the structural driver.

### Refutation without a normal form

Replacing the deep comparator inside the driver with an opaque stand-in, so
that any evaluation reaching it stalls, broke exactly one example in the
repository: a rejection, `norm_true` against `norm_false`. Every successful
check was already answered by the views, so refutation was the only path the
normalizer was still on, and that is what a checker does most often, since
elaboration discards far more conversions than it keeps.

A rejection's second field is a proof, and the assumed normalization and
injectivity supply it without computing anything. Two constructors of the same
nonrecord inductive at different indices normalize to `nfConstruct` at their
own index, which `construct_normal_form_shape` reads off the certificate's
only case for that head, and `normal_form_eqb` compares those forms on the
index. So `certified_normal_comparison_iff_from_injectivity` turns a
conversion between them into a contradiction.
`reject_distinct_constructors` decides the shape syntactically, with `eqb`
rather than the derived `eq_dec`, which does not reduce, and
`isconv_term_or_refute` reports the refutation in place of the complete
comparator. The structural driver takes its complete comparator as a
parameter now, so both drivers route through it. A test with an arbitrary
backend answers `false` by `reflexivity`, which is the proof that no normal
form was built.

A congruence whose component comparison FAILS still declines to the complete
comparator, because a failed component does not in general refute the pair it
came from. For eta it does, and that branch now propagates:
`eta_fun_conversion_inverse` carries a conversion of two functions to a
conversion of their expansions, by weakening it under the binder and applying
the application congruence to the same variable, so no eta rule is used in
that direction. Both the structural and the retained eta branches report the
body's refutation instead of calling the comparator, and a test with an
arbitrary backend rejects two constant functions whose bodies are distinct
constructors.

A neutral application propagates too. `DeclarativeNeutralInjectivity`, which
`hComparison` already carries, says that two opaque heads convertible at a
POSITIVE type agree declaratively, and the application case of that agreement
hands back the head conversion at the left product and the argument
conversion at the left domain. So `neutral_app_components` turns a refuted
head or argument into a refutation of the application, once
`decide_positive_type` has placed the type (a sort, or a nonrecord inductive
whose sort is relevant) and the right side has been recognized as neutral as
the left one already was. Both arms of the retained application congruence
report that refutation in place of declining.

A neutral match and a neutral projection carry the same argument. The
agreement's case for a match hands back the scrutinee conversion at the left
predicate's parameters with SOME indices, which `conv_retarget` reads at the
type the view compares at; for a projection it hands it back at the node's own
stored instance and parameters, with no retargeting. So
`neutral_case_scrutinee` and `neutral_proj_scrutinee` refute the node from a
refuted scrutinee, and all four scrutinee arms, the three case routes and the
projection, report that instead of declining. A test rejects two neutral
matches whose scrutinees are `f true` and `f false`, which is the previous
propagation feeding this one.

The same assumption also refutes a pair outright, which is the cheapest
rejection of all. At a positive type two convertible neutrals AGREE
declaratively, and that agreement fixes the head's shape, a variable's index
and a constant's name: `declarative_neutral_head` for the shape,
`declarative_neutral_rel_left` for the index and
`declarative_neutral_const_left` for the name. So
`reject_distinct_neutral_shapes`, `reject_distinct_variables` and
`reject_distinct_constants` refute a variable against an application, a
variable against another variable, and a constant against another constant,
and `isconv_term_or_refute` tries them after the constructor pair. Two tests
with an arbitrary backend cover the first two. A variable against a variable
is what a checker refutes most often, and it now costs a context lookup and
two comparisons rather than two deep normal forms.

A recursive block propagates through its definitions. The agreement hands back
the whole `cumul_mfixpoint` relation, whose element carries each definition's
declared type conversion and its body conversion, so a refuted type or body
refutes the pair. Both retained walks now report a refutation of the relation
over the definitions they have left, `all2_head_squash` projecting the head
for the current step and the tail for the recursive one, and
`compare_recursive_spine` carries the bare head's refutation out rather than
turning it into a decline; its application prefix still declines on a failed
component. A test rejects two cofixpoint blocks whose bodies are different
variables, which the variable rejection settles inside the bodies walk.

A cofixpoint is not neutral, it is a value former, so `neutral_cofix_block`
reaches the assumption through `doh_cofix`, the other opaque head, which needs
no recognition at all. The fixpoint half goes through the neutral head as
usual, but it is as unreachable as the projection half and for the same
reason: a fixpoint's type is a product, and a product is not positive. So only
the cofixpoint arm has a test.

The direct projection-scrutinee propagation still compares that scrutinee
in neutral mode, at a record type where positivity does not hold. Projection
rejection is now also checked at the whole positive observation, using the
recursive head agreement described below. It does not require refuting the
scrutinee as a separate record-valued conversion.

Each of the three propagations was named by the same measurement, and each one
closed the example the previous step exposed: the bare constructor pair, then
the two constant functions, then `f true` against `f false`. Three tests with
an arbitrary backend pin them, which is a sharper statement than the
corpus-wide instrument, since they name the path rather than the file. The
corpus is also now small enough that reaching zero says more about the corpus
than about the checker; a larger one is what the next measurement needs.

### Argument walks that report a refuted component

The telescope walks report refutations, but only record eta consumed them.
Two more consumers are connected now, each needing the inverse of its own
walk.

For two saturated inductive NODES the inverse is the type former agreement
itself: `ind_node_conv_walk_at` is `ind_node_conv_walk` with the two
instances left free, and `ind_node_arguments_moved` reads its plain relation
at the typed one the walk reports, through `cumul_typing` for the two
endpoints' typings. The retained driver's inductive branch sits in the sort
branch, so the conversion is already at a sort and no retargeting is needed.
A test rejects two nodes of one inductive whose arguments are distinct
inductive types: the argument walk refutes them by the type former agreement
of the previous section, and this inverse carries that back to the nodes.

For two matches the inverse is the predicate relation, whose FIRST component
is exactly the walk over parameters and indices:
`declarative_neutral_case_left` hands it over with the declaration, and
`neutral_case_parameters` identifies that declaration with the view's by
injectivity. All three case routes consume it. A test rejects two matches
whose predicates' parameters are distinct inductive types.

A projection's parameters are the third consumer.
`declarative_neutral_proj_left` hands back the walk at the left node's
instance, which is the telescope the view compares along, and
`neutral_proj_parameters` identifies the declaration with the view's; the
projection in that agreement is a declared_projection, so the inductive is
read through two projections of it. Testing it needed a record WITH a
parameter, which no fixture declared: `view_par_ind` is one, with a single
parameter, one constructor taking a field at that parameter and one
projection, so eta holds of it. A test rejects two projections of its field
whose nodes carry distinct parameters, and it sits at a nonrecord inductive,
which is positive, since the record the projections observe is not; that is
why the refutation is read at the whole observation rather than at its
scrutinee.

Two families are still on the success-only adapters. Two constructors at a
nonrecord inductive would need constructor injectivity, which is not among the
proved inversions. The structural driver's own sites need a sorting of the
node that its branches do not carry, and they are reached only when the
retained driver declines.

### No-confusion for type formers

The other half of no-confusion was the one assumption the view already carried
and had never used for refutation. `Property1`, which it assumes as `hInj`,
says that two weak-head normal SORTED types that are convertible have agreeing
constructors: `deep_type_ctor_agree` relates two sorts only when their
universes compare, two products, and two inductives only at the SAME
inductive. Its remaining case is a pair of neutrals, and that case is the whole
boundary of the rule, so `type_formers_disagree` claims nothing unless a type
former stands on both sides.

`disagreeing_type_formers_refuted` needs no decision beyond that syntactic
test: a sort, a product and an inductive are value formers, so their weak-head
normality comes from their shape through `whnf_of_value_former`, and the four
cases of the agreement are discharged by the test, by `normal_sort_eqb_spec`
for the sorts, by `eqb_refl` for the inductives, and by
`whne_not_value_former` for the neutral case. `reject_disagreeing_types`
applies it where the comparison type is a sort, and `reject_incompatible_heads`
is the pair of halves, neutral heads and type formers, that both the deep gate
and the retained driver now try.

So distinct inductives, an inductive against a product, and two incomparable
sorts are refuted without a normal form, where before each cost two deep
normalizations. A test pins each, and a fourth pins the boundary: a neutral
type against an inductive is NOT refuted, the decision declines.

### Eta refutations and neutral values

Record eta now has the inverse of its telescope certificate:
`record_eta_conversion_walk_inverse` uses projection congruence to build
pointwise conversion, then reads it at each left telescope type. The
shared `isconv_prefix_result` walk preserves a refuted field through substituted
tails and let declarations. It recurses structurally on the declared telescope;
the retained driver supplies its decrease evidence through a support predicate
and comparison callback. Its success-only adapters serve other congruences;
record eta consumes the full
result and lifts its refutation to the original record pair. Function eta
already carries the analogous refutation through fresh-variable application.

The retained value driver now expands pairs of neutral functions and records
too. Its neutral mode still does not restart eta at an application head or a
projection scrutinee. `neutral_heads_eqb` reads precisely the recursive head
agreement carried by declarative injectivity, following applications and
projections; a failed test refutes the entire neutral pair at a positive
result type before comparing its heads again. This covers projections of
distinct neutral records and applications of distinct neutral functions.
It does not assert no-confusion at function or record types: distinct
functions returning an empty record still compare successfully by eta.

Tests with an abstract deep backend cover both record drivers, function/record
eta composition, direct projection rejection, neutral function and record
pairs, dependent telescope prefixes, let declarations, and original error
inputs. Empty record and empty-record-valued function acceptance guard the
boundary of the refutation rule.

**M4, shrink the fallback.** The annotation checker now uses
`isconv_term_view`. It reduces both heads through accessibility,
accepts reflexivity and proof irrelevance immediately, then walks congruence
through retained normalization premises for the connected views, with the
structural driver for the remaining ones. This settles nested conversions
without computing deep normal forms when the view succeeds.
Congruence at an undispatched type head is retained too, once the type is
known to be weak-head normal. In the structural fallback, complete deep
comparison handles children whose exposed size does not decrease. Deep comparison remains part of the total
decision procedure, including
when a component comparison fails and conversion might still succeed by reduction.
Inductive and constructor congruence now also accepts distinct universe
instances when the environment equates them and their instantiated telescopes
are syntactically equal; tests exercise both paths.

### What M1 and M2 cost, as built

Both views answer, with an ARBITRARY normalizer, pairs that previously reached
the deep checker; the two examples in `PCUICSafeConversionViewTests.v`
(`application_congruence_skips_normalization` and
`function_eta_skips_normalization`) hold by `reflexivity`, which is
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

This section has two halves. The first records the BUDGETED driver, which no
longer exists: the `conversion_budget` parameter and the `res_budget` field
named below were removed from the elaboration layer, and the current driver
has no numeric argument to force deep comparison, so those numbers read as
history and as the record of how `cumul_Ind` was chosen. The second half is
the measurement on the driver as it stands.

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

### The measurement on the current driver

Two runs, both on the tree at `dcf78b1c`, both reverted afterwards with a
clean full build to confirm the tree came back unchanged.

The instrument is cheaper than it was. Every deep call now funnels through
`isconv_term_or_refute`, so making the deep comparator unreachable is ONE
edit rather than the forty-six it took before: wrap its single call to
`isconv_term` in a definition closed by `Qed`, which type-checks everywhere
and stalls anything that tries to evaluate it.

**Run B, the deep comparator opaque.** `PCUICSafeConversionViewTests.v`
compiles in full, so all 95 of its examples are answered without the deep
comparator. `PCUICPartialNormalizationTests.v` aborts, and its failure mode is
itself a finding: not a clean mismatch but `Fatal error: out of memory`
against a 16 GB cap, because ten of its thirty-three examples drive a
CONCRETE backend under `vm_compute` by design and the stuck term blows up. A
copy with those ten removed compiles clean, so its remaining 23 examples are
answered without the deep comparator too. Of 118 abstract-backend examples,
118 are settled by the view alone, and the deep comparator is reached only by
the ten tests whose purpose is to exercise it.

**Run D, the middle layer opaque.** `isconv_view_well_founded` wrapped the
same way at all six places it is used. Here the per-example verdict matters,
so the probe rewrites each `Proof. reflexivity. Qed.` in the view tests into
`tryif (assert_succeeds reflexivity) then idtac "OK" else idtac "FAILS"`
followed by `Admitted`, which reports every example in one compile. Ninety
of the ninety-two examples with that proof shape pass. Exactly two fail:
`constant_congruence_skips_normalization`, two `tConst` nodes at one constant
with different universe instances, and
`retained_empty_sprop_case_skips_normalization`.

So the structural driver is on the computational path for two examples out of
ninety-two, and in both cases because it OWNS a congruence the retained
driver does not implement: the constant instance comparison, and the empty
`SProp` case. That is the reason to keep it. Moving those two congruences up
would make the layer dead on this corpus, but it would trade a deletion for
two new retained-order obligations, and the layer is already proved and costs
nothing when it is not reached.

What the two runs do NOT say: the corpus is this repository's own examples,
and each was written to demonstrate a path, which biases the result toward
the view. The honest reading is that on 118 handcrafted pairs the view never
needs the deep comparator, not a ratio for real code. Three view examples
have proofs the probe cannot rewrite and were only covered by Run B. The
rejection tests in `PCUICPartialNormalizationTests.v` were not re-measured
against the middle-opaque view, which would have cost a dependency rebuild
for little extra information. Both runs went through the shell under the build
lock, because the Rocq MCP server in this environment currently fails to load
its Ltac plugin.

Two consequences for what to build next. The deep comparator's remaining job
is refutation on real code, since the cheap rejections now cover everything
in the corpus, which strengthens the case for constructor injectivity, the
last telescope family without an inverse, and weakens the case for any work
whose only payoff is saving deep calls on paths the view already covers. And
the out-of-memory abort is a concrete instance of the evaluation fragility the
five `Acc_intro_generator 1000` sites describe abstractly: in-kernel
evaluation of the deep path is not a supported mode, extraction is.

### The measurement again, after the structural propagation

Re-taken on 2026-10-15, on a corpus that had grown to 276 examples in the four
conversion test files, and after the refutation work reached the structural
driver. Three runs, each reverted with a clean full build afterwards.

**The syntactic batch is unnecessary.** With `shallow_head_steps` replaced by
a batch that never reports a step, the whole development compiles and every
example holds. That licensed the deletion recorded under M3: the certified
head step finds any head step without a bound and runs first, so the
dispatcher only ever sees head normal pairs.

**The deep comparator is still off the path.** With it behind an opaque proof,
`PCUICSafeConversionViewTests.v` (105 examples), `PCUICComponentRefutationTests.v`
(113, including the thirteen that evaluate the view under `vm_compute`) and
`PCUICConstructorComparisonTests.v` (12) all compile, and a probe over the
abstract examples of `PCUICPartialNormalizationTests.v` reports 28 of 28. So
258 of 276 are settled without it, and the eighteen that need it are the
backend computation tests that exist to exercise it. The thirteen concrete
`vm_compute` examples passing is stronger than the previous pass: the view
answers them on concrete terms, not only against an abstract backend.

**The middle layer is no longer marginal.** Making the structural driver
opaque at its five FALLBACK positions, and leaving the two singleton-guard
positions real, breaks 4 examples in `PCUICSafeConversionViewTests.v`
(`sprop_proofs_skip_normalization`, `sort_comparison_uses_universe_constraints`,
`constant_congruence_skips_normalization`,
`retained_empty_sprop_case_skips_normalization`) and 21 in
`PCUICComponentRefutationTests.v`, of which only 6 are named for the
structural path; the other 15 are retained-driver tests whose COMPONENT is
compared by the structural driver, chiefly case branches, fixpoint and
cofixpoint bodies and the type aliases. It also times out
`TemplateEtaSPropTests.v` at line 245, which is the quoted-Rocq-term corpus
rather than a handcrafted pair.

This supersedes the previous pass's conclusion. The middle layer was then
needed by two examples, and the argument for keeping it was that it owned two
congruences. It is now load-bearing twice over: the structural refutation
families live in it, and since the guarded singleton landed it also decides
the guard of a singleton iota. Folding it away is no longer a question.

## 6. Risks

- Annotation repair has no upstream analogue: every step must produce the
  annotations the next node expects, and a view that compares two nodes has to
  compare whole annotations rather than erase them.
- A typed spine comparison is quadratic if the type is re-derived per argument.
  `cumul_spine_inst_*` is the intended shape and should be used as such.
- M1 can regress completeness proofs that currently rely on the fallback being
  the only path. Expect to touch them in the same change.
