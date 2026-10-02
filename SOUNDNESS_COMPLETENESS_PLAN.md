# Soundness and completeness from Property 1

The intended dependency order is:

```text
well-formed environment + Property 1
    -> soundness of algorithmic conversion

well-formed environment + Property 1 + unary normalization
    -> completeness of algorithmic conversion
```

The existing `ind_telescope_let_free` and `ctor_args_let_free` restrictions
remain in the current interfaces. Removing them is separate work. Property 1
means the unchanged `DeepTypeCtorInjStatement`; neither theorem may assume
comparison completeness, and soundness must not obtain normalization through
another helper.

## Current checkpoint (2026-09-24)

`PCUICCumulTyping.cumul_typing` and
`PCUICAlgoConvInversion.sound_closed_of_residues` are kernel-checked without
`DeepNormalizationIn`. The latter derives product-path injectivity, irrelevant
iota transport, deep-comparison soundness and conversion retyping from Property
1 and `SortCoherence`. Interface examples in `PCUICAlgoConvSpineTests.v` check
their exact extra premises. The older `sound_closed` still uses normalization to
supply those premises; the intended Property-1-only soundness theorem is not
yet proved.

Two inputs still prevent that signature: `SortCoherence` and
`IndParamsStatement`. The current coherence producer normalizes the type
twice, and `sort_coherence_of_type_agreement` shows that assuming coherence is
not a proof of type agreement from Property 1.
`ind_params_subslet_of_property_one` needs complete conversion boundary to type the
left sides of the spine comparisons, so using it inside `cumul_typing` is
circular. These are the precise proofs needed to finish section 1; the current
conditional theorem does not discharge them.

`CoFixCaseRhsStatement` was the third, and it is gone from `cumul_typing` as of
2026-09-24 by the rule decoration of section 1b: `cumul_cofix_case` carried
its reduct's typing, so conversion boundary read it off the rule instead of
proving it. The obligation did not disappear then, it moved to the two sites
that BUILD the rule, and those are recorded in section 1b below. It has since
disappeared outright: `cumul_cofix_case` was REMOVED from `cumulSpec0`, because
`ComputationalSoundness.cofix_case_scrutinee_absurd` shows the rule has no
well-typed redex to relate. See `TO_REVIEW.md`, section 3a.

For section 2, `PCUICNormalDeep` still takes all six fields of
`ClosureObligations` and `KOpenObligation`. `PCUICNormalCompleteness` consumes
them rather than constructing them. In particular, a stuck fixpoint lacks a
neutral-relation rule, and the open type/term neutral cases have no closure
proof. Consequently `DeepTypeComparisonComplete` remains an explicit premise
of `complete_closed`.

## 1. Finish normalization-free soundness

The mutual induction in
[`PCUICAlgoConvSound.v`](pcuic/theories/Conversion/PCUICAlgoConvSound.v)
already turns algorithmic judgments into `cumulSpec0` once it receives raw
reduction soundness, the record-telescope facts, and conversion retyping.
Establish those inputs before changing the public `sound_closed` signature.

1. Prove conversion boundary (`CumulTypingStatement`) without normalization. The
   size induction in
   [`PCUICCumulTyping.v`](pcuic/theories/Conversion/PCUICCumulTyping.v)
   is available, but its parameter-spine, relevant-iota, projection, and
   cofix-projection producers still use normalization. Replace each use by
   inversion of the supplied typing derivation and the declared telescope,
   retaining the bound for recursive conversion premises.
2. Prove the product-path and type-agreement facts needed by beta and match
   retyping. [`PCUICTypeJoin.v`](pcuic/theories/PCUICTypeJoin.v) derives them
   from `SortCoherence` and Property 1, but the current coherence producer
   normalizes. Derive the needed sort comparisons directly from the supplied
   typing and conversion paths, or prove sort coherence independently of
   normalization and type agreement. The reverse implication already proved
   in that file means assuming coherence would merely rename the gap.
3. Prove raw weak-head-step soundness in
   [`PCUICAlgoConvReduction.v`](pcuic/theories/Conversion/PCUICAlgoConvReduction.v).
   Beta uses product-path injectivity; irrelevant iota needs its index
   transport. For the deep irrelevant-case test, prove soundness by induction
   on the **given finite normalization derivations**, without invoking
   normalization existence.
4. Supply the record parameter/projection telescopes and conversion retyping
   to `impl_spec_all_of_red_sound`. Audit the transitive assumptions of
   `head_sound_closed` and `sound_closed` in
   [`PCUICAlgoConvInversion.v`](pcuic/theories/Conversion/PCUICAlgoConvInversion.v).

The first checkpoint is a kernel-checked product-path and type-agreement
interface with no `DeepNormalizationIn`. The second is a `sound_closed`
signature with Property 1 and the standing declaration restrictions, but no
normalization or completeness premise. If the first checkpoint fails, record
the precise missing lemma rather than exporting `SortCoherence` as an
unexplained hypothesis.

## 1b. Removing the four inputs of `cumul_typing`, planned 2026-09-24

`cumul_typing` takes `wf`, the two declaration restrictions, and four facts:
`SortedTypeCtorInjStatement`, `SortCoherence`, `IndParamsStatement` and
`CoFixCaseRhsStatement`. They are consumed in exactly three places in
`cumul_typing_step`, and nowhere else:

| case | consumes |
|---|---|
| `cumul_iota_rel`, through `PCUICBoundedIota.iota_rhs_typing_below` | Property 1, `SortCoherence` |
| `cumul_proj`, through `PCUICBoundedProj.proj_rhs_typing_below` | Property 1, `SortCoherence`, `IndParamsStatement` |
| `cumul_cofix_case` | `CoFixCaseRhsStatement` |

All three cases want the same thing, and all four facts exist to supply it:
**the inversion of an APPLICATION SPINE against a DECLARED type.** Typed
conversion cannot perform that inversion, which is why each route buys it
somewhere.

- Property 1 enters twice. `PCUICSortedTelescope.telescope_app_sconv_of` uses
  `sinj_tProd` and the two no-confusion lemmas to walk a constructor
  application against the constructor's declared telescope: `type_App` records
  a product that is only CONVERTIBLE to the declared residue, so the walk has
  to invert that conversion. `PCUICBoundedIota.construct_at_ind_below` uses
  `sinj_tInd` to relate the constructor's own instance and parameters to the
  ones the assigned inductive type carries.
- `SortCoherence` exists only to serve that walk. `sconv` composition
  (`sconv_reindex`, `sconv_trans`, `cumul_step_collapse`) reindexes the
  `type_Cumul` steps of a typing derivation at one sort, and nothing else in
  `cumul_typing` composes sorted conversions.
- `IndParamsStatement` is the same inversion one layer down: from
  `c : mkApps (tInd ind u) args` recover the parameter subslet against the
  declared parameter context.
- `CoFixCaseRhsStatement` is the same inversion for a cofixpoint scrutinee.

### What annotating the syntax buys

Annotating `tProj` with its universe instance, and with the parameter list,
is the right half of the fix but not the load-bearing half.

`tProj p c` becomes `tProj p u params c`. `type_Proj` then stops guessing: it
currently quantifies `u` and `args` existentially, so
`PCUICIotaTyping.inversion_Proj` returns an instance and a parameter list that
are whatever the derivation happened to use. With the annotation both are
syntactic, `cumul_proj` can require the scrutinee to be
`mkApps (tConstruct p.(proj_ind) 0 u) (params ++ fields)` at the SAME `u` and
`params`, and the `sinj_tInd` use in `PCUICBoundedProj` disappears, together
with the two-instance walk `proj_args_conv_subslet2_below`, which collapses to
a one-instance `conv_subslet`. The congruence `cumul_Proj` already quantifies
the same `u` and `args`, so it becomes a comparison of the annotations and
nothing is lost: a scrutinee whose instance differs is converted first and
reduced afterwards.

`tCase` needs no syntax change. Its predicate already carries `puinst` and
`pparams`, so `cumul_iota_rel` can be pinned the same way, to
`mkApps (tConstruct ci.(ci_ind) k p.(puinst)) (p.(pparams) ++ fields)`.

What this does NOT remove is `sinj_tProd`. The field that the rule reduces to
still has to be TYPED, and its type is only available by walking the
constructor application against the declared telescope. So annotation alone
leaves Property 1 in place.

### What actually removes all four: carry the spine, do not invert it

The three rules should carry the spine data they need, exactly as `type_Case`
already carries `ctx_inst` for `pparams ++ indices` in
`case_side_conditions`, and as `cumul_beta`, `cumul_zeta`, `cumul_delta` and
`cumul_iota_irrel` already carry their typing premises.

1. `cumul_iota_rel` and `cumul_proj` replace the bare
   `typing Σ Γ (mkApps (tConstruct ...) args) T` premise by a `ctx_inst` or
   `spine_subst` over the constructor's declared telescope at the pinned
   instance and parameters. The reduct's typing is then a projection of that
   premise. `construct_spine_of_typing`, `telescope_app_sconv_of`, the whole
   `sconv` algebra and `SortCoherence` drop out of this layer, and with them
   Property 1.
2. `type_Proj` carries the parameter subslet, which is `IndParamsStatement`
   at that one instance, in the way it already carries the sort of the
   instantiated projection type. `IndParamsStatement` is then supplied by the
   derivation rather than assumed by `cumul_typing`.
3. `cumul_cofix_case` carries the unfolding's typing, or the cofix
   application's spine, which is `CoFixCaseRhsStatement` at that one
   instance.

With those three, `cumul_typing` should reduce to `wf` and the two
declaration restrictions.

### The cost, stated plainly

None of this deletes an obligation; it moves it. Every premise added to a
`cumulSpec0` rule is a premise that whoever BUILDS a derivation must supply,
which is the algorithmic-completeness direction in
`PCUICAlgoConvComplete.v`. That side works from typing derivations, so it can
produce the spine data, but the transfer has to be carried out, not assumed.
Two further consequences:

- `cumulSpec0` gets strictly smaller. `cumul_Sym` and `cumul_Trans` closure,
  and every existing proof that CONSTRUCTS one of the three rules, must be
  rechecked against the new premises.
- The reduction rules stop firing on a scrutinee whose instance or parameters
  merely convert. That is recovered by converting the scrutinee first, which
  the congruences already allow, but the completeness proof has to perform
  that step explicitly.

### Full annotation: what a spike found, 2026-09-24

The stronger design is to annotate every node with the data its type
mentions, so that the type of a term is a FUNCTION of the term and uniqueness
of typing is immediate: `tProd` and `tLambda` carry both sorts and `tLambda`
the codomain, `tApp` carries the binder name, both sorts, the domain and the
codomain, `tLetIn` carries its result type and sort, `tProj` carries the
instance and the parameters. Duplicated data is then compared up to conversion
and up to `compare_sort` by the congruences.

This removes the four inputs for the reason section 1b gives: they all buy the
inversion of an application spine against a declared type, and with the type
computable from the term there is nothing left to invert. The branch
`annotated-syntax` carries a spike of the syntax change in `PCUICAst.v`, with
`lift`, `subst`, `closedn`, `nlict`, `noccur_between`, `subst_instance_constr`
and `closedu` ported. It does not compile, deliberately: it exists so the two
structural blockers it found are reproducible.

**`mkApps` cannot keep its type.** With `tApp` annotated, each node needs its
own annotation, so a spine is a list of ANNOTATED arguments, not a list of
terms. The spike defines an `app_annot` record and `mkApps` over
`list app_annot`. This is a shape change, not an arity change, and it reaches
every spine lemma: `mkApps` has 1651 occurrences in 100 files, against 426
occurrences of `tApp` in 72, out of 238 files in the tree.

**Contexts have to carry sorts.** Compilation stops at the
`PCUICTerm <: Term` signature. `common/theories/Environment.v` fixes `tProd`,
`tLambda`, `tLetIn`, `tProj` and `mkApps` at their unannotated arities, and
the generic `Environment` functor builds terms FROM CONTEXTS:
`mkProd_or_LetIn` turns a declaration into a `tProd` or a `tLetIn` and
`it_mkProd_or_LetIn` folds it over a context. Neither can be written for
annotated syntax, because `context_decl` carries a name, an optional body and
a type, but no sort. So `context_decl` gains a sort field, the `Term` module
type changes, and every context-building operation in the development changes
with them. That is the real size of the port, and it is why the rule
decoration above is worth doing first: it removes the same four inputs without
touching `term` or `context_decl`.

### What the annotation does and does not remove, 2026-09-24

The paragraph above says the four inputs go because "with the type computable
from the term there is nothing left to invert". That is true of the theorem
the annotation is FOR, and not of the spine inversion of section 1b. The two
should not be conflated.

What the annotation gives is uniqueness of typing up to conversion, and it
gives it immediately. Two derivations of `tApp na sA sB A B f a` read the same
product off the NODE, so they conclude at the same `B {0 := a}`, and the
induction needs no injectivity. That is the theorem being aimed at.

What it does not give is the removal of `sinj_tProd`. `type_Cumul` still sits
between a node and the type its subterm's derivation concluded at. Inverting
`mkApps (tConstruct ind k u) args` against the declared constructor type still
has to descend a chain in which the inner application concludes at
`B' {0 := a'}` and the outer one demands `tProd na sA sB A B`, and those are
related by conversion, not by equality. `PCUICSortedTelescope.telescope_app_sconv_of`
inverts exactly that conversion, and the annotation does not change which one
it is. Removing it would need the rules to demand the subterm's SYNTACTIC
type, which means conversion as a term former, and pushing such a coercion
past a constructor needs `sinj_tInd` back. So section 1b's rule decoration
remains the route for the four inputs, and the annotation is carried out for
uniqueness of typing.

### The port, started 2026-09-24

Branch `annotated-syntax-port` carries the port itself, from the current head
rather than from the spike. `common` is done first, because the `Term`
signature and the context builders are upstream of everything.

`BasicAst.v` is ported. `context_decl` and `def` take the sort as a new first
parameter and gain `decl_sort` and `dsort`, for the reason section 1b's spike
found: `mkProd_or_LetIn` and `fix_context` build annotated binder nodes out of
them. `map_decl` and `map_def` keep the sort, and `map_decl_su`, `map_decl_su`
and `map_context_su` move it, which is what universe substitution needs.

`Environment.v` is ported. The `Term` signature carries the annotated arities
and an `app_annot` parameter, so `mkApps : term -> list app_annot -> term`.
`vass` and `vdef` take the sort. `mkProd_or_LetIn` and `it_mkProd_or_LetIn`
thread it, with `sort_of_prod_or_LetIn` and `it_sort_of_prod` computing the
result's sort, and `it_mkProd_or_LetIn_app` is restated in terms of both.
`it_mkLambda_or_LetIn` threads the body's type as well as its sort.
`All_decls` and `All_decls_alpha` take a relation on sorts. The spec
consequences are recorded in [`TO_REVIEW.md`](TO_REVIEW.md).

`EnvironmentTyping.v`, `EnvironmentReflect.v` and `EnvMap.v` are ported, and
all 25 files of `common` compile. `cstr_eq` and `ind_arity_eq` carry the sorts
the folds now take, `ind_type_sort_eq` ties `ind_type_sort` to them,
`ctx_inst` reads `cstr_indices` directly, and `on_proj` hands `projs` the
instance and the spine `app_spine` builds over `to_extended_list_k ind_params
1`, which are the scrutinee's instance and parameters as `proj_type` sees
them.

`PCUICAst.v` carries the spike's syntax change, with `destArity`, the
annotation operations and the `PCUICTerm` instantiation ported on top of it.

The first thirty-four files of `pcuic` compile: `PCUICAst.v`,
`PCUICMonadAst.v`, the six files of `utils`, `Syntax/PCUICCases.v`,
`Syntax/PCUICInduction.v`, `Syntax/PCUICDepth.v`, `Syntax/PCUICReflect.v`,
`Syntax/PCUICLiftSubst.v`, `PCUICEquality.v`, `Syntax/PCUICPosition.v`,
`Syntax/PCUICUnivSubst.v`, `Syntax/PCUICViews.v`, `PCUICSigmaCalculus.v`,
`Syntax/PCUICTactics.v` (that one needed no change at all),
`Syntax/PCUICClosed.v`, `PCUICContextSubst.v`, `Syntax/PCUICOnFreeVars.v`,
`PCUICCumulativitySpec.v`, `PCUICTyping.v`, `Syntax/PCUICNamelessDef.v`,
`Syntax/PCUICRenameDef.v`, `Syntax/PCUICInstDef.v`, `PCUICWeakeningEnv.v` (that
one needed no change) and `PCUICCumulSize.v`. The typed conversion and the
typing relation are therefore annotated, together with all five induction
principles over them (`cumulSpec0_ind_all`, `convSpec0_ind_all`,
`cumulSpec0_rect`, `typing_ind_env`, `typing_ind_env_app_size`) and the
simultaneous one of `PCUICCumulSize.v` (`typing_cumulSpec0_ind`). The rest,
`Conversion/PCUICWeakeningEnvConv.v`, `PCUICGlobalEnv.v`,
`Conversion/PCUICClosedConv.v`, `PCUICGuardCondition.v` and
`Typing/PCUICWeakeningEnvTyp.v`. The rest, about 126 files, is not started, and
`mkApps` is where its size is: 1657 occurrences in 100 files, against 426 of
`tApp` in 72.

The next file is `Typing/PCUICClosedTyp.v`, and it is the first one whose
remaining work is not mechanical. Seven of its blocks fail, and the two that
set the shape are `term_closedn_list_ind` and `term_noccur_between_list_ind`,
the two custom induction principles over a closed term: each annotated node
hands out more subterms at more depths than the unannotated one (a lambda
sorts its codomain, an application carries a product, a projection carries a
parameter spine), so both the statements and the `move/andP` chains of their
proofs have to be rebuilt. The five other failures are ordinary proof
repairs, among them `declared_inductive_closed_type`, which now meets the
`ind_type_sort_eq` field of `on_ind_body` where it used to meet a conjunction.

`PCUICReduction.v` stays out of the build: three files imported it without
using it and no longer do, and `PCUICGuardCondition.v` dropped the one axiom
that mentions `red1`.

### Fully applied inductive types and constructors, 2026-09-25

A second syntax change lands on top of the annotation, and it interrupts the
file-by-file port above rather than following it: `tInd ind u args` and
`tConstruct ind n u args` carry their arguments. An inductive type carries its
parameters and its indices, a constructor carries the parameters and its own
arguments, and the typing rules require the argument list to fill the telescope
the declaration gives, so nothing applies either node any further.

The arguments are PLAIN terms. The annotation of a `tApp` exists because the
product that node walks through is not a function of the head and the argument;
the telescope a saturated node walks is a function of the node, since the
declaration supplies it, so uniqueness of typing holds with no annotation on
these arguments. That removes the annotation from the predicate's `pparams` and
`pindices` and from the parameters of `tProj` as well, since the scrutinee's type
is a `tInd` node rather than a `mkApps` of a spine.

What this costs is the representation of a block inside its own constructor
types. `inds` built a substitution of `tInd` nodes for the variables of
`arities_context`, and no substitution can build a saturated node, so a
constructor type NAMES its block at the block's abstract instance, `cstr_type`
is closed, `type_of_constructor` is a universe substitution alone, and
`arities_context` and `inds` are deleted. A constructor is then typed in
`arities_env Σ kn mdecl`, the environment extended with the block's arities and
with its constructors and projections removed, which is what Lean's kernel does
and what keeps the well-formedness of a global environment from depending on
itself. Positivity is restated over named occurrences with a new signature
test, `no_ind_occ`. All of this is recorded, with what forces each piece, in
[`TO_REVIEW.md`](TO_REVIEW.md), together with the one obligation it leaves: a
weakening from the arities-extended environment to the full one, which the
weakening layer has to gain before `PCUICValidityCtor.v` can use `on_ctype`.

The state of this second pass: all 25 files of `common` compile, and the build
of `pcuic` reaches `Conversion/PCUICWeakeningEnvConv.v`, which means every file
that one depends on is ported. Those are, in build order, `PCUICAst.v`,
`PCUICMonadAst.v`, `utils/PCUICOnOne.v`, `utils/PCUICPrimitive.v`,
`utils/PCUICSize.v`, `utils/PCUICAstUtils.v`, `utils/PCUICUtils.v`,
`utils/PCUICPretty.v`, `Syntax/PCUICCases.v`, `Syntax/PCUICInduction.v`,
`Syntax/PCUICDepth.v`, `Syntax/PCUICLiftSubst.v`, `Syntax/PCUICReflect.v`,
`PCUICEquality.v`, `Syntax/PCUICPosition.v`, `PCUICSigmaCalculus.v`,
`Syntax/PCUICUnivSubst.v`, `Syntax/PCUICClosed.v`,
`Syntax/PCUICOnFreeVars.v`, `PCUICCumulativitySpec.v`, `PCUICTyping.v`,
`PCUICCumulSize.v` and `PCUICWeakeningEnv.v` (that last one needed no change).
The files that are not on that dependency path,
among them `Syntax/PCUICViews.v`, `PCUICContextSubst.v` and the three
definition files of nameless terms, renaming and instantiation, come after it
in the build order and have not been revisited.

`PCUICCumulativitySpec.v` and `PCUICTyping.v`, where the substance of the change
sits, are done, and the build now REACHES `PCUICCumulSize.v`, which is the next
file. Everything the two of them read is a fully applied node where it used to
read a spine: the scrutinee's type is `tInd ci.(ci_ind) p.(puinst) (p.(pparams)
++ indices)` and not a `mkApps` of it, so `p.(pparams)` and the indices go in as
plain terms; iota matches `tConstruct ci.(ci_ind) c u args` and hands `args`
straight to `iota_red`; `record_eta`, `record_projections` and
`make_projections` build a node instead of applying a spine, and
`cstr_telescope` loses its `inds` substitution.

`type_Ind` and `type_Construct` REQUIRE full application, by a `ctx_inst` of the
arguments against `ind_params ,,, ind_indices` and against
`ind_params ,,, cstr_args`, and they conclude at `tSort (ind_sort idecl)@[u]` and
at `cstr_node_type`, the declared conclusion under the substitution the
arguments make. `cumul_Ind` and `cumul_Construct` mirror them with
`cumul_ctx_inst`, which walks the same telescope comparing two lists of plain
terms; the predicate's `pparams ++ pindices` and a projection's parameters move
to it too, so no rule uses `cumul_spine_inst` any more. All five induction
principles over the two relations carry the new premises, and so does the
simultaneous one of `PCUICCumulSize.v`: both `cumulSpec0_size` and
`typing_size'` dominate the new argument walks, the two `*_conj` helpers for
them are the ones that already existed for `cumul_ctx_inst` and for `ctx_inst`,
and `conj_step` gained a clause for a bare `ctx_inst` premise, which used to
occur only inside `case_side_conditions`.

The one thing that was not mechanical is the recursion of
`typing_ind_env_app_size` over the global environment. `on_ctype`, `on_cargs`
and `on_cindices` are now stated in `arities_env Σ kn mdecl`, which has as many
declarations as the environment that declares the block, so the old measure gave
no decrease. `globenv_size` now weighs a declaration by one plus one per
constructor and per projection, which decreases exactly when the block has a
constructor to look at, and the walk over the bodies and the constructors keeps
the positions that say so. The same rules need that environment to be well
formed, which `wf_arities_env` proves from the block's own `on_inductive`. Both
are recorded, with what forces them, in [`TO_REVIEW.md`](TO_REVIEW.md).

Three patterns cover most of what the ported files needed, and they are what to
expect from the rest.

A traversal descends into the arguments of the two nodes, a size or a depth
measures them, and an induction principle hands out one hypothesis per
argument where the annotated version handed out three per application node.
The proofs that walked a spine annotation by annotation now walk a list of
plain terms, so the tactic that peeled the three fields of an annotation
(`annot_all` in `Syntax/PCUICLiftSubst.v`, `spine_impl` in `PCUICEquality.v`)
disappears from them and `solve_all` closes what is left.

A fully applied node's variance comparison is read at the length of ITS OWN
arguments and not at the `napp` of a surrounding spine, because nothing applies
such a node. Every proof that turns a comparison around, symmetry,
transitivity, antisymmetry and `eq_term_upto_univ_napp_flip`, therefore
rewrites that length along the `All2` of the arguments.

A test that used to decompose an application is a match on the node:
`isConstruct_app` and `is_ind_app_head` are two lines each, and the lemmas
about them collapse accordingly.

### Conversion boundary by a direct induction

Once the port reaches it, `Conversion/PCUICCumulTyping.v` should be rewritten.
Today `cumul_typing` is proved by a well-founded induction on
`cumul_size`, through `GapsBelow`, and it consumes four inputs that come from
normalization: type constructor injectivity (`hInj`), let-freeness of the
inductive and constructor telescopes, sort coherence and the parameter
subslet. With the annotated syntax most of that is no longer needed, because
every congruence now carries the premises of the corresponding `type_*` rule,
so each case of a plain induction on `cumulSpec0` builds the two endpoint
typings out of the premises it already has: `cumul_App` carries the sortings
of the domain and of the codomain, `cumul_Lambda` and `cumul_LetIn` carry the
sorting of the codomain and of the let's body type, `cumul_beta` and
`cumul_zeta` carry all four premises of the redex's typing, and the eta rules
and `cumul_PI` carry both endpoints outright. `typing_cumulSpec0_ind` of
`PCUICCumulSize.v` is the principle to run it on, since `type_Cumul` and the
typing premises of conversion are what make the two relations mutual.

What the annotation does NOT give for free is the typing of an iota or a
projection REDUCT. There the rule hands over the typing of the scrutinee
`mkApps (tConstruct ci c u) args`, and the reduct needs a substitution along
the constructor's declared telescope. Inverting the scrutinee's typing now
returns the annotations of its own spine, one `A_i` and `B_i` per node,
without an existential; but relating those to the declared telescope still
means splitting a conversion between two products, which is injectivity. The
annotated way out is to SATURATE the two rules: give `cumul_iota_rel` and
`cumul_proj` a premise that walks the constructor's argument spine along the
constructor's telescope, exactly as `case_side_conditions` already carries a
`ctx_inst` for the parameters and the indices of the predicate. That premise
is what `type_Case` would need anyway to state the same fact about a
scrutinee, and it is the one place where the criterion for the annotation (a
node carries what its rule speaks about) has not yet been applied to a
reduction rule.

**Both rules now carry it, 2026-09-25.** The walk is `ctx_inst (typing Σ) Γ args
(List.rev (cstr_telescope ind mdecl cdecl v))` where `v` is the instance the
CONSUMER records, together with `cstr_node_type ind mdecl cdecl v args = <the
scrutinee's type>`. The walk is what gives the reduct's substitution; the
equation is what splits `args` into the consumer's parameters and pins the
indices, and it is the half that injectivity used to supply. `PCUICCumulSize.v`
measures the walk, so a case of the induction gets the induction hypothesis at
each argument.

### The block, files 1 and 2, and a second finding

`Conversion/PCUICClosedConv.v` compiles. Two things had to change for it.

`closed_constructor_body` of `Syntax/PCUICClosed.v` counted `#|ind_bodies mdecl|`
extra variables in all three of its clauses, which were the variables of
`arities_context`. That context is gone, so a constructor's arguments are closed
under the PARAMETERS alone, its indices under the parameters and its own
arguments, and its type is CLOSED outright, since it names its block instead of
taking it from a context of arities. `declared_minductive_closed_inds` goes with
`inds`: it said that the substitution replacing a block's inductives by `tInd`
nodes is closed, and there is no such substitution any more.
`closed_cstr_branch_context_gen` loses its substitution step for the same reason
and is now just the `expand_lets` step. The whole ported prefix, sixteen files,
was rebuilt on the new predicate.

`Typing/PCUICClosedTyp.v` is the next file and it turns up the finding.
`declared_projection_closed_ind` proves `closedn (S (ind_npars mdecl))
(proj_type pdecl)`, and after the projections substitution it needs the parameters
that `on_proj_type` puts inside each `tProj` node to be closed under
`S (ind_npars mdecl)`. They are `to_extended_list_k mdecl.(ind_params) 1`, whose
de Bruijn indices run up to `#|ind_params|`; the bound is
`S (context_assumptions (ind_params mdecl))`. The two agree only when the
parameters hold no let. `proj_type` lives in the context
`[record value] ,,, smash_context [] ind_params`, of length `1 + ind_npars`, which
is what `on_projection` and this statement both say, so the parameters a `tProj`
node records there are the SMASHED ones:

    let params := to_extended_list_k (smash_context [] mdecl.(ind_params)) 1 in

That change is MADE: `on_proj_type` records
`to_extended_list_k (smash_context [] mdecl.(ind_params)) 1`. Only
`EnvironmentTyping.v` had to be rebuilt in `common`, and the pcuic prefix rebuilt
on top of it without further change.

`Typing/PCUICClosedTyp.v` is under way. `declared_projection_closed_ind` and
`declared_minductive_closed_ind` are repaired: the first loses the `inds` layer of
its substitution, so it is one `closedn_subst0` over the projections, whose
closedness now needs the smashed parameters to be closed under `S ind_npars`, and
its `Alli` argument loses every `arities_context` layer; the second reads
`cstr_type` as CLOSED rather than open in the block's inductives, and reads the
constructor's conclusion as a `tInd` NODE, so its closedness is that of the node's
arguments rather than a `mkApps` head plus a spine.

In `typecheck_closed`, eight of the eleven cases are repaired. The three that
moved are the two substitution cases, where `type_LetIn` and `type_App` shifted
their binders, and `type_Ind`, which no longer mentions the declaration's arity at
all: what has to be closed is the node's ARGUMENTS, which the rule's `ctx_inst`
premise hands over one by one, and its type is a sort. The remaining three are
`type_Construct`, `type_Case` and the two fixpoint cases.

`typecheck_closed` now COMPILES, with three new pieces behind it.
`ctx_inst_length` of `PCUICTyping.v` says that a saturated node's arguments count
its telescope's assumptions, since the walk consumes one per assumption and none
per let. `closedn_args_of_ctx_inst` of `Conversion/PCUICClosedConv.v` reads the
arguments' closedness straight off the walk, which is all `type_Ind` needs beside
its type being a sort. `closedn_cstr_node_indices` closes `type_Construct`: each
declared index at the instance passes through `closedn_expand_lets_eq` at the
closed telescope down to `context_assumptions` many variables, and `closedn_subst0`
with `List.rev args` finishes it, the lengths matching by `ctx_inst_length`. The
case rule's motive application is a COMPUTED spine, so `closedn_app_spine` closes
it where a `forallb` over a plain list used to.

Further down the file, `declared_minductive_closed_arities` and
`declared_constructor_closed_gen_type` are gone with `arities_context`,
`declared_constructor_closed_type` loses the substitution of the block's
inductives because the stored type is closed, and the constructor closedness
statements drop the `#|ind_bodies mdecl|` they carried.

`Typing/PCUICClosedTyp.v` now COMPILES in full. The last two pieces were
`term_closedn_list_ind` and `term_noccur_between_list_ind`, the custom induction
principles over a closed term, and both changed in the same three ways. A
saturated node hands out one hypothesis per ARGUMENT, so `tInd` and `tConstruct`
take `args : list term` with `All (P k) args`, discharged by the same list walk
`tEvar` already used. A projection's parameters are the arguments of the
saturated `tInd` its scrutinee's type is, so they are plain terms with
`All (P k) pars` rather than annotations. And a let and an application now record
four terms each rather than three, so the leading conjunct of the boolean test
splits once more, which is four further goals the introduction pattern leaves
open. `term_noccur_between_list_ind` had never been ported at all, since nothing
before this file forced it: its statement was still in the unannotated syntax
down to `tApp t u` and `mfixpoint term`, and it now mirrors
`term_closedn_list_ind` clause for clause with the extra window argument.

`Conversion/PCUICOnFreeVarsConv.v` compiles with the two saturated nodes added
to each induction over a term and a projection's parameters walked like an
evar's arguments. The only judgement call was in `rename_ext_cond`, whose
generic block is selected by GOAL NUMBER: two goals more now stand before the
case, so `1-6,8,11` becomes `1-8,10,13`.

`Conversion/PCUICOnFreeVarsSpec.v` compiles, and it is the first file where the
annotated syntax changes what has to be PROVED rather than how. Three things
came out of it.

`it_mkLambda_or_LetIn` threads the body's TYPE along with the body, because an
annotated `tLambda` records its codomain, so its openness lemma takes that type
as a third premise and rests on two new steps: `on_free_vars_mkLambda_or_LetIn`,
which says a let records the body before the body's type and a lambda the other
way round, and `on_free_vars_type_of_lambda_or_LetIn`, which says the type the
fold threads is open one binder lower.

A match's type is the motive APPLIED to the indices and the scrutinee, and the
spine of that application is COMPUTED from the predicate context, so its
annotations are open exactly when the context, the type the walk ends at and the
arguments are. That is `closedn_app_spine`, and reading it in the openness
statements needs the bridge `closedn n t = on_free_vars (shiftnP n xpred0) t`
(with its list and context versions), which is what `open_case_type` is built
from. `case_open_facts` now returns the predicate context's openness and its
length in place of the motive's openness, since those are what the spine needs.

A constructor node's type is no longer a declared type at an instance: its
indices are the declared ones under the substitution its arguments make. So
`cumulSpec0_is_open_gen` gained one hypothesis, that a declared inductive's
declaration is closed, from which `closed_ind_closed_cstrs` and
`closedn_cstr_node_indices` close the node's type; at the instantiation site it
is `declared_minductive_closed`. The walk `cumul_ctx_inst` needed a length
lemma, `cumul_ctx_inst_length`, which belongs beside `cumul_ctx_inst_All2` in
`PCUICCumulativitySpec.v` and is stated in the consumer for now so that the
whole ported prefix does not have to be rebuilt for it.

`Conversion/PCUICRenameConv.v` compiles. Four things moved in it, and one is a
warning about tactics rather than about the syntax.

A spine is a list of ANNOTATIONS, so `rename_mkApps` and
`decompose_app_rec_rename` map `map_annot_shift rename shiftn` over it, and
`isConstruct_app` is a test on the head constructor alone, since a constructor
node is fully applied and never hides under a spine.

`inds` is gone, so `rename_inds` is deleted; `rename_constructor_body` maps only
the parameters' length, and `rename_cstr_args` and the last step of
`rename_cstr_branch_context` shorten accordingly, the latter losing the
substitution of the block's inductives entirely.

`mkLambda_or_LetIn` threads the body's TYPE and that type's sort, so
`rename_mkLambda_or_LetIn` carries them, `rename_type_of_lambda_or_LetIn` says
the type the fold threads commutes with a renaming, and the `it_` versions peel
the fold with `it_mkLambda_or_LetIn_app` rather than by simplification. The
`mkProd` version needs one step more: the sort the walk accumulates is
`sort_of_prod_or_LetIn`, which reads the declaration's own sort.

The tactic warning: rewriting with the POINTWISE equality
`shiftn 1 (shiftn k f) ≐1 shiftn (S k) f` drags in setoid rewriting and ran a
compile of this file past nine minutes and eight gigabytes. The shift identity
is now `rename_shiftn_S`, an equation between two renamings, and even that has
to be given its arguments explicitly, since the repeating form `rw !` of the
rewrite loops.

`Conversion/PCUICInstConv.v` compiles. Most of it mirrors the renaming file, and
one thing in it is new.

The new thing is a substitution commuting with a COMPUTED spine. A match's type,
and a branch's type, are applications whose annotations `app_spine` computes from
the telescope the head's type presents, so instantiating one instantiates the
telescope, the type the walk ends at and the arguments. `inst_app_spine_tel`
mirrors `closedn_app_spine_tel` step for step, since both turn on the same two
depths: a declaration's type at 0 and the residual product under the node's own
binder at 1. `it_sort_of_prod_rev_mapi` says the sorts the walk accumulates read
only the declarations' own sorts and whether they are lets, neither of which a
substitution changes, and `inst_app_spine` is the corollary over a context. The
telescope maps moved up from the end of the file, since the spine walks a
telescope.

`inst_case_branch_type` is where that is used, and two further things come out of
it. Its indices need no substitution of the block's inductives at all: each
declared index is closed under the parameters and the constructor's arguments, so
the substitution passes straight through on both sides, with
`closedn_expand_lets_eq` supplying the closedness. Its scrutinee is a saturated
constructor node whose arguments are the lifted parameters followed by
`to_extended_list` of the constructor's own arguments.

The two guard checks get shorter, for the reason `PCUICCumulativitySpec.v`
already records: `check_one_fix` and `check_one_cofix` MATCH the type rather than
decomposing an application, since an inductive type is a fully applied node, so
`inst_check_one_fix` and `inst_check_one_cofix` end in a case on that type.
`decompose_prod_assum_mkApps` becomes `decompose_prod_assum_tInd` for the same
reason, and `isConstruct_app_inst` collapses to a case on the term.

### What the direct induction needs, measured rather than guessed

[`PCUICConversionBoundary.v`](pcuic/theories/PCUICConversionBoundary.v) is the new
development, placed right after `PCUICCumulSize.v` so that it compiles today, and
written with no import beyond what the port has reached. It has one lemma per
rule, taking the rule's premises and the conversion boundaries of its recursive
premises. `cumul_typing` is deliberately not stated yet.

Proved outright, with nothing but the ported prefix: the four structural rules,
proof irrelevance, both eta rules, the cofix-under-case rule, the sort rule, and
the REDEX of every computation rule, which is the left endpoint of beta, zeta,
delta, rel and both iotas. The redex cases are one application of the matching
`type_*` rule to premises the rule already carries, with no inversion and no
injectivity, which is the annotation's payoff in its clearest form. Two universe
facts about `Sort.super` are local copies, because `PCUICWfUniverses.v` is the
132nd file of the build and they are two lines each.

`conv_boundary_App` is the archetype of what is left, and it closes with exactly four
inputs, none of them from normalization:

1. context conversion for typing, to move the codomain from the left domain to
   the right one (`Typing/PCUICContextConversionTyp.v`);
2. substitution for typing, to sort the conclusion's type
   (`PCUICSubstitution.v`);
3. substitution congruence for `cumulSpec0`, to convert the right endpoint's own
   type to the conclusion's (`Typing/PCUICSubstCongr.v`);
4. `lift_typing typing Σ Γ (j_vass_s na A sA)`, the binder's judgement, which
   `cumul_App` now carries.

The fourth was a finding, and it is fixed rather than paid for. `type_App` does
not need the binder's relevance, so `cumul_App` did not carry it; but SORTING the
right node's product by `type_Prod` does need it, and `wf_local` stores a
declaration's sort existentially, so the relevance cannot be read back off the
context. `cumul_App` therefore gained the premise, which its two sibling
congruences `cumul_Prod` and `cumul_Lambda` already had. The alternative, sorting
the left product by the typing boundary and inverting it, would have pulled in
`PCUICValidity.v` and an inversion lemma for one premise.

So the answer to what the direct induction costs is: the block from
`Conversion/PCUICWeakeningEnvConv.v` through `Typing/PCUICSubstCongr.v`, and
nothing beyond it. That is 18 files. `PCUICValidity.v` is not needed, and neither
are `PCUICWfUniverses.v`, `PCUICSortedInjectivity.v`, `PCUICBoundedEndpoint.v`,
`PCUICBoundedIota.v`, `PCUICBoundedProj.v` or any part of the normalization
layer. Porting that block, checking `conv_boundary_App`'s hypotheses off as each file
lands, is the work between here and the proof.

### The block, started 2026-09-25

Seven more files compile. `Conversion/PCUICWeakeningEnvConv.v` needed the three
patterns of the saturated pass and nothing else: a node's variance is compared at
the length of its own arguments and the arguments carry an `All2` beside it, and
the predicate's two blocks and a projection's parameters are lists of plain terms,
so the tactic that peeled an annotation's three fields is gone from them.
`Syntax/PCUICViews.v` and `Syntax/PCUICNamelessDef.v` are the two definition
files that the annotated pass left aside; the views on a constructor gain the
argument list, and `nameless` and `nl` descend into it.
`PCUICContextSubst.v`, `Syntax/PCUICRenameDef.v`, `Syntax/PCUICInstDef.v` and
`PCUICGuardCondition.v` needed no change at all.

`Typing/PCUICWeakeningEnvTyp.v` is the next file, and it is where the arities
environment comes due. `on_global_decl_impl_full` of `EnvironmentTyping.v` now
takes a second premise,

    forall mdecl Γ j, d = InductiveDecl mdecl ->
      P1 (arities_env Σ kn mdecl) Γ j -> P2 (arities_env Σ' kn mdecl) Γ j

because a constructor's type, arguments and indices are typed there.
`weakening_on_global_decl_gen` has to discharge it from
`weaken_env_prop_gen R P`, which asks for `wf` of BOTH environments and for
`R` between them. Neither is at hand: the premise is stated without access to the
`on_global_decl` hypothesis, so nothing in scope justifies the well-formedness of
the arities environment, and `R` has to be shown preserved by adding the same
declaration to both sides.

### The arities premise is the wrong shape, found 2026-09-25

Handing `on_global_decl_impl_full` the block's own derivation, which was the
planned fix and would have been a change in `common`, does NOT work, and neither
does strengthening `weaken_env_prop_gen` with an arities clause. Both were tried.
The obstruction is at the ONE call site of `weakening_on_global_decl_gen`.

`weakening_env_gen_lookup_on_global_env` walks down the environment and invokes it
with `Σ` the PREFIX at which the block was checked, where `kn` is fresh, and `Σ'`
the whole environment, which already declares `kn`. So

* `arities_env (Σ, φ) kn mdecl` is well formed, since `kn` is fresh in the prefix,
* `arities_env (Σ', φ) kn mdecl` is NOT, since adding the block's arities to an
  environment that already declares the block shadows its own declaration and
  `fresh_global kn Σ'` fails.

A typing-like `P` cannot be carried to an ill-formed target by ordinary weakening,
which needs `wf` of the target, so `weaken_env_prop_typing` stops being provable,
and strengthening the property only moves the failure there.

What the use actually wants is

    P1 (arities_env Σ kn mdecl) Γ j -> P2 Σ' Γ j

from the arities-extended prefix straight to the FULL environment, because `Σ'`
already declares the block with its constructors. That is not a weakening along
`extends` at all: the arities declaration is REPLACED by the full one rather than
extended. It is exactly the obligation this plan flagged when the fully applied
nodes landed, and it is a design question about the shape of
`on_global_decl_impl_full`'s arities premise, so it is left for review rather than
guessed.

### The restatement, 2026-09-25

The premise's SHAPE cannot change, because it is forced by the conclusion:
`on_global_decl P2 Σ'` has `P2 (arities_env Σ' kn mdecl) [] _` as its `on_ctype`
field. So no change in `common` helps, and the earlier note about one is wrong.
What is restated is where the premise is DISCHARGED. `PCUICWeakeningEnv.v` gains a
named property,

    weaken_arities_prop_gen R P :=
      forall Σ Σ' φ kn mdecl, wf Σ -> wf Σ' -> R (Σ, φ) (Σ', φ) ->
        forall Γ j, P (arities_env (Σ, φ) kn mdecl) Γ j
                    -> P (arities_env (Σ', φ) kn mdecl) Γ j

kept SEPARATE from `weaken_env_prop_gen` rather than bundled into it, because it
does not follow from it and is not always available, and bundling it makes
`weaken_env_prop_typing` unprovable. `weakening_on_global_decl_gen` takes it as a
hypothesis and discharges the arities premise from it, and it is threaded through
the `weakening_on_global_decl_*` and `weakening_env_*_lookup_on_global_env`
families. A `P` that does not read the environment satisfies it exactly as it
satisfies the ambient clause, which is the only instance anything before
`PCUICValidity.v` needs. For `lift_typing typing` it is the open obligation, now
stated once under a name instead of blocking a file.

`Typing/PCUICWeakeningEnvTyp.v` COMPILES, with the obligation as the hypothesis of
a section holding the `on_declared_*` corollaries, so it shows in the type of each
of them until it is proved. `weaken_arities_prop_gen_mono` makes one hypothesis at
`extends` serve the `extends_decls` and `strictly_extends_decls` variants the
`declared_*_inv` family asks for. The mechanical repairs are done too:
`on_constructor` names the block, `on_cargs` lives in the arities environment and
over the parameters alone, and the predicate's walk is `cumul_ctx_inst_wk` like
the two saturated congruences'.

The obligation is PROVED, by weakening along lookup agreement. `lookup_agree`
asks for the four things the weakening of typing actually uses about an extension,
`weakening_env_all` runs on it with nothing asked of the target, and
`weakening_env_typing` keeps its `extends` interface through
`extends_lookup_agree`. `guard_extends` moved to the same relation, which widens
that axiom and is recorded in [`TO_REVIEW.md`](TO_REVIEW.md) with the rest.
`weaken_arities_prop_typing` is a theorem and the `on_declared_*` family no longer
carries it. `Print Assumptions` on it shows only the two guard axioms and the Rocq
primitive types.

Once it is proved, `PCUICBoundedEndpoint.v`, `PCUICBoundedIota.v`,
`PCUICBoundedProj.v` and the injectivity input of `cumul_typing` all leave the
dependency graph of Property 1, which is a large part of what the port would
otherwise have to carry, and `cumul_typing` should move out of the normalization
block of `Conversion/` to just after `PCUICValidity.v`.

### Renaming is ported, and `type_App` gained a premise, 2026-09-25

`Typing/PCUICRenameTyp.v` compiles, which carries the simultaneous renaming of
typing and typed conversion through all forty of their rules. Six files of the
block remained after it, and four of them are now done as well:
`Typing/PCUICWeakeningTyp.v` needed no change at all, `PCUICSubslet.v` needed
the sort each declaration of a substitution list records, `PCUICSubstitution.v`
needed it in its two one-declaration corollaries, and
`Typing/PCUICInstTyp.v` follows the renaming file rule by rule, with the same
three commutation lemmas restated for substitutions. What is left is
`Typing/PCUICContextConversionTyp.v` and `Typing/PCUICSubstCongr.v`.

The decision the first of them forced has been taken and is recorded in
[`TO_REVIEW.md`](TO_REVIEW.md): `wf_local` now types a declaration AT the sort
the declaration records, and `type_local_ctx` and `sorts_local_ctx` do the same
for a declared context, since `All_decls_alpha_pb` compares two declarations'
types at the sort they share and `cumul_ctx_pb_refl` builds that comparison out
of a bare `wf_local`. The change is two constructor premises and one
abbreviation in `common/theories/EnvironmentTyping.v`; what follows it in the
ported prefix is small and mechanical, since a proof that used to weaken a
sorted judgement with `lift_sorting_forget_univ` now passes it as it is, and a
proof that built one out of `wf_local` now reads the sort off the declaration
(`PCUICTyping.v`'s size lemma, the two context walks of
`Conversion/PCUICClosedConv.v`, and the twenty-three `forget_univ` calls of the
two substitution files).

One premise had to be added on the way, and it is the typing counterpart of the
finding that `cumul_App` already paid for. `type_App` took
`Σ ;;; Γ |- A : tSort sA`, and its codomain premise lives in
`Γ ,, vass na sA A`; transporting that premise along a renaming means rebuilding
that declaration in the target context, which needs the binder's RELEVANCE, and
`wf_local` stores a declaration's sort existentially, so the sort it hands back
is not the `sA` the node records. Identifying the two is unicity of typing, a
theorem about the annotated syntax rather than something available in the middle
of the substitution layer. So the premise is now
`lift_typing typing Σ Γ (j_vass_s na A sA)`, as in `type_Prod`, `type_Lambda` and
`cumul_App`. It cost one field in each of the two induction principles, the two
size measures and `typing_cumulSpec0_ind`, and nothing else in the ported prefix:
`PCUICConversionBoundary.v` had the judgement at hand at both of its uses. The same
premise is what substitution and weakening will need, so the four remaining
binder-crossing files get it for free. It is recorded in
[`TO_REVIEW.md`](TO_REVIEW.md).

Three lemmas were factored out of the renaming proof, and each is the shape the
rest of the block should expect for a saturated node. `rename_cstr_node_type`
says that a constructor node's declared type commutes with a renaming, because
the declared indices are closed under the telescope the node's arguments fill, so
only the arguments move; the length hypothesis it needs is read off the walk with
`ctx_inst_length` or, for a congruence, with the `cumul_ctx_inst_length` that had
to be added beside it. `rename_case_motive` and `rename_case_type` do the same
for a match, whose type applies the motive to a spine COMPUTED by `app_spine`, so
renaming it renames the motive, the telescope the spine walks and the arguments.
`rename_app_spine`, the renaming version of `inst_app_spine`, lives in
`Conversion/PCUICInstConv.v` because the bridge from renamings to substitutions
does, which is why `Typing/PCUICRenameTyp.v` now imports that file and writes
`PCUICCases.inst_case_predicate_context` for the definition its lemma of the same
name shadows.

`closedn_app_spine` is the first lemma about a COMPUTED spine, and it is the
shape to expect for the rest of the port. An application's annotations are not
given but computed by `app_spine` from the telescope the head's type presents,
so a node built that way is closed exactly when that telescope, the type it
ends at and the arguments are. The proof is an induction on `app_spine_tel`,
which walks the telescope outermost declaration first carrying the arguments
taken so far, one per consumed declaration; it substitutes those at depth 0
into a declaration's type and at depth 1 into the residual
`it_mkProd_or_LetIn`, because the residual lives under the node's own binder,
and those are exactly the two depths `test_annot_k` asks about. The invariant
that makes it go through therefore mentions the LENGTH of that substitution
and no other offset. It lives in `Syntax/PCUICClosed.v`, not beside
`app_spine` in `Environment.v`, because it is the first file where both
`app_spine` and `closedn_it_mkProd_or_LetIn` are in scope.

`PCUICEquality.v` is the file where the annotation's own rule is written
down, and it is written as follows. An annotation is DUPLICATED data, so
`eq_annot` compares two annotations field by field, at the same relations, and
`eq_spine` lifts that to a spine; `eq_predicate` gains the predicate's sort and
compares its two spines that way, and `eq_mfixpoint` compares the sort a
definition records. In the congruences, a duplicated field is compared at
`Conv` and a genuine subterm keeps the comparison's own `pb`. The one place
where a SORT follows `pb` is a product's codomain sort: under cumulativity a
larger codomain is typed at a larger sort, so demanding `Conv` there would
rule out `tProd na sA Type2 A Type1 <= tProd na sA Type3 A Type2`.
`eq_spine_sym_on` and `eq_spine_trans_on` carry symmetry and transitivity of a
spine from the induction hypotheses `on_annot` hands out, and every congruence
proof in the file goes through them.

The rest of the file follows the same shape. The `_impl`, `_empty_impl` and
flip families carry a spine field by field, at the relation the node compares
that field at, which the local tactic `spine_impl` does once for all three
places a spine occurs: a predicate's parameters, a predicate's indices and a
projection's parameters. The lifting and substitution lemmas go through
`map_annot_k`, which reaches an annotation's codomain under ONE binder and its
domain and argument at the current depth, so the induction hypotheses
`on_annot` hands out are used at two depths. The `mkApps` lemmas take
`eq_spine` where they took an `All2` on plain terms, and the two inversions
build the annotation they hand back out of the application node the comparison
exposes, which is why they solve the equation `t = mkApps u' l'` FIRST: that
equation is what determines the annotation. The `it_mkProd_or_LetIn` and
`it_mkLambda_or_LetIn` lemmas take the sort, and the type, that those builders
now thread; since two compared declarations record the SAME sort, the sort the
fold threads stays equal on both sides, while the type does not and is
compared. `eq_decl_upto_gen` compares that shared sort by equality for the
same reason.

`Syntax/PCUICPosition.v` is where the annotation shows up as DATA rather than
as a relation, and the port is the same list of terms three times over. A
`choice` gains one constructor per term an annotated node carries: `app_dom`
and `app_cod` beside `app_l` and `app_r`, `lam_cod` beside `lam_ty` and
`lam_tm`, `let_ret` beside the let's three other terms. A spine is a list of
annotations, so a choice into one takes an index AND an `annot_choice` saying
which of the annotation's three terms is meant; `case_par`, the new
`case_pind` and the new `proj_par` all have that shape. Stack entries follow:
`App_l` carries exactly one `app_annot`, which is why `decompose_stack` returns
a spine and `zipc_appstack` still reads `zipc t (appstack args ρ) = zipc
(mkApps t args) ρ`, and a hole in a spine is an `annot_hole`, one annotation
with one of its three terms missing. `zipx` and `zippx` take the type and the
sort that `it_mkLambda_or_LetIn` threads.

Two things in that file were rewritten rather than extended. `posR_Acc` used to
carry one `assert`ed accessibility lemma per choice, which the annotation would
have turned into twenty-five; it now goes through `Acc_posR_cons`, which says
that accessibility travels down any choice OTHER than `app_l`, and
`Acc_posR_app_l`, which is the one case where a position can move sideways, to
the argument. And `positionR` is unchanged: `app_r` is still the only choice
ordered above `app_l`, and the annotation's own terms are left unordered
against everything, since the machine that uses this order descends into a
head and then into arguments and never into the product an annotation
duplicates.

`Syntax/PCUICUnivSubst.v` is small, and the one thing it forces is a MOVE. A
universe substitution now has to reach the sort a binder node records, so
`it_mkProd_or_LetIn`, which threads a sort, only commutes with it once
`subst_instance` is known to commute with `Sort.sort_of_product`, and that is a
fact about universes that used to be needed only in
`Conversion/PCUICUnivSubstitutionConv.v`. `subst_instance_universe_sup` and the
three lemmas built on it therefore move to `PCUICUnivSubst.v`, the first file
in build order that needs them, and are deleted from the conversion file, which
imports it. The two `it_mk..._or_LetIn` lemmas gain the sort, and the lambda
one gains the type as well and moves after `subst_instance_subst`, since a let
declaration substitutes its body into the type the fold threads.

`Syntax/PCUICViews.v` is the views on an application, and the annotation makes
one shape change: the thing an application applies is no longer a term but a
whole [app_annot], so `fix_lambda_app_view` is indexed by `term -> app_annot`
and every `tApp t a` in it becomes `mkApp a t`. The recursion that walks a
spine goes down the SIXTH argument of `tApp` and extends the spine with the
node's own annotation.

`PCUICSigmaCalculus.v` is the σ-calculus, and the annotation touches it in one
place and one place only: `map_annot_shift`, the analogue of `map_annot_k` for
a shift-indexed map, which reaches an annotation's codomain under ONE binder
and its domain and argument at the current depth. `rename` and `inst` gain it
for a projection's spine, `map_predicate_shift` gains it for the predicate's
two spines and carries the predicate's sort, and every composition lemma then
has to compose at TWO shift levels instead of one, which is the single shape
that recurs through the file. Three lemmas that mix a shift-map with a plain
`map_predicate` had to take the annotation map and the sort map explicitly,
since a plain `map_predicate` now takes five functions; they have no consumer
anywhere in the tree, and restating them was preferred to deleting them.
`it_sort_of_prod_fold_context_k` is new: the sort `it_mkProd_or_LetIn` threads
reads only a declaration's own sort and whether it has a body, and
`fold_context_k` changes neither, which is what makes
`expand_lets_it_mkProd_or_LetIn` go through with one sort on both sides.

`Syntax/PCUICClosed.v` repeats one shape throughout: a spine is tested with
`test_annot_k`, which reaches the annotation's codomain ONE binder down, so
every induction feeds its hypothesis at `S k` there and at `k` for the domain
and the argument. The same `S k` appears six times over in each induction on
terms, once for each field an annotated node puts under a binder: a product's
codomain, a lambda's codomain and body, a let's body and its type, and an
application's codomain.

`Syntax/PCUICOnFreeVars.v` is the free-variable predicate, and it shows the
same shape as the closedness one at a different index: `on_free_vars` tests an
annotation's codomain at `shiftnP 1` and its domain and argument at the ambient
predicate, exactly as `test_annot_k` tests the codomain one binder down. The
named form `on_free_vars_annot` is definitionally what the fixpoint inlines, so
lemmas may be stated with either. `term_on_free_vars_ind`, the hand-written
induction principle that mirrors the fixpoint, gains an `on_annot_pred` case
for each spine, which is the induction hypothesis for the three terms of one
annotation with the codomain one binder in.

Two shapes recur in what is done so far and are worth expecting. Where a proof
recursed on the function of an application it now recurses on the SIXTH
argument of `tApp`, so the induction hypothesis to use moves from the first
term argument to the third. And where `noconf` or `inversion` takes an
application node apart, the two annotations come back field by field and have
to be put together again, which goes through because `app_annot_` is a
primitive record.

### A third structural blocker, found 2026-09-24

The spike found two: `mkApps` cannot keep its type, and contexts have to carry
sorts. Both are now dealt with. Carrying out the port finds a third, in
`common/theories/EnvironmentTyping.v`, and it is the one that decides how the
`pcuic` half is written.

**An application spine can no longer be built from a list of terms.** With
`tApp` annotated, the annotation of each node is the product the head's type
presents at that step, so writing `mkApps f args` requires the type of `f`.
`cstr_concl` is the case that shows it: it builds
`mkApps (cstr_concl_head mdecl i cdecl) (to_extended_list_k ind_params _ ++ cstr_indices cdecl)`,
and neither `to_extended_list_k`, which produces `tRel`s, nor `cstr_indices`,
which is a `list term` field of `constructor_body`, carries an annotation.
`positive_cstr_arg` and `positive_cstr` have the same shape, with
`All (closedn #|Γ|) l` over a spine that is now a `list app_annot`, whose
fields the generic functor cannot even project, since the `Term` signature
declares `app_annot` abstractly.

There were two ways out, and the choice was made twice. Storing the
annotations in the declarations was tried first and has been REVERSED; the
spines are computed. The record of both is worth keeping, because the reason
the first answer was wrong is a distinction that recurs.

*Compute the annotations.* The first attempt at computing read each node's
annotation off the head's TYPE, walking its product chain. That does not work:
the chain contains `tLetIn` for let-parameters, so the walk has to
zeta-reduce and the recursion is not structural in the type.

*Store the annotations.* Make `cstr_indices` a `list app_annot` and let the
declaration carry the annotated spine, with `cstr_eq` relating it to
`cstr_type` as it already does. Nothing has to be computed, and the generic
functor only needs `aa_arg : app_annot -> term` in the `Term` signature to
state closedness of the arguments. The cost is that every producer of a
`constructor_body` now produces annotations.

Storing was chosen first, and then abandoned, because it cannot cover every
spine: `case_branch_type_gen` applies the predicate `ptm` to the indices and
the constructor application, and `ptm` is a parameter of that definition
rather than a field of anything in the global environment. A builder was
needed anyway, so the stored spines went.

What computes is `app_spine \Gamma s T args`, in `Environment.v`: it
annotates the application of a head of type `it_mkProd_or_LetIn \Gamma s T` to
`args` by walking the TELESCOPE, outermost declaration first, carrying the
arguments taken so far. A let declaration consumes no argument and puts its
body into that substitution, which is the zeta step, and the recursion stays
structural in the telescope. Walking a context is not walking a type, and that
is the whole difference: the context is given, so the zeta steps are
substitutions rather than a descent through an unknown term.

`cstr_indices` is a `list term` again, `cstr_param_spine` and
`ind_param_spine` are gone, and `cstr_concl` reads its annotations off
`ind_params ,,, ind_indices`, which `ind_arity_eq` says is the telescope of
`ind_type`; no lifting is needed there because an arity is typed in the empty
context. The `Term` signature carries `mk_app_annot` beside `aa_arg`,
`map_annot_k`, `test_annot_k` and `subst_instance_annot`, since the functor
now builds annotations as well as projecting, moving and testing them.
`map_annot_k` and `test_annot_k` take a de Bruijn depth because the codomain
of an application node lives under one binder while its domain and argument do
not.

The rule to apply when a new spine appears: if the telescope is available as a
context, compute it; store only what a typing rule's node must carry, which is
what the criterion below fixes.

### The criterion that fixes the shape, settled 2026-09-24

The criterion is not that every variable occurring in a node's TYPE occurs in
the node, which is too weak. It is that **every variable occurring in the
PREMISES and in the typing CONCLUSION of the node's rule already occurs in the
node**. Nothing a rule speaks about is then existentially quantified, so
inverting a typing derivation returns the node's own data rather than whatever
the derivation happened to use.

The application rule also changes, and the change is what makes the criterion
land on the spiked shape. `type_App`'s paranoid premise

```text
    Σ ;;; Γ |- tProd na A B : tSort s
```

is replaced by the two primitive premises it is built from,

```text
    Σ ;;; Γ |- A : tSort sA
    Σ ;;; Γ ,, vass na sA A |- B : tSort sB
```

which is where `sA` and `sB` come from. Under the old premise the criterion
would have asked for `na`, `A`, `B` and the single sort `s` of the product;
under the primitive pair it asks for `na`, `sA`, `sB`, `A` and `B`, which is
exactly `tApp na sA sB A B f a`. The earlier reading of the criterion, which
looked only at the conclusion type `B {0 := a}` and so asked for `B` alone,
was wrong, and the question of narrowing the annotation is closed: the spiked
shape is the right one.

Applied node by node the criterion gives:

| node | what the rule speaks about | carried |
|---|---|---|
| `tProd` | `sA`, `sB` from the two sorting premises | `tProd na sA sB A B` |
| `tLambda` | `sA` from the domain's sorting, `sB` and `B` from the conclusion `tProd na sA sB A B` | `tLambda na sA sB A B t` |
| `tLetIn` | `sB` from the sorting inside `j_vdef`, `T` from the body's typing | `tLetIn na sB b B t T` |
| `tApp` | `na`, `sA`, `sB`, `A`, `B` as above | `tApp na sA sB A B f a` |
| `tProj` | `u` and `args` from the scrutinee's typing, AND the sort `s` of the instantiated projection type | `tProj p u params c`, plus `s` |
| `tCase` | `ps` and `indices` from `type_Case` | the predicate, plus `ps` and the indices |

The last two rows are done. `tProj` records the sort of the instantiated
projection type, `projection_body` gains `proj_sort` so `projs` can supply one
per projection, and the predicate gains `psort`, pinned by a `sort_eq` field of
`case_side_conditions` the way `indices_eq` already pinned the indices, which
this tree carries on the node already. Because the rules type their scrutinees
at `mkApps (tInd ...) args`, the projection's parameter list and the
predicate's `pparams` and `pindices` are all `list app_annot`; `app_annot`
therefore moves ahead of `term` as `app_annot_`, parameterised by it.

### Order of work, and why it is atomic

The rule decoration (points 1 to 3) does not touch `term`, and it alone
removes all four inputs. It changes `PCUICCumulativitySpec.v`, the size
measure in `PCUICCumulSize.v`, the several full induction principles over
`cumulSpec0`, and every site that constructs those three rules. That is
bounded and should be done first.

The `tProj` annotation is a separate, larger, and strictly atomic change: 225
occurrences of `tProj` across 53 files, and changing a term constructor's
arity breaks every `match`, so the tree has no compiling intermediate state
and every attempt costs a full rebuild from `PCUICAst.v`. It is worth doing
for the reason above, that it makes `type_Proj` syntax-directed and deletes
the existential instance and parameter list from every projection inversion,
but it should follow the rule decoration rather than precede it.

### Decoration 3 is done, 2026-09-24

This decoration has since been superseded: `cumul_cofix_case` is gone from
`cumulSpec0` altogether, since the premises recorded below were in truth the
statement that the rule's redex does not exist. The rest of this section is
kept for the cascade it measures, which the removal retraced in reverse.

The third of the three decorations, `cumul_cofix_case`, is carried out on
branch `rule-decoration`, and `make pcuic safechecker` passes on it. The rule
takes the reduct's typing beside the redex's, as `cumul_beta` and `cumul_delta`
already did. `PCUICCumulSize.v` measures the maximum of the two typing sizes,
so the measure still dominates both premises, and the three full induction
principles carry the premise.

The cascade came out the size the plan predicted, and in the two halves it
predicted. The transport proofs, `PCUICRenameTyp.v`, `PCUICInstTyp.v`,
`PCUICUnivSubstitutionTyp.v`, `PCUICWeakeningEnvTyp.v` and
`PCUICContextConversionTyp.v`, transport the new premise exactly as they
transport the old one, three of them by repeating one bullet and two of them
with no change at all. `PCUICOnFreeVarsSpec.v` needed only a binder.

The payoff is in `Conversion/PCUICCumulTyping.v`. The cofix-under-case goal is
now closed by the `split; assumption` catch-all that already closed
reflexivity and the eta rules, so its case disappears from `cumul_typing_step`
and `CoFixCaseRhsStatement` leaves the section entirely.
`cumul_typing_of_normalization` no longer feeds it `deep_cofix_case_rhs`.

The obligation moved to the two sites that BUILD the rule, which is the
completeness direction, as the cost section says.
`Conversion/PCUICConvCheckSound.whred1_cumulSpec_gen` and
`Conversion/PCUICAlgoConvReduction.head_sound_gen` take
`CoFixCaseRhsStatement Σ` as an explicit premise and apply it at the one
instance the rule needs. From there it is threaded up through
`whred1_cumulSpec`, `O2_whred1_cumulSpec`, the two `O3_` interfaces,
`head_sound`, `sound_from_residues`, `head_sound_from_product_paths`,
`sound_from_product_paths`, `sound_from_deep_injectivity` and the
`CoherentSoundness` section of `Conversion/PCUICAlgoConvInversion.v`. It is
discharged at the closed end, where normalization is available: both
`head_sound_closed` and `sound_closed` supply `deep_cofix_case_rhs hIndLF`.
`sound_closed_of_residues` keeps its old signature, since it now routes
`hCoFixCase` to soundness rather than to conversion boundary.

`checkclosure.py` does not flag the new hypothesis, because the two assuming
files are upstream of `Conversion/PCUICCoFixCaseTyping.v`, where the statement
is proved. That is the honest position: the premise cannot be discharged at
the layer that now carries it, and it is discharged one layer out.

Decorations 1 and 2 are done, 2026-09-25, on top of the fully applied nodes.
`cumul_iota_rel` and `cumul_proj` each carry a `ctx_inst` of the constructor
node's arguments over the constructor's telescope, at the instance the CONSUMER
records (the predicate's for iota, the projection node's for a projection), and
an equation saying that the constructor node's declared type at that instance is
the type the scrutinee is used at. The three files that state the two relations
and measure them, `PCUICCumulativitySpec.v`, `PCUICTyping.v` and
`PCUICCumulSize.v`, compile with them; what forces each premise is recorded in
[`TO_REVIEW.md`](TO_REVIEW.md).

Saturating the nodes made those premises cheap to state: a `ctx_inst` of plain
terms over a declared telescope, the same shape `case_side_conditions` already
carried, where the spine formulation this section anticipated would have had to
compare annotations. `type_Proj` carrying the parameter subslet is not done and
is no longer needed for `cumul_typing`, since `cumul_proj` carries the walk
itself.

### The block is ported, 2026-09-26

`Typing/PCUICContextConversionTyp.v` and `Typing/PCUICSubstCongr.v` compile, so
the whole eighteen-file block from `Conversion/PCUICWeakeningEnvConv.v` through
`Typing/PCUICSubstCongr.v` is ported, and with it all three inputs `conv_boundary_App`
takes as hypotheses. The two files cost three more rule decorations, all of one
kind, and each is recorded in [`TO_REVIEW.md`](TO_REVIEW.md).

The kind is this. An annotated node carries data that a substitution MOVES, so
the congruence for that node has to compare the two sides' copies of it, and that
comparison can only come from an induction hypothesis, which only a typing
premise supplies. Every annotation a node carries therefore has to be TYPED by
the rule that builds the node. Three annotations still failed the test:
`type_LetIn` did not sort the body's type, which `tLetIn` records; `type_Proj`
did not walk the parameters, which `tProj` records; and `on_def_type` typed a
definition's type at an existentially quantified sort, while a definition records
one. It is the same criterion that gave `type_App` the binder's judgement and
`wf_local` the declaration's sort, and it now holds at every node.

The typing boundary is not a way round it. In the `tLetIn` case it gives the SORTING of the
body's type and not the comparison of the two substituted copies, which is what
`cumul_LetIn` asks for; and going round `cumul_LetIn` through `cumul_zeta` and
transitivity leaves the two zeta reducts at `(A{0 := b}).[σ]` and
`(A{0 := b}).[σ']`, so moving one to the other's type asks for the same
comparison again.

What this bought is that the block needs nothing beyond itself, as the
measurement predicted. `Typing/PCUICSubstCongr.v` used to reach the typing boundary for the
`tLetIn` case and `PCUICWfUniverses.v` for `conv_subst0`'s `wf_sort`; it now
imports the ported prefix and nothing else. `conv_subst0` is a corollary of
`typing_subst_congr_list` at a substitution list of length one, and
`conv_subst_proj_of_ind_params`, whose other two ingredients are theorems of the
projection-typing-boundary layer, moved to `PCUICValidityFull.v` beside its sibling
`validity_proj_of_ind_params`.

`PCUICConversionBoundary.v` has moved to just after `Typing/PCUICSubstCongr.v` and
`conv_boundary_App`'s three hypotheses are DISCHARGED there rather than assumed: context
conversion for typing is `conv_boundary_dom_conv`, substitution for typing is
`substitution0`, and substitution congruence at one hole is `conv_boundary_subst0_cong`.
The file now has no hypothesis of any kind. `conv_boundary_Prod` and `conv_boundary_Lambda` are
proved on the same three, so all three binder congruences are closed.

Three small lemmas carry them. `conv_boundary_vass_conv` moves the binder's judgement to a
converted domain and, because `eq_binder_annot` is equality of relevances and
`wf_local` now types a declaration at the sort it records, to the other binder
NAME as well, which `cumul_Prod` and `cumul_Lambda` need and `cumul_App` does
not. `conv_boundary_dom_cc` builds the two facts `context_cumulativity_typing` asks for,
namely `cumul_ctx Σ (Γ ,, vass na' s A') (Γ ,, vass na s A)` and the target's
well-formedness, reading the domain's conversion right to left because
`cumul_ctx` relates the smaller context to the larger one. `conv_boundary_subst0_cong`
composes `conv_subst0` with `conv_subslet_subst_conv` at the single declaration
`[vass na s A]`, which is the two halves of substituting both an argument's
conversion and the codomain's.

What remains for `cumul_typing` is the other congruences (`cumul_LetIn`,
`cumul_Ind`, `cumul_Construct`, `cumul_Const`, `cumul_Case`, `cumul_Proj`,
`cumul_Fix`, `cumul_CoFix`) and the REDUCT of each computation rule. The three
proved congruences are the archetypes for the first group, with one wrinkle at
`cumul_LetIn`: substituting the let's body is not a `well_subst` into the other
side's `vdef`, so that case has to go through `typing_subst_congr_list2` at a
one-entry `conv_subslet2`, which is exactly what the two-context half of
`Typing/PCUICSubstCongr.v` relates. The reducts are the cases the annotation does
not give for free, and they are what `PCUICOpenStatementsCore.v` already names.

### `PCUICWfUniverses.v` measured, 2026-09-26

The remaining congruences each need one layer the port has not reached:
`cumul_Const`, `cumul_Ind` and `cumul_Construct` need
`typing_univ_instance_congr_decl`, `cumul_Proj` needs the projection-the typing boundary
layer (the right endpoint asks for `c'` at `tInd ... u args'`, and the only route
from `args` is `cumul_Ind` over the inductive's TELESCOPE while the rule's walk is
over `ind_params` alone, so it needs the record's index list to be empty, which is
an `on_declared_projection` invariant), and `cumul_Case` needs the case-predicate
layer. The first of those chains starts at `PCUICWfUniverses.v`, and running it
through the compiler rather than reading its import list gives this:

**50 of its blocks already compile, and 39 fail, but about thirty of the failures
are one cascade.** The root is the single definition `on_universes`, whose
traversal still matches `tApp` at two arguments where the annotated node has
seven. Every `wf_universes`, `wf_ctx_universes` and `on_universes` reference below
it then fails to resolve, which accounts for roughly twenty holes on its own.

A second cluster of about eleven holes is `Σ is already used`, a binder clash
between the section variable and the lemmas' own `Σ`, and is a rename.

What is left after those two is small and genuinely new: `wf_sortb` and its
`reflect` lemma, the `inds` and `arities_context` references (both moved or
renamed by the port), `closedu_mkApps` taking a `list app_annot` where it took a
`list term`, and `closedu_abstract_instance`'s `LevelExprSet.for_all_spec`
unification. So the file is a traversal repair plus a rename plus five items, not
1294 lines of rewriting, which is what the measured route predicts and the reason
to take it rather than estimating from the import list.

### A definition's sort was not moving under a universe instance, 2026-09-26

Repairing the traversal turned up a gap in the port itself rather than in the
file. `on_universes` checks a definition's `dsort`, because a definition records
the sort of its type and `on_def_type` types the type AT that sort, and the
`tFix` case of `wf_universes_inst` is then unprovable: `subst_instance` mapped an
mfixpoint with `map_def`, which carries `dsort` across untouched, so the
instantiated fixpoint still records a sort of the DECLARATION's universes.
`closedu` had the matching hole, testing a definition with `test_def`, which does
not look at `dsort` either.

Both are now the sort-aware forms, and the reasoning is the one the annotation
already applies to declarations, where `subst_instance_decl` is `map_decl_su`
with a comment saying why. Without the repair `closedu_subst_instance` is false
outright, and universe substitution for typing could not reach `type_Fix`, whose
instantiated premise has to be `dtype@[u] : tSort (dsort@[u])`. Lifting,
substitution, `closedn` and `noccur_between` keep plain `map_def` and `test_def`,
since a sort carries no de Bruijn variable. The cost is one case in five proofs
of the ported prefix (`subst_instance_lift`, `subst_instance_subst`,
`shift_subst_instance`, `rename_subst_instance`, `inst_subst_instance`) and the
three `map_def_su` counterparts of `BasicAst`'s `map_def` specifications, which
those cases rewrite with and which now sit in `PCUICAst.v`.

### `PCUICWfUniverses.v` is ported, 2026-09-26

The file compiles, `wf_types` and its three corollaries are closed, and
`typing_wf_sort` is kernel-checked on the guard-checking axiom and the primitive
types alone. It has moved in `_RocqProject.in` to just after
`PCUICConversionBoundary.v`, so the green prefix is one file longer and the chain to
`typing_univ_instance_congr_decl` now starts at
`Conversion/PCUICUnivSubstitutionConv.v`.

The twenty holes the measurement found split five ways, and the split is worth
keeping, since the same five kinds recur in every file of the chain.

Four are the traversal lemmas themselves (`on_universes_lift`,
`on_universes_subst` and their `wf_universes` corollaries), and they are done:
each case is the induction hypotheses of the node's terms, with the new
`tInd`, `tConstruct` and `tProj` argument lists closed by `solve_all` and the
predicate, the branches and the two mfixpoints walked by hand.

Five are mechanical: two `Proof using` clauses that now have to name `cf` and
`Σ`, and three `move/andP` steps on `lift_wfbu_term`, whose shape changed.

Five have a new signature rather than a new proof: `wf_universes_mkApps` and
`closedu_mkApps` because a spine is a `list app_annot`, the two
`it_mk*_or_LetIn` lemmas because both builders now thread the sorts they put on
the nodes they build, and `wf_projs` because `projs` takes the parameters and
their sorts.

Three speak about notions this branch does not have: `wf_universes_inds` and
`closedu_inds` are about `inds`, and `wf_universes_local_ctx_smash` is about
`arities_context`. A fully applied constructor names its own block instead of
binding it in a context of arities, so these three go rather than move.

The last is the environment property `wf_types`, and all eleven of its typing
cases are proved. Three things carried the first nine. `declared_*_inv`
takes a second weakening hypothesis in this branch, between the two ARITIES
environments, and for `wf_universes` it is the ambient one, since `arities_env`
adds a declaration and no universe while the levels a term is checked against
are the environment's `universes` field: that is `wf_universes_weaken_arities`,
proved by `exact`. The declared sort of an inductive comes out of the arity's own
well-formedness through `wf_universes_it_mkProd_or_LetIn_inv`, the surviving
direction of the dropped equation. And the two fixpoint cases read a
definition's recorded sort off `on_def_type`, which types the definition's type
at it.

The last two cases, the fully applied CONSTRUCTOR and the match, are the ones the
annotation changed, and they changed in the same way: the node's type is
COMPUTED from the declaration rather than read off the node, so each needs the
universes of a computed list.

For the constructor, `cstr_node_type` is the declared conclusion with the
parameters the node carries in front and `cstr_node_indices` behind, and those
indices are the declared ones at the node's instance with the arguments
substituted through `expand_lets`. One field of `on_constructor` supplies all
three pieces: `cstr_eq` presents the constructor's type as the parameters, then
its arguments, then a conclusion which is itself a saturated `tInd` node, so two
uses of `wf_universes_it_mkProd_or_LetIn_inv` give the parameter context, the
argument context and, off that node, the declared indices. Instantiating them is
`wf_universes_inst` and its context-level companion `wf_ctx_universes_inst`, and
the substitution is `wf_universes_expand_lets`, which is
`wf_extended_subst` composed with substitution and lifting.

For the match, `case_type` is the motive applied along the spine the predicate
context presents, so it needs the universes of a SPINE, which the annotation
turned into a list of `app_annot`. Three new lemmas read it:
`wf_universes_mkApps`, at the annotated shape, whose per-annotation test is
`wf_annot_universes`; `wf_universes_app_spine`, which says that the annotations
`app_spine` computes are well formed as soon as the telescope, its sort and its
conclusion are, and which is where `wf_sortb_it_sort_of_prod` and the forward
direction of the product builder are used; and
`wf_universes_it_mkLambda_or_LetIn` for the motive itself. Every input those ask
for is a premise of `type_Case`: the predicate context comes from its
`wf_local`, the return type and its sort from the return premise, the indices
and the scrutinee from the scrutinee's type. The two `closedu` tests, on the
predicate's context and on each branch's, still go through the declaration, as
in the legacy proof, and the branch one is now simply
`closedu_expand_lets_ctx`, since `cstr_branch_context` no longer substitutes
`inds`.

The chain reads exactly seven names of this file:
`Conversion/PCUICUnivSubstitutionConv.v`,
`Typing/PCUICUnivSubstitutionTyp.v` and `Typing/PCUICUnivInstanceCongr.v` use
six small universe facts (`subset_levels`, `not_var_global_levels`,
`In_subst_instance`, the two `monomorphic_level_notin_*` and `wf_sort_super`)
and `typing_wf_sort`, which is now available.

### `Conversion/PCUICUnivSubstitutionConv.v` is ported, 2026-09-26

The file compiles, and the measurement it started from is worth keeping: 99 of
its blocks compiled before anything was touched, and 35 failed. The universe
algebra, which is most of the file (valuations, constraints, satisfiability,
consistency and the `SubstUnivPreserving` instances), is untouched by the
annotation. What failed is what speaks about SYNTAX, and it failed in four
groups.

Sixteen of the 35 were two instance declarations. `UnivSubst (def A)` is
`UnivSubst (def sort term)` with `map_def_su`, and `UnivSubst (predicate term)`
takes the function for `psort` that `map_predicate` now asks for; fixing those
two lines resolved every hole that mentioned an mfixpoint or a predicate. The
same kind of change carries the DECLARATION maps: the instances for
`constructor_body`, `projection_body` and the two inductive bodies now apply the
sort function to every sort field, which is `map_context_su` for a constructor's
arguments and an inductive's parameters and indices, and `fu` for an inductive's
own sort, for the sort of its arity and for a projection's `proj_sort`. This is
the question the `dsort` repair settled one level down, and it is recorded in
[`TO_REVIEW.md`](TO_REVIEW.md) beside it.

A second group is the three context rebuilders. `map_fold_context_k` was stated
for a context of terms; it is replaced by `map_context_su_fold_context_k`, which
says that the map an instance makes commutes with the fold that rebuilds a
context as soon as it commutes on the terms, and which serves `subst_context`,
`lift_context` and, in its `mapi` form, `subst_telescope`.

A third group is four lemmas the annotation makes SIMPLER or empty.
`isConstruct_app_subst_instance` is now `destruct t`, because a constructor node
is saturated and the test reads the node instead of decomposing a spine; the two
`check_one_*` lemmas lose their spine step for the same reason;
`subst_instance_inds` goes with `inds`; and the head of an application node is
its function field, so `subst_instance_decompose_app_rec` recurses on the third
induction hypothesis.

What is genuinely new is the SPINE of a computed application, and it is what the
type of a match needs: `subst_instance_app_spine` says that an instance passes
through `app_spine`, which it does because it passes through the two context
builders and through `it_sort_of_prod`, the sort the product fold computes. With
it, `subst_instance_case_branch_type` goes through, restated through
`case_motive` rather than through `it_mkLambda_or_LetIn` directly, since the
motive is what records the sorts of the nodes it builds.

`PCUICReduction.v` was DROPPED from this file's import list, and moved below the
frontier in `_RocqProject.in`: it is the legacy reduction theory, stated for the
unannotated syntax and out of this branch, nothing in the ported prefix reads it,
and this file did not either.

### `Typing/PCUICUnivSubstitutionTyp.v` is ported, 2026-09-27

The file compiles, `Print Assumptions` on both declaration-level corollaries
reports only the axioms the whole project carries (the primitive types and the
guard-checker interface), and it now sits in the ported prefix just after
`Conversion/PCUICUnivSubstitutionConv.v`. What it delivers is
`typing_cumulSpec0_subst_instance`, the mutual induction over the 43 rules of
typing and of `cumulSpec0` saying that a consistent universe instance transports
a derivation, together with `typing_subst_instance`, `cumulSpec0_subst_instance`,
`wf_local_subst_instance` and their three `_decl` forms.

Three things in the port are worth recording, because each is a consequence of
the annotation rather than a detail of the script.

The walks a rule carries move with the instance, and they need their own lemmas.
`ctx_inst_su` and `cumul_ctx_inst_su` are local to this file and say that a
`ctx_inst` (respectively a `cumul_ctx_inst`) against a telescope survives an
instance. The shared `ctx_inst_conj_map` cannot serve here: its cons step demands
`map_decl h` for the map it is given, and an instance applies `map_decl_su`, since
a declaration's recorded sort moves too. Both proofs go by induction with
`subst_instance_subst_telescope` for the step that consumes one argument.

The SORTS a node records are what make the two computed-type rules work.
`cumul_iota_rel` carries the equation that the constructor node's declared type
IS the type the scrutinee is used at, and transporting it is
`subst_instance_cstr_node_type` read backwards, then the rule's own equation; the
same shape appears in `cumul_proj`. In both places `/=` is NOT enough to finish:
`subst_instance` is a class projection, so `simpl` will not unfold it at the
`tInd` node the equation produces, and the two constants have to be named, as
`cbn [subst_instance subst_instance_constr]`. That is the only place in the file
where the ssreflect simplification switch had to be replaced by a `cbn` with an
explicit list.

A projection node records its instance, its parameters and the sort of its
instantiated type, so the three rules that mention `tProj` bind three more
variables than they used to. `cumul_cofix_proj` is where this bit: its
introduction pattern silently shifted every later name by three, and the error
surfaced far away, as a type mismatch on a variable that had been given another
variable's name.

## 2. Prove completeness using unary normalization

`DeepNormalizationIn` supplies one finite derivation for each well-typed
term; it does not say that convertible terms normalize to equal results.
That equality is the theorem to prove.

### Where it stands, 2026-10-02

The live development is `Conversion/PCUICNormalComplete.v`, not the
`PCUICNormalDeep.v` the numbered steps below were written against, and that
file's own header now carries the detailed account. In summary:
`comparison_complete_all` closes sixteen of the twenty-eight cases of
`convSpec0_ind_all`, which is every reduction rule plus the structural rules,
sorts, proof irrelevance, products given `DeepTypeVassMove`, and the change of
type given `DeepNormalRetype`, the statement that a term's deep normal form
does not depend on which of two convertible types it is read at. The twelve
that remain are the congruences, and they wait on three facts about
normalization derivations rather than on twelve separate arguments: transport
across a context extension, which is also what `DeepTypeVassMove` is and which
the live tree has no lemma for at all; invariance under a change of universe
instance that `cmp_universe_instance` relates; and the move of an argument
walk's derivations to the other side's telescope types, which is
`DeepNormalRetype` at each position. The first of the three is the one with a
precedent to port: `Legacy/Conversion/PCUICNormalRename.v` proves renaming for
the retired relation, including invariance of `normal_form_eqb` under an
injective renaming.

The numbered steps below are kept for the shape of the argument; their file
names and obligation records refer to the retired development.

1. Discharge the simulation and presentation fields of
   `ClosureObligations` in
   [`PCUICNormalDeep.v`](pcuic/theories/Conversion/PCUICNormalDeep.v).
   Prove stability of the irrelevant-case test when substitution changes its
   outcome, and handle stuck cases and fixpoints under eliminator spines.
2. Discharge `KOpenObligation` and finish the closure lemma: related closures
   have equal normal forms. Use induction on the supplied normalization
   derivation, including the neutral-type inference and context-transport
   cases. Do not use `DeepTypeComparisonComplete` or a theorem derived from it.
3. Induct on `cumulSpec0` with conversion boundary from step 1. Computation
   rules use normalization determinism; congruences use the closure lemma;
   irrelevant iota uses the induction hypothesis for its guard comparison.
   Obtain `DeepTypeComparisonComplete`, then apply the existing term and
   inversion bridges to remove that hypothesis from `complete_closed`.

The detailed case analysis and checked partial closure development are in
[`COMPLETENESS_PLAN.md`](COMPLETENESS_PLAN.md). Completion means both public
theorems have the dependency signatures above, no added axiom or admitted
proof, and the full Rocq build and safe-checker regressions pass. Check the
compiled signatures as well as `Print Assumptions`: a Section hypothesis can
become an ordinary theorem parameter.
