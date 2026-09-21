# Plan to finish conversion completeness

Baseline: `de78a4b4` on `Rocq4Lean-spec-only`, 2026-09-18.
This is an implementation plan; the independent completeness proof is still
open. The closure lemma of section 3 is the main mathematical work; it is a
proof sketch, not an established fact, until it is checked.

## 1. Completion criterion and allowed assumptions

Prove `DeepTypeComparisonComplete Σ` from the existing foundations, then
instantiate the current comparison and inversion bridges. The intended
maximum dependency signature is:

```coq
Theorem deep_type_comparison_complete
    {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ} {norm : DeepNormalizationIn Σ}
    (hIndLF : ind_telescope_let_free Σ)
    (hCtorLF : ctor_args_let_free Σ)
    (boundary : CumulTypingStatement Σ)
    (hInj : DeepTypeCtorInjStatement Σ) :
  DeepTypeComparisonComplete Σ.
```

This is a proposed signature, not an existing theorem. Remove unnecessary
premises if the proof permits it. The final `complete_closed` must have the
same allowed assumptions and conclude `CompleteStatement Σ`, without a
completeness or term-inversion parameter.

Keep these scope decisions explicit:

- `DeepNormalizationIn` retains its two unary fields. Proving normalization
  existence is outside this task.
- Property 1 remains the unchanged `DeepTypeCtorInjStatement` assumption.
- Endpoint typing remains the explicit `CumulTypingStatement` assumption,
  as previously requested. Discharging it is a separate project.
- The existing inductive and constructor telescope restrictions remain.
  A proof for a smaller language is an intermediate result only.
- Do not add a binary normalization field, strengthen Property 1, weaken
  normal-form equality, or export a renamed completeness assumption.
- Do not change declarative conversion to make the proof easier. If a new
  counterexample is found, record it as a checked regression and explain the
  required rule correction separately.

## 2. What is already available

| Existing result | How it helps |
| --- | --- |
| `deep_type_unique`, `deep_normal_unique` in [PCUICNormalDet.v](pcuic/theories/Conversion/PCUICNormalDet.v) | Compare different witnesses for the **same** subject. They do not compare arbitrary convertible subjects. |
| `normal_form_eqb_sym`, `normal_form_eqb_trans`, `normal_form_eqb_compat` in [PCUICNormalFormEquality.v](pcuic/theories/Conversion/PCUICNormalFormEquality.v) | Algebra of the finite comparator, including both outcomes of a test. |
| `normal_derivation_rename`, `rename_nf_eqb` in [PCUICNormalRename.v](pcuic/theories/Conversion/PCUICNormalRename.v) | Transport under renaming and cancellation of injective weakening. General substitution remains different work. |
| `deep_type_comparison_complete_of_whnf` in [PCUICNormal.v](pcuic/theories/Conversion/PCUICNormal.v) | Lifts completeness on weak-head normal types to arbitrary supplied type normalizations. |
| `normal_comparison_complete_of_types` in [PCUICNormalComparison.v](pcuic/theories/Conversion/PCUICNormalComparison.v) | Derives term completeness once type completeness is proved. |
| `type_comparison_complete_of_normal` in [PCUICAlgoConvInversion.v](pcuic/theories/Conversion/PCUICAlgoConvInversion.v) | Allows the independent proof to establish term completeness first. Under unary normalization, neither completeness statement is a weaker obligation. |
| `normal_derivation_to_conv`, `deep_type_comparison_sound`, `head_sound_closed` | Soundness results that do not assume comparison completeness. Audit their explicit premises before reuse. |
| `typing_cumulSpec0_ind` in [PCUICCumulSize.v](pcuic/theories/PCUICCumulSize.v) | Simultaneous induction over typing and conversion, including nested branch, predicate, fixpoint, and guard premises. |
| Declarative substitution in [PCUICSubstitution.v](pcuic/theories/PCUICSubstitution.v) and [PCUICConvCheckSubst.v](pcuic/theories/Conversion/PCUICConvCheckSubst.v) | Supplies typing and declarative conversion after substitution; it does not establish equality of the resulting normal forms. |

The following current results are **downstream consumers**, not tools for
proving the missing theorem:

- `neutral_inversion`, `canonical_neutral`, `constructor_inj`, `cofix_inj`;
- `irrel_test_move`, `irrelevant_test_move`, `weak_head_move`;
- `complete_closed`, `coincidence`, and completeness-backed checker wrappers;
- the algorithmic substitution lemmas in `PCUICConvCheckSubst.v`, whose
  `SpecImpliesAlgo*` premises already supply completeness.

Inspect compiled signatures rather than judging dependencies from names or
imports. Some independent helpers and conditional theorems share a file.

## 3. Proof strategy

**Decision (2026-09-18): no logical relation.** The earlier version of this
section proposed a Kripke logical relation. That route is abandoned.
`DeepNormalizationIn` supplies finite normalization derivations for every
typed term, including substituted and reduced ones, and those derivations
are the well-founded structure of the proof. Property 1 is used where
subject reduction and the typing certificates of the machine need it, not
to invert conversions between neutrals.

The proof has two parts. Neither inverts a declarative conversion.

```text
unary normalization + endpoint typing + Property 1
    -> closure lemma (K): normal-form equality is stable under related closures
    -> completeness by induction on the declarative derivation,
       congruences by (K), computation rules by determinism
    -> existing inversion, context-movement, and algorithmic bridges
```

### 3.1 Related closures

Write `nf(t)` for the normal form in a deep derivation of `t`, and `≈` for
`normal_form_eqb`. Define a purely syntactic relation `T ~ T'` between typed
terms of a context `Δ`, inductively:

- a variable is related to itself;
- `g[σ] ~ g'[σ']` when `g` and `g'` are typed at the same type in a context
  `Ξ`, have deep derivations there with `nf(g) ≈ nf(g')`, and the
  substitutions `σ, σ' : Ξ -> Δ` are pointwise related by `~`.

The relation is finite data: two open terms with equal normal forms, and
two environments of related closures. It is reflexive on typed terms,
symmetric, contains `≈`, and is closed under substitution by construction.
Contexts are related pointwise (`Δ ~ Δ'`), since going under a binder
produces `Δ, x : A[σ]` on one side and `Δ', x : A'[σ']` on the other.

### 3.2 The closure lemma (K)

> If `T ~ T'`, `D` is a deep derivation of `T` and `D'` one of `T'`, then
> `nf(T) ≈ nf(T')`.

The statement is a family indexed by the judgment of `D`, as `det_prop` is:
for a reduction to weak-head normal form it says the two normal forms have
the same head former with `~`-related components; for a neutral it also
relates the inferred types; for types, terms, spines, contexts, branches and
fixpoint blocks it says `≈`.

The proof is by induction on `D`, inverting `D'` in lockstep. For
`T = g[σ]`:

1. `g` reduces in `Ξ` to a weak-head normal form `w`, and `g'` to `w'`,
   with `nf(w) ≈ nf(w')` by determinism. Weak-head steps commute with
   instantiation, so `D` starts with the instantiated steps of `g`
   (determinism of `whred1`), and `D` decreases.
2. An irrelevant match in head position is the delicate step. `D` contains
   the two test derivations for the instantiated guard types, accepting or
   rejecting. They are sub-derivations, the two guard types of the two sides
   are related closures, and the stored test normal forms in `nfCase` make
   the sources `≈`. The induction hypothesis and `normal_form_eqb_compat`
   give the same outcome on both sides. A test that rejected before
   instantiation may accept after it; the argument compares the two
   instantiated sides with each other, never with the uninstantiated test.
3. If `w` is canonical, or neutral with a head that `σ` leaves alone, `w[σ]`
   is a weak-head normal form of the same shape, the components of `nf(T)`
   are sub-derivations of `D`, and they are related closures built from the
   components of `w` and `w'`, whose normal forms are `≈` because `nf(w)`
   and `nf(w')` are. Function types use the eta-long form: the body of
   `nfLambda` is the normal form of `w↑ z`.
4. If `w = y c⃗` and `σ y = h[τ]`, then `T = (h z⃗)[τ, z⃗ := c⃗[σ]]`. Eta-long
   normal forms give `nf(h z⃗) ≈ nf(h' z⃗)` from `nf(h) ≈ nf(h')`, and the
   new environments are related. The term `T` has not changed, so this step
   does not decrease `D`; it decreases the closure of the HEAD, which is a
   strict sub-derivation of `σ ~ σ'`. The induction is therefore
   lexicographic: `D`, then the `~`-derivation of the head closure.

Arguments are never normalized before they are needed: the relation keeps
them as closures. This is what replaces hereditary substitution, whose
call-by-value recursion on `nf(c[σ])` has no decreasing measure here (the
type of a later argument is a substitution instance and may be larger).

**Typed statement.** Normal forms are type-directed (eta-long at products
and records, `nfProof` at propositions, domain and codomain normal forms
stored in `nfLambda` and `nfApp`), so for the real judgments the lemma
carries three pieces of data about types, none of which the model needs.

- *Related target types.* For `D : nf(T : A)` and `D' : nf(T' : A')` the
  types `A` and `A'` are themselves related closures. The lemma for a
  reduction of types returns weak-head normal forms with the same head former
  and related components, which gives `nA ≈ nA'` and the related domains and
  codomains used under binders and along spines. For a neutral, the lemma
  returns related inferred types; `B {0 := a}` is the closure of the
  codomain extended by the closure of the argument, so related closures must
  be closed under related instantiation.
- *A declarative link to the source type.* If `T = g.[σ]` and the source
  derivation is at type `G`, then `A` is declaratively convertible to
  `G.[σ]`. It is a syntactic equality at the root (3.3) and is maintained by
  Property 1: the weak-head normal form of `A` has the head former of the
  one of `G.[σ]`, with convertible components, so the rule that produced the
  source normal form (eta at a product, record eta, a constructor of an
  inductive, a neutral) is the rule that `D` uses, and the link holds again
  for the components. Substitutivity of declarative conversion transports the
  link through beta. This is where `DeepTypeCtorInjStatement` is used; no
  conversion between neutral TERMS is ever inverted.
- *Typed substitutions and related contexts.* `σ` and `σ'` are
  `well_subst`, which `whred1_inst` needs. No link is stored in a closure:
  `deep_type_agree` ([PCUICDeepTypeJoin.v](pcuic/theories/Conversion/PCUICDeepTypeJoin.v))
  already proves uniqueness of types up to conversion from the allowed
  assumptions, so the link between `A` and `G.[σ]` is derived from the typing
  in `D` and `type_inst` when it is needed. The contexts `Δ` and `Δ'` are
  related pointwise, for the inferred type of a variable.

**The statement for reduction.** Two facts shape it.

- *Only the left derivation is measured.* The right derivation is inverted
  in lockstep and never bounded (as in the model), so the right-hand side may
  be replaced by any term it reduces from or to: a derivation of a term gives
  one of each of its weak-head reducts by determinism, and one of each of its
  weak-head expansions by prepending the steps (typing of the expansion comes
  from `type_inst`, the conversion decorations from soundness of the
  machine).
- *Eta breaks head agreement at function types.* Sources with `≈` normal
  forms at a product type may reduce to an abstraction on one side and to a
  neutral on the other. So at a product type the lemma never compares heads:
  the consumer (`dn_normal_fun`, or an application) compares the eta-bodies,
  the left one after its beta step, which decreases `D`, against the
  unreduced right closure `(tApp (lift0 1 w') (tRel 0)).[⇑ σ']`.

The relation between a left weak-head normal form `W` and the right side is
therefore left-structured: `W` is a variable; or an instance `w.[σ]` of a
rigid weak-head normal source, against the unreduced right closure
`w'.[σ']`; or an application `tApp F A` of such a relation on `F` and a
related closure on `A`, against `tApp T'F A'`. The last clause avoids merging
the source contexts of a neutral head and of its arguments; correspondingly
`clos_rel` becomes a congruence for application (and later for the other
neutral formers). For a reduction the lemma says: if `T ~ T'` and `D`
reduces `T` to a weak-head normal form `W`, then `T'` reduces to some `T'0`
left-related to `W`. At a sort, product, inductive or constructor head the
right source has the same head (its normal form is `≈`), so `T'0` reduces to
an instance with the same head and related components.

*One-step simulation.* The reduction statement is obtained from a lemma
that measures nothing: if the left closure takes a weak-head step, the right
one reduces to a closure related to the reduct; and an abstraction on the
left, applied to a related argument, is matched likewise. It is proved by
induction on the closure alone (checked in the model as `sim`), using
`whred1_inst` for the steps of a source, the application congruence for a
step inside a function position, and the entry closure for a source variable.
For the irrelevant-match step the right side is driven by the right
derivation and the induction hypothesis on the left test derivations, so
that case alone refers to derivations. The deep lemma is then by induction
on the left derivation: simulate its reduction phase, present the weak-head
normal form left-structured, and recurse into the components.

*Granularity forced by eta (correction, 2026-09-18).* A source of function
type has an eta-long normal form, which says nothing about its head: the
right-hand source may be `fun z => y c z` where the left one is `y c`. So a
closure whose source type is a product cannot be stepped, or presented
left-structured, on its own; the model hides this because it has no eta. The
simulation is therefore stated for a closure APPLIED TO A SPINE of related
arguments whose result is not of product type:

- a term source at a product type absorbs the first argument of the spine:
  `tApp g.[σ] a = (tApp (lift0 1 g) (tRel 0)).[a ⋅ σ]`, whose source has the
  eta-body as its normal form (expanded from the body of `dn_normal_fun` by
  `deep_normal_expand`), and likewise on the right;
- once the source type is not a product, the weak-head normal forms of the
  two sources have the same head (a neutral normal form, a sort, an
  inductive or a constructor), and the analysis proceeds as in the model;
- a head variable is replaced by its entry closure applied to the arguments
  the source gives it, which again reaches a non-product type;
- if the spine is exhausted while the source type is still a product, the
  instance has a product type, against the hypothesis on the result type:
  Property 1 (a product is not convertible to a sort, an inductive or a
  neutral) excludes it. This is a second use of `DeepTypeCtorInjStatement`.

The application congruence of `clos_rel` remains useful to build closures
(3.3 and the eta-bodies of the left-structured relation), but the
simulation never steps the function of an application by itself. A term of
product type is only reduced by the derivation at the top of `dn_normal_red`;
there the consumer passes to the eta-bodies `tApp (lift0 1 T) (tRel 0)`,
which is a closure, and runs the simulation along the concatenation of the
lifted reduction of `T` and the reduction of the body. This needs no size
bound on the lifted reduction, because the simulation measures nothing. The
first model (spines) is the right template for this part; the checked model
in the tree uses the congruence and is accurate only without eta.

*Shape of the induction (checked, 2026-09-18).* The simulation is
`sim_at H F F'`: for every pair of related spines, a weak-head step of
`mkApps F l` is matched by a reduction of `mkApps F' l'`, where `H` is what
is known of the two terms (the left one is relevant, at a type with no
product weak-head normal form; the right one is typed). It is proved by
induction on the closure of the HEAD `F`, and head lookups do not change the
left term, so `H` is carried along unchanged:

- an instance of a neutral source with a variable at its head hands over to
  the entry of that variable, the arguments of the source joining the spine
  as related sources or as proofs (`sim_neutral`, by induction on the neutral
  derivation of the source);
- a weak-head neutral source at a product type absorbs the first argument of
  the spine and the induction is on the spine (`sim_whne_term`). The head
  variable of `tApp (lift0 1 s) (tRel 0)` is the shifted head variable of
  `s`, never an absorbed one, so only the entries of the original
  substitution have to simulate: no hypothesis on the spine elements is
  needed, which is what keeps the induction structural;
- an exhausted spine at a product type contradicts `H` by uniqueness of
  types and Property 1 (`rigid_not_product`); a propositional codomain
  contradicts relevance (`proof_mkApps`, `rigid_not_proof`); the typing of
  an absorbed argument at the source domain is `app_arg_typing`.

Two hypotheses of these lemmas are temporary: `hirr` (instances of accepted
irrelevant-match steps, milestone C) and `no_records` (record eta makes the
same demand as function eta, with projections on the spine, milestone D).

*State (2026-09-18): the rules of (K) for the function fragment are proved.*
[PCUICNormalDeep.v](pcuic/theories/Conversion/PCUICNormalDeep.v) proves
`deep_closure : normal_derivation Σ j -> K_prop j`, by induction on the left
derivation with one lemma per rule. It rests on the closure analysis
`analysis` of [PCUICNormalSimTerm.v](pcuic/theories/Conversion/PCUICNormalSimTerm.v)
and its two instances, the one-step simulation `sim` (with `sim_red` along a
reduction) and the presentation `present` of a weak-head normal left term
([PCUICNormalHeadRel.v](pcuic/theories/Conversion/PCUICNormalHeadRel.v)).
The motive `K_prop`, per judgment:

- *types*: for a closure `T ~ T'` with `T` reducing to the subject and typed
  at its sort, and a right derivation of `T'`: equal normal forms and equal
  sorts. The sort is what makes a term a proof on both sides or on neither.
- *weak-head normal types*: the same, from `head_rel`.
- *terms*: as for types, with related types `A ~ A'`, giving equal normal
  forms and equal type normal forms. The subject is a REDUCT of the left
  term of the closure: at a product type the body derivation is about
  `tApp (lift0 1 W) (tRel 0)`, a reduct of the closure
  `tApp (lift0 1 T) (tRel 0)`, and the simulation only runs once the type
  is not a product, along the concatenated reduction (`whnf_prelude`).
- *neutrals*: from `neutral_rel`, giving equal normal forms and a
  `type_link` between the inferred types: the right one is only known up to
  weak-head reduction, since `dn_neutral_red` may have reduced it.
  `link_prod` and `link_sort` read a product or a sort off a link.

The contexts are related by `ctx_rel`: the same length, local definitions
at the same positions with related bodies, related types of variables; it
is stable under extension by related domains. The rules for subjects
outside the fragment are vacuous, because such a subject has no
presentation.

No hypothesis of these theorems is false in a real environment. An earlier
version assumed that the environment had no records, no inductive data and
no neutral other than an applied variable; those assumptions are gone
(2026-09-18). What is not proved yet is stated as explicit obligations, each
a true instance of what remains to be shown:

- `hirr`: instances of accepted irrelevant-match steps (milestone C);
- `SimStuckObligation`, `PresentStuckObligation`: the simulation and the
  presentation for an instance of a stuck source whose head is neither a
  variable nor a constant (a match, projection or fixpoint stuck on a
  variable steps inside its principal argument or fires once the entry is a
  constructor);
- `KOpenObligation`: the rules of the deep lemma whose subject is a
  neutral whose head is neither a variable nor a constant. It carries the
  left derivation, so it is an instance of the lemma itself;

Proved beyond the function fragment (2026-09-19): the spine rules
(`K_spine_*`, over `tele_rel`, a relation between two telescopes along
related arguments) and the constructor rule `K_normal_construct`. The
telescopes of two instances are related by `tele_rel_of_sources`, read off
the two source spines component by component, so constructors need no
comparison of universe instances of a declared type. The inductive-type
rules `K_type_ind` and `K_normal_ind` are proved the same way, through
`ind_presentation`. The conclusion for types says that the two sorts are
propositions together (`same_prop`), not that they are equal: this is what
its consumers use, and for an inductive type it follows from the declared
sort (`ind_sort_prop`), whereas equality would compare the instances of a
declared sort.

Constants (2026-09-19). A neutral whose head is a constant without a body
is treated like an applied variable: `sim_neutral` and the absorption lemma
work for an atom head (`nf_atom`, `atom_head`), with a leaf `Qconst` in
place of the lookup. The two instances of the declared type of a constant
are related closures (`const_type_clos`, 2026-09-19): both are closed and
typed in the empty context, and equal up to universes, so their normal forms
are equal by determinism up to universes. The application of a constant
carries that closure (`nr_capp`), and the deep lemma reads the related domain
and codomain off it with the presentation; after that node the inferred
types are linked as for variables. This replaced `PresentBareConstObligation`.

The term that steps is at a type that is neither a product nor a record
type (`rigid_at`), which is the side condition of `dn_normal_neutral`: both
have an eta rule, so the head of a term at such a type is not determined by
its normal form. A sort, a product and an abstraction cannot inhabit an
inductive type, which refutes the record rule for them from typing. The
specification already rules out matches and fixpoints on records, so the
principal argument of a stuck match or fixpoint is at a rigid type; a
projection is not, and projections have to join the spine as arguments do.
`HeadSound` is taken as a hypothesis to avoid an import cycle with
`PCUICAlgoConvInversion.head_sound_closed`.

*Evaluation stacks (2026-09-19).* The spine of related arguments is now a
stack of related frames (`frame`, `zip`, `frame_rel` in
[PCUICNormalSim.v](pcuic/theories/Conversion/PCUICNormalSim.v)): an
application frame `fApp a` or a projection frame `fProj p`. The clause
`cr_proj` relates two projections of related terms, `nr_proj` two
projections of related neutrals, and an atom head (a variable or a constant
without a body) may sit under projections. At a product type an application
frame is absorbed by the source (function eta). At a record type a
projection frame is absorbed the same way (record eta, 2026-09-19): the
normal form of a relevant term at a record type is the `nfConstruct` of
the spine of its parameters and projections (`dn_normal_record`), so two
related sources have projections with equal normal forms
(`record_fields`, read off the spines with `spine_nth`), and `tProj p t` is
a source again, with no lifting. A neutral source then continues on the
shorter stack; the projection of data takes its step (`data_proj_step`),
which instantiation preserves, to a source related to the projection of
the right one. A field that is a proof is refuted, since the term that
steps is relevant. Match and fixpoint frames are still to come; they need
frames with components (the predicate and branches, the other arguments).

*Universe instances.* The rule `dn_neutral_proj` types a projection at
`subst0 (c :: rev args) ptype@[u]`, where `u` and `args` come from the
inferred type of `c`, not from the node. Its K rule therefore compares two
instances of the declared field type, which needs a lemma that normalization
respects equal universe instances. The same lemma discharges
`PresentBareConstObligation`. Matches and fixpoints do not meet it: their
nodes carry their own parameters and instance.

Where only the sort of a constant matters, typing suffices (2026-09-19):
`const_sort_prop` types the two instances in the context that extends one by
the other (`weaken_ctx`), where `cumul_Const` makes them convertible, and
Property 1 makes their sorts agree; this replaced `ConstSortObligation`. The
same argument cannot give `prod_rel` or a field type, since those ask for
related closures of the domains, that is, equal normal forms of two
instances of a declared term. The lemma needed there is a determinism
theorem up to universes: universe-equivalent terms (`eq_term_upto_univ` with
`eq_universe` on both sides) in universe-equivalent contexts have normal
forms that are equal as normal forms. It follows the proof of
`normal_derivation_det`, with the two derivations about related rather than
identical terms; its cost is in the congruence of the step functions
(substitution, `iota_red`, unfolding, case contexts, instantiation of
constant bodies) and in the relevance tests, which must agree on
universe-equivalent types. Its first piece is proved in
[PCUICNormalUnivDet.v](pcuic/theories/Conversion/PCUICNormalUnivDet.v):
`ueq_subst_instance`, two instances of a term at pointwise equivalent
universe instances are equal up to universes (universe equality is
semantic, so this goes through the valuations).

*Determinism up to universes, proved (2026-09-19).* `normal_derivation_udet`
in `PCUICNormalUnivDet.v`, with the corollaries `deep_type_ueq` and
`deep_normal_ueq`: types (or terms at types) equal up to universes, in
contexts equal up to universes, have normal forms that are equal as normal
forms. Its only assumptions are `wf Σ` and the existing guard-checker
parameters. The design notes below describe how it avoids mirroring steps.

*Determinism up to universes, design.* Proved in
`PCUICNormalUnivDet.v`: the congruences of every step function for `ueq`
(instances at equivalent universe instances, let-expansion, the predicate and
branch contexts, branch types, `iota_red`, fixpoint and cofixpoint unfolding,
`make_projections`, the irrelevant-case data) and `udet_step`, determinism of
single steps up to universes. What remains is the analogue of
`normal_derivation_det`. Its statement cannot copy `det_prop`, because a step
of one side cannot be mirrored on the other: the steps carry typing premises,
and typing does not transfer along `ueq`. Two changes follow.
- Types are related by a zigzag, not by joinability: `A ~ A'` when `A`
  reduces to some `X`, `X` is `ueq` to a typed `X'`, and `A'` and `X'` are
  related by reduction in either direction. It is stable under reduction of
  either side (a left reduction is a subderivation, and the right term is
  normalized by the assumption), and on weak-head normal forms it is `ueq`.
- The clause for `nj_red` quantifies over every term on the reduction path:
  from any `x` reached by the left reduction, and any `x'` that is `ueq` to it
  and reduces to a weak-head normal form, that form is `ueq` to the left one.
  This is what lets a left reduction be compared with an arbitrary right one
  without mirroring steps.
The single-step facts (a term that steps has no `ueq` weak-head normal form,
and conversely) stay inside the mutual induction, because their only
non-syntactic case, the irrelevant-match test, compares normal forms of the
two sides' test types.

That theorem does not suffice on its own. In the projection rule the left
field type `F` is related by a closure to `F''`, the field type at the left
instance `u` with the right record and parameters, while the right
derivation types the projection at `F'`, the field type at `u'`. `F''` and
`F'` have equal normal forms (by determinism up to universes) but are not
joinable, so they cannot form a `type_link`, which asks for a closure
followed by a joinable pair. The type links, and the relations of types that
the term rules take, would have to allow their right end to be related by
equal normal forms in the right context: a closure followed by a pair with
equal normal forms. Their consumers (`link_prod`, `link_sort` and the rules
that read domains off a link) would then compose the two, which is a
refactoring of the deep lemma's motive.

This is what was done (2026-09-19). A type link is now a closure followed by
weak-head agreement up to universes in the right context (`wagree`: all
weak-head normal forms of the two types are `ueq`), which `wagree_of_ueq`
derives from determinism up to universes. Where a term must be moved from
one type to a `ueq` one, `retype_ueq` converts it: typed `ueq` types have
equal normal forms (`deep_type_ueq`), and the comparison of normal forms is
sound. The projection rule `K_neutral_proj` is then proved: the linked
record types present the same inductive at an equal instance with related
parameters (`ind_presentation`), and the two field types are instances of
the declared field type at the two instances, in the two projection
contexts, whose normal forms are equal by `deep_type_ueq`. The substitutions
are typed by `deep_ind_params_subslet` and `projection_subslet`, and the
scrutinees are related closures because related neutrals are
(`neutral_rel_clos`). This removed `oj_proj` from the open obligation.

Cofixpoints (2026-09-19). The deep lemma has a motive for mutual fixpoints
(`mfix_rel`: related types, and related bodies in the two extended
contexts), with rules `K_mfix_nil` and `K_mfix_cons`. The cofixpoint rule
`K_normal_cofix` follows the constructor rule: both sides present instances
of cofixpoint sources with equal normal forms, and `mfix_rel_of_sources`
relates the two instantiated fixpoints as `tele_rel_of_sources` relates the
spines. The types of the bodies are lifted types, whose normal forms are
renamings of those of the declared types (`deep_type_lift`,
`rename_nf_eqb`). The fixpoint contexts are related by `ctx_rel_fix_context`.
This removed `os_cofix` from the open obligation.

Records (2026-09-19). The fields of the eta-expansion are projections of
the weak-head normal form of each side, and only the unreduced terms are
related: the simulation does not apply at a record type. So an argument of
`tele_rel` may be a reduct of a related closure typed at the domain
(`arg_rel`), and the tail is asked only under the hypothesis that the
arguments are related closures, which `K_spine_cons` discharges from their
equal normal forms (`clos_rel_of_normal`). The record rule `K_normal_record`
then relates the two constructor telescopes by `tele_rel_walk`: the two
constructor types are equal up to universes, the parameters are related by
the presentation of the record types (`ind_presentation` now also returns
them as closures), and each field is related through the projections of the
two unreduced terms. Such a projection is typed at the field type of the
reduct by `proj_retype`, from `HeadSound` and `conv_subst0`. This removed
`oj_record` from the open obligation.

Completeness from the closure lemma has begun (2026-09-19), in
`PCUICNormalCompleteness.v`: reflexivity (`complete_refl`) and the
computation rules (`complete_whred`, since a term and its weak-head reduct
have the same normal form) and the product congruence (`complete_prod`,
read off the normal forms of the domain and the codomain). The application
congruence is `complete_app` of PCUICNormalDeep.v. The binder congruence is
`complete_eta`: at a product type the normal form is determined by the
normal forms of the domain, of the codomain and of the eta-long body, which
`deep_normal_fun_inv` reads off the derivation, and the eta-long body of an
abstraction reduces to its body (`eta_body_beta`, `complete_lambda`). The
projection congruence (`complete_proj`) and the constant congruence
(`complete_const`, through `const_clos`) go through related closures like
the application one, sorts are immediate (`complete_sort`), and proof
irrelevance is the normal form of the proposition (`complete_proof`).

The spine of data goes through the telescope relation of the closure
lemma rather than a congruence of closures: the closure lemma now exposes
its spine case (`closure_spine`), a spine along a rigid telescope is a
product telescope (`spine_prod_telescope`, since neither a let nor a step
can occur along one), and `tele_rel_walk` relates the two telescopes.
`complete_ind` does this for an applied inductive type: the two telescopes
are instances of the declared arity at universe instances the comparator
accepts. `complete_ctor_spine` does the same for a constructor spine, which the
constructor congruence and the record eta rule share. The closure lemma also exposes its mutual-fixpoint case
(`closure_mfix`), which `complete_mfix` uses to compare two blocks from
their declared types and their bodies, and `complete_cofix` compares two
cofixpoints that are not applied. `complete_fix` does the same for a fixpoint that is not applied, whose
derivation is a neutral one (`neutral_fix_right`, `deep_normal_fix_inv`).
Matches are what remains of 3.3, with the induction itself. Their normal
form carries the predicate context, the return type, the branches and the
scrutinee, so the closure lemma needs a motive for each of those: the one
for contexts is proved (`ctxs_rel`, `closure_context`), where only contexts
of assumptions are related, which is what the let-free telescopes give. The
one for branches is proved too (`branches_rel`, `closure_branches`): the
two predicates may differ, so the branch contexts and the branch types the
rule computes from them are related rather than equal. What is left for the
match congruence is to assemble these with the spine of the parameters and
indices, the return type and the scrutinee.

Projections of proofs (2026-09-19). `ProofProjObligation` is proved
(`proof_proj`). A record with projections eliminates into any sort
(`on_projs_elim`), which for a propositional inductive requires its single
constructor to have propositional arguments (`prop_record_ctor_sorts`). The
stored projection type is then sorted in `Prop` in the projection context
(`projection_type_prop`, in the new file `PCUICProjFieldSort.v`, which
follows `declared_projections` while keeping the sort), and its instance is
the type of the projection. The record type of a proof is a proposition by
type agreement (`deep_proof_agree`, `ind_sort_prop`).

*Next.* Derive completeness of the comparator from `deep_closure` for the
congruences of the fragment (3.3): the two sides of a congruence are
instances `g.[t⃗] ~ g.[u⃗]` of one source under related substitutions, the
entries being related by the induction hypotheses through `clos_rel_of_nf`.

*Proofs.* A proof has normal form `nfProof` of its proposition, so it is not
a source. The derivation never reduces a proof (proofs are erased before
head reduction, an irrelevant match is decided by its test, a fixpoint on
an irrelevant argument is stuck), so the simulation is only asked about
relevant terms and types; proofs are related by a separate clause carrying
their typing, preserved by subject reduction of the machine.

*Typing in the simulation.* The arguments absorbed by a source must be typed
at the instantiated domain of the SOURCE type, while typing gives them at the
domain of the type of the instance. `deep_type_agree` relates the two
products and Property 1 gives convertibility of the domains. The
simulation therefore takes the typing of the term that steps as a hypothesis.

*Evaluation positions.* When the source is stuck on an eliminator whose
principal argument is a substituted variable (the function of an
application, the scrutinee of a match or projection, the recursive argument
of a fixpoint), the steps `D` takes inside that position are collected into
a reduction of the argument, of size below that of `D`, and the lemma is
applied to it; re-decomposition of the head closure (step 4) is then only
needed for a bare variable. This replaces the application spine of the
model.

Sources come in three kinds, by the judgment that produced the `≈` normal
forms: a term at a type, a type, and a neutral with its inferred type (the
function of a neutral application is a neutral, not an eta-long term).

A term of sort type is normalized either as a type or as a term at a sort;
the two normal forms coincide rule by rule, and the lemma uses that bridge
when the head of a neutral type is replaced by its closure.

**Checked so far.** Related closures are closed under related
instantiation, weakening, lifting and extension
([PCUICNormalClosure.v](pcuic/theories/Conversion/PCUICNormalClosure.v));
typed substitutions compose, and `nd_size` measures a derivation
([PCUICNormalSize.v](pcuic/theories/Conversion/PCUICNormalSize.v)).
`whred1_inst` in
[PCUICNormalInst.v](pcuic/theories/Conversion/PCUICNormalInst.v): weak-head
steps commute with well-typed substitutions, up to absorption of a local
definition, with the instance of the irrelevant-match step as a hypothesis
(step 2 discharges it).

**Checked model.** [PCUICNormalClosureModel.v](pcuic/theories/Conversion/PCUICNormalClosureModel.v)
proves (K) for the lambda fragment with an untyped deep normalizer, in the
architecture described above: `sim` (one-step simulation, by induction on
the closure), `closure_red` (the left-structured relation, the right side
unreduced), and `closure_nf`, `closure_lemma'` (normal forms, by induction
on the size of the left derivation). It has no typing, no eta, no irrelevant
test and no neutral type inference; those are what the development for the
full calculus adds.

### 3.3 Completeness from (K)

> If `Σ ;;; Γ ⊢ t ≤s[pb] u : A` then `nf(t) ≈ nf(u)` at `A`.

By `typing_cumulSpec0_ind`, with endpoint typing providing the derivations.
No substitution is quantified in the motive:

- reflexivity, symmetry, transitivity: determinism and the algebra of `≈`;
- computation rules (beta, zeta, delta, iota, fix, cofix, projection):
  the left side takes a weak-head step to the right side, and a term and its
  weak-head reduct have the same normal form by determinism;
- `cumul_iota_irrel`: the induction hypothesis of the declarative guard
  premise gives `≈` of the guard normal forms, so the machine accepts;
- congruences: the two sides are `g[t⃗] ~ g[u⃗]` for a fixed context term `g`
  (for application, `g = z1 z2`), the entries are related by the induction
  hypotheses, and (K) concludes;
- binders: both bodies are compared in the context of the rule, and the
  normal form of an abstraction at a product type is the eta-long one;
- eta rules: immediate from eta-long normal forms and record eta in
  `dn_normal_record`;
- proof irrelevance: `nfProof` of the two propositions, which are the same
  type;
- `cumul_Cumul`: the two type normal forms are related by the induction
  hypothesis of the type conversion.

Extraction: prove `NormalComparisonComplete` and use
`type_comparison_complete_of_normal`.

### Milestone A: relation, motive and instantiation of the machine

- [ ] Define `~` on terms, substitutions and contexts, with its typing
  side conditions, using the existing σ-calculus (`inst`), not a new
  substitution algebra. Prove reflexivity, symmetry, the embedding of `≈`,
  closure under further instantiation and under `⇑`.
- [ ] Prove that weak-head steps and weak-head normal forms that do not
  inspect a substituted head commute with `inst`, for the rules without an
  irrelevant test. `PCUICNormalRename.v` is the model for renamings.
- [ ] State the motive of (K) for every `normalization_judgment`.

**Exit criterion:** the statements compile, with no completeness parameter.

### Milestone B: the function fragment of (K)

- [x] Prove (K) for sorts, products, abstractions at product types,
  variables, applications and the beta and zeta steps (`deep_closure`, with
  the other rules as the explicit obligations listed in 3.2). No lexicographic measure is
  needed: the simulation is by induction on the closure of the head, and the
  deep lemma by induction on the left derivation.
- [ ] Derive application, abstraction and product congruence of completeness
  from it, as in 3.3.

**Exit criterion:** dependent application, beta, eta and type transport are
checked without `hTypeComplete`, `NormalComparisonComplete` or a
neutral-inversion hypothesis. This is the first feasibility checkpoint.

### Milestone C: irrelevant-case guards

- [ ] Prove step 2 above for `dn_iota_irrel`, `dn_whne_case_irrel` and
  `dn_neutral_case_irrel`, including a test whose outcome changes under
  instantiation.
- [ ] Prove the `cumul_iota_irrel` case of 3.3.

**Exit criterion:** both proved without `irrel_test_move`,
`weak_head_move` or `irrelevant_case_test_consistent` beyond its use for two
witnesses of the same test. This is the second feasibility checkpoint.

### The stuck neutrals, and what the source-size induction needs

The three open obligations about a neutral whose head is neither a variable
nor a constant (`SimStuckObligation`, `PresentStuckObligation` and the
`os_stuck` case of `KOpenObligation`) are about a match stuck on its
scrutinee or a fixpoint stuck on its recursive argument, under a stack of
applications and projections. Proving them needs three things, in this
order (design of 2026-09-20).

1. **Congruences for matches and fixpoints in `clos_rel`.** A weak-head step
   of a stuck match happens inside its scrutinee, so the left term becomes
   `tCase ci p c1 brs` where `c1` is a reduct of the scrutinee. Nothing
   relates that to the right side today: `clos_rel` has congruences for
   applications and projections only, and the stepped term is no longer an
   instance of the source the closure carried. The constructors to add
   relate: the parameters pointwise, the universe instances through the
   comparator, the relevances of the predicate and branch binder names, the
   return type in the two predicate contexts, the scrutinee, and the branch
   bodies in the two branch contexts; and for a fixpoint, the declared types
   and the bodies in the two fixpoint contexts. The contexts are the
   syntactic ones (`inst_case_predicate_context`, `inst_case_branch_context`,
   `fix_context`), which avoids carrying declarations, and the constructors
   carry the closedness conditions under the parameters that
   `inst_inst_case_context_wf` asks for, so that instantiation still
   commutes.

   These congruences mention LISTS of related terms, so `clos_rel` has to
   become mutual with a relation for lists, one for branches and one for
   fixpoint blocks. A nested `All2` would give no induction hypotheses at
   those positions, and `clos_rel_sym` and `clos_rel_inst` need them. The
   mutual definition, its induction scheme, symmetry, and the instantiation
   of a well-formed context extension are written and compile; they are
   parked on the branch `closure-mutual-wip`.

   What blocks `clos_rel_inst` there is the order of two lemmas. Going under
   the binders of a match or of a fixpoint needs the entries of the
   substitution LIFTED, that is a weakening lemma for the relation, and
   weakening cannot be derived from instantiation because instantiation is
   what is being proved. Weakening comes first, and it is cleanest as a
   RENAMING lemma (`clos_rel_rename`): related closures follow a typing
   renaming `nren`, the same one on both sides, which `PCUICNormalRename`
   already provides, with `nren_app` for going under a context. That form is
   closed under binders, and `nren_weaken` instantiates it to the lifting
   the substitution entries need (`clos_sub_up_ext`). Instantiation
   (`clos_rel_inst`) then goes through the same mutual scheme. Both need the
   identity that instantiating a syntactic case context commutes with
   instantiating the predicate, which `inst_inst_case_context_wf` gives from
   the closedness conditions the constructors carry, the well-formedness of
   the contexts the constructors introduce (`wf_local_inst_ctx`), and the
   fact that a typing renaming is a typed substitution
   (`nren_well_subst`). All of this compiles on `closure-mutual-wip`.

   `analysis` of PCUICNormalSimTerm.v is stated for two FIXED contexts,
   while the new congruences relate terms under binders. Rather than
   generalizing the whole file, the induction now runs with a motive that
   RECORDS the two contexts (`Δ0 = Δ -> Δ0' = Δ' -> ...`), so nothing is
   asked of the relation at the extended contexts, and the analysis gains a
   leaf for a match and one for a fixpoint. Each leaf receives the closure
   of the two terms and, for a match, the simulation of the scrutinee, which
   is the induction hypothesis a step inside the scrutinee needs.

   Discharging the two leaves for a match splits in three. A step of a
   match under a stack is a step of the match itself, and a step of a match
   is either a congruence in the scrutinee, an iota, a cofix unfolding or
   the irrelevant-match step. The congruence case is the one the leaf's
   hypothesis is for: it follows the scrutinee's simulation and rebuilds the
   relation with the match congruence. It needs the scrutinee's `sim_hyp`,
   hence `rigid_at` of the scrutinee, which typing provides: the field
   `no_projs` of `case_side_conditions` rules out a match on a record type,
   so the scrutinee is at an inductive type with no eta rule. The presentation's leaf is only ever asked
   about a match that is already weak-head normal, so it is exactly the
   stuck case, and it needs a rule for a stuck match in `neutral_rel`, whose
   `neutral_rel_atom` would then have to become a disjunction, or a new
   constructor of `head_rel` instead.

   The simulation and the presentation take those leaves as obligations
   (`SimCaseObligation`, `SimFixObligation`, `PresentCaseObligation`,
   `PresentFixObligation`), which the closure obligations carry. Discharging
   them is the next step: a stuck match steps inside its scrutinee, which
   the scrutinee's simulation follows, or fires once the scrutinee is a
   constructor, which needs the scrutinee's presentation; and a stuck
   fixpoint steps inside the argument in its stack, which is where the
   induction on the size of the left term comes in.

2. **The same congruences in `neutral_rel`**, so that the deep lemma can
   compare two stuck matches or two stuck fixpoints, with the rules that
   read their normal forms off the components. The motives for contexts and
   branches that the closure lemma now has (`ctxs_rel`, `branches_rel`) are
   what those rules consume.

3. **The simulation and the presentation by well-founded induction on the
   size of the left term.** The structural induction on the closure
   derivation gives the hypothesis for the scrutinee of a match, but not for
   an argument in the stack, which is where a stuck fixpoint takes its step.
   Both are strict subterms of the left term, so a measure on it works. The
   two proofs also need each other at that point: simulating the firing of a
   match needs the presentation of its scrutinee, which is why they become
   one induction.

### Milestone D: the remaining formers

Keep a clause ledger for every rule of `normal_derivation` (for K) and every
constructor of `cumulSpec0` (for 3.3): constants and delta, inductives and
constructor spines with result-type transport, relevant and empty matches,
projections and record eta, fixpoints (stuck spines, unfolding, the
irrelevant-recursive-argument case), cofixpoints under matches and
projections, proof irrelevance, universe instances compared by the
comparator.

**Exit criterion:** every rule has a checked case. No case invokes
completeness, neutral inversion or a context-movement theorem.

### Milestone E: extraction

- [ ] Assemble 3.3 and extract `DeepTypeComparisonComplete` through
  `type_comparison_complete_of_normal`.
- [ ] Audit `Check` and `Print Assumptions` before touching public
  wrappers.

### Milestone F: integrate the theorem

- [ ] Supply the proved theorem to the term-comparison bridge, the four
  inversion proofs and the weak-head context-movement proof.
- [ ] Remove `hTypeComplete` from `complete_closed` and `coincidence`.
- [ ] Update [PCUICDeepNormalize.v](pcuic/theories/Conversion/PCUICDeepNormalize.v),
  [PCUICConversionDecision.v](safechecker/theories/PCUICConversionDecision.v),
  and [PCUICConversionFragment.v](safechecker/theories/PCUICConversionFragment.v),
  then their callers, preserving the computed answers and the `None` result
  of the checked-telescope wrappers.
- [ ] Update [PLAN.md](PLAN.md), [TO_REVIEW.md](TO_REVIEW.md), and
  [deep-normalization.md](deep-normalization.md) with the compiled
  signatures. Endpoint typing stays listed as assumed.

## 4. File and import organization

Suggested new modules under `pcuic/theories/Conversion/`:

1. `PCUICNormalClosure.v`: related closures and their structural lemmas.
2. `PCUICNormalInst.v`: instantiation of the weak-head machine.
3. `PCUICNormalClosureLemma.v`: the closure lemma (K).
4. `PCUICNormalCompleteness.v`: completeness by induction on the declarative
   derivation, and the extraction.

Adjust this split to the actual mutual dependencies; register new modules
in `pcuic/_RocqProject.in` as they become buildable.

`PCUICAlgoConvInversion.v` currently mixes independent soundness helpers
with completeness-dependent consumers and final assembly. If the new proof
needs those independent helpers, first move the relevant section into a
module below both the fundamental theorem and final assembly. Do not create
an import cycle by importing the existing final assembly back into its new
completeness proof. Audit signatures after any move; preserve the existing
generic comparison bridges.

## 5. Validation and definition of done

Use Rocq 9.4+alpha from the existing toolchain:

```sh
env PATH=/opt/opam/rocq-dev/bin:$PATH make -j4 all
git diff --check
```

Compile the affected modules during development and run the full build after
integration. Extend
[PCUICConversionDecisionTests.v](safechecker/theories/PCUICConversionDecisionTests.v)
with interface assertions for the new signatures and focused regressions
for the difficult proof cases:

- dependent application with beta, eta, and retyping;
- a neutral head becoming a redex after substitution;
- corresponding irrelevant-case tests accepting and rejecting, including
  substitution that changes an initially rejecting test to acceptance;
- corrected case-index congruence, retaining the existing negative example;
- record eta and constructor projection;
- fix/cofix congruence and the supported unfolding eliminations;
- rejection implying absence of declarative conversion without a caller
  supplying completeness.

The final audit must include both signatures and axioms:

```coq
Check @deep_type_comparison_complete.
Check @complete_closed.
Check @coincidence.
Check @deep_nf_complete.
Check @compare_typed_terms.
Print DeepNormalizationIn.
Print Assumptions deep_type_comparison_complete.
Print Assumptions complete_closed.
Print Assumptions compare_typed_terms.
```

`Print Assumptions` alone is insufficient: an unproved Section hypothesis
can become an ordinary theorem parameter and therefore requires a signature
check. Existing guard-checker and Rocq primitive assumptions must remain
distinguishable from any proposed new axiom.

Completion requires all of the following:

- [ ] The independent completeness theorem has a kernel-checked proof.
- [ ] Public complete conversion/decision interfaces require no supplied
  comparison completeness or term-inversion theorem.
- [ ] `DeepNormalizationIn` still has exactly its two unary fields.
- [ ] No admits, new axioms, disabled checking, stronger Property 1, or
  unadvertised language restriction fills a proof gap.
- [ ] Full build, interface assertions, and relevant regressions pass.
- [ ] Documentation states that endpoint typing is still assumed.

## 6. First implementation session

Start with milestone A and the function fragment of milestone B: the
relation, the motive of (K), instantiation of the machine for beta and zeta,
and step 4 with its lexicographic measure. Then test the design against
milestone C's irrelevant guard before expanding to inductives and recursive
definitions. Public wrappers wait until both checkpoints have passed.
