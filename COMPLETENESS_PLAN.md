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
- Conversion boundary is no longer assumed at all. `cumul_typing` in
  [PCUICCumulTyping.v](pcuic/theories/Conversion/PCUICCumulTyping.v) proves
  `CumulTypingStatement` from NO reduction obligation, on sorted Property 1,
  unary normalization and the two declaration-telescope restrictions. The sort
  coherence the iota and projection routes are read with is not among them:
  PCUICBoundedIota.v and PCUICBoundedProj.v apply
  `Conversion/PCUICDeepTypeJoin.sort_coherence_deep` to that normalization. `CoFixCaseRhsStatement` is proved
  independently in
  [PCUICCoFixCaseTyping.v](pcuic/theories/Conversion/PCUICCoFixCaseTyping.v),
  and `IotaRhsStatement`, `CaseRightStatement` and `ProjRhsStatement` are
  discharged inside the size induction, as described under "Relevant iota
  inside conversion boundary", "The case congruence inside conversion boundary" and
  "The projection inside conversion boundary" below. The historical investigation
  notes below record earlier assumption boundaries.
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
unary normalization + conversion boundary + Property 1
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

By `typing_cumulSpec0_ind`, with conversion boundary providing the derivations.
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
   the irrelevant-match step. The congruence case is proved
   (`sim_case_of_fire`, 2026-09-21): a step of a match under a stack is a
   step of the match (`whred1_zip_case_inv`), a step of a match is a step of
   its scrutinee or the match fires (`whred1_tCase_inv`, `case_fires`), and
   a step of the scrutinee is followed by the scrutinee's own simulation and
   rebuilt by the congruence, for which the leaf now carries the rebuilding
   function. The scrutinee's `sim_hyp` needs `rigid_at` of the scrutinee,
   which typing provides (`scrutinee_rigid`): the field `no_projs` of
   `case_side_conditions` rules out a match on a record type, and the
   relevance of the inductive rules out a propositional sort. What is left
   of that leaf is `SimCaseFireObligation`, the three ways a match fires,
   which need the scrutinee's presentation. The presentation's leaf is only ever asked
   about a match that is already weak-head normal, so it is exactly the
   stuck case. `neutral_rel` now has a rule for a stuck match (`nr_case`,
   2026-09-21), carrying the components of the congruence, the relevance of
   the inductive and the typings of the two scrutinees, and
   `neutral_rel_atom` has become the disjunction `neutral_rel_head`: the
   head of a related neutral is a variable, a constant or a match. The
   places that used the old lemma to discriminate shapes now take both
   alternatives, and `neutral_app_right` asks that the function not be a
   fixpoint application rather than that it be atom-headed. What the rule
   opens in turn is the deep lemma at a neutral match (`oj_case`), which
   compares the two normal forms component by component through
   `closure_spine`, `closure_context` and `closure_branches`. The normal
   form of a match records one spine over the parameters and the indices
   together, so since 2026-09-21 the congruences relate the indices as
   well. Three of its pieces are now proved. `neutral_case_right` inverts
   the right derivation of a stuck match at a relevant inductive, peeling
   the reductions of the inferred type and ruling out the two irrelevant
   match rules by the relevance of the inductive, which is a property of
   the environment and so is shared by the two sides.
   `ctxs_rel_of_sources` relates two instances of one let-free source
   context: given substitutions related by `clos_sub` and sources whose
   normal forms agree, the two instantiated contexts are related
   declaration by declaration, as `mfix_rel_of_sources` does for a mutual
   block. Its two inputs come from `deep_context_normalization`, which
   normalizes a well-formed context of assumptions, and from
   `deep_context_ueq`, the corollary of universe determinism at a context.
   Since `assumption_context` lives in `Prop`, its inversions have to be
   done in a `Prop` goal, under `exfalso` or an `assert`.

   The instantiation of `ctxs_rel_of_sources` at the predicate context is
   under way. The predicate context of a match is one context instantiated
   twice: `case_predicate_context ci mdecl idecl p` equals
   `inst_case_context p.(pparams) p.(puinst) p.(pcontext)`, by
   `case_predicate_context_eq` and the side condition `conv_pctx`, and
   `subst_context0_inst_context` turns that substitution into an
   instantiation, so the source is `p.(pcontext)@[p.(puinst)]` over the
   parameters `(ind_params mdecl)@[p.(puinst)]`. Two of the inputs are
   proved: `ind_params_indices_wf` says the parameters and indices of a
   declared inductive are a well formed context at every consistent
   instance, read off `ind_type_arity` and `it_mkProd_or_LetIn_wf_local`;
   and `uctx_of_alpha` compares two contexts that differ only in binder
   names, at instances the comparator accepts, which is what
   `deep_context_ueq` asks of the two sources, since `eq_context_upto_names`
   equates the types and the relevances and leaves only the names free.

   What is left there is the well-formedness of the source,
   `wf_local Σ ((ind_params mdecl)@[u] ,,, p.(pcontext)@[u])`, which
   `deep_context_normalization` consumes. Binder names are no longer an
   obstacle: `p.(pcontext)` carries the match's own names rather than the
   declaration's, and this branch has no `typing_alpha`, but `nren_alpha`
   and `wf_local_alpha` now close that gap. The identity is an `nren`
   between two contexts that differ only in their names, since `nren` asks
   for a typing renaming that is injective and keeps assumptions
   assumptions, and all three hold when the declarations have the same
   types, bodies and relevances; `wf_local_alpha` then walks the context
   and transports each declaration's typing with `nren_typing`, taking the
   target's prefix from its own induction hypothesis, so nothing is
   circular. The same two lemmas will serve wherever a context alpha
   variant has to be typed, for instance at the branch contexts.

   The declaration's own side is proved too.
   `wf_ind_predicate_context_gen` says that the predicate context of a
   declared inductive is well formed over the smashed parameters, in the
   environment of the declaration's own universes, and
   `wf_ind_predicate_context` takes it to any consistent instance through
   `wf_local_subst_instance_decl`. The ambient context is the smashed
   parameters rather than the parameters, which is the right one: the
   substitution that instantiates the predicate context has the length of
   the smashed parameters, exactly as the projection substitution does.
   The proof follows `wf_projection_context_gen`: the parameters and the
   indices are a well formed context by `ind_params_indices_wf`, smashing
   the pair splits as the smashed parameters and the expanded indices, and
   the `as` binder is the inductive applied to the extended list of both,
   typed by `type_Ind` at the abstract instance followed by
   `arity_spine_it_mkProd_or_LetIn_sort` over `spine_subst_smash_inv`. The
   one place `ind_telescope_let_free` is needed is that smashing the
   indices changes nothing, which lines the expanded index context of the
   declaration up with the one the predicate context names.

   What is left for the predicate context is the assembly, for which
   `eq_context_upto_names_subst_instance`, `assumption_context_alpha` and
   `assumption_context_subst_instance` carry the three commutations it
   needs between binder names, universe instances and contexts of
   assumptions. It has to put together: `assumption_context` of
   `p.(pcontext)` (from the same let-freeness, through the alpha), the
   well-formedness of the source at the match's own binder names
   (`wf_local_alpha` applied to `wf_ind_predicate_context`), and the
   substitution
   `Σ ;;; Δ ⊢ (List.rev p.(pparams) ⋅n ids) : smash_context []
   (ind_params mdecl)@[p.(puinst)]`, which the case side condition
   `ind_inst` gives through `ctx_inst_spine_subst` and
   `subslet_well_subst`, as `proj_subst_typed` does for a projection; that
   substitution is the one hypothesis `case_pred_ctxs_rel` asks its caller
   for, so the predicate context itself is now done. With
   `PCUICRenameTyp.case_predicate_context_eq` at both predicates and
   `PCUICInstConv.subst_context0_inst_context`, the goal becomes exactly
   the conclusion of `ctxs_rel_of_sources`, namely `ctxs_rel Δ Δ'
   (inst_context (List.rev p.(pparams) ⋅n ids) p.(pcontext)@[p.(puinst)])
   (inst_context (List.rev p'.(pparams) ⋅n ids) p'.(pcontext)@[p'.(puinst)])`,
   with the well-formedness hypotheses rewritten to match. The predicate
   context of the declaration is an assumption context: its `as` binder is
   one and its tail is, since `expand_lets_ctx` is a fold of substitutions
   and lifts over the let-free indices, which
   `PCUICCasePredicate.assumption_context_subst_ctx` and
   `assumption_context_fold` settle after unfolding `expand_lets_ctx` and
   `expand_lets_k_ctx`. The two source derivations come from
   `deep_context_normalization` applied to `wf_ind_predicate_context`
   moved to the match's binder names by `wf_local_alpha`, and their normal
   forms agree by `deep_context_ueq`, with `uctx_subst_instance` on the
   smashed parameters and `uctx_of_alpha` on the two `pcontext`s, which
   are alpha-equal to each other through the declaration.

   The branch contexts followed the same argument and are proved
   (`case_branch_ctxs_rel`, 2026-09-21). A branch context is the declared
   constructor's `cstr_branch_context` at the match's own binder names,
   instantiated by the same parameter substitution the predicate context
   uses, so the lemma takes the very hypotheses `case_pred_ctxs_rel` takes,
   with `PCUICRenameTyp.case_branch_context_eq` in place of
   `case_predicate_context_eq`. Its one new input is the well-formedness of
   the source, `wf_cstr_branch_context`: the constructor's arguments with
   the arities substituted away are well formed over the parameters
   (`PCUICProjTypeValid.declared_constructor_wf_pars_args`), smashing the
   pair splits as the smashed parameters and the expanded arguments
   (`smash_context_app_expand`), and smashing the arguments changes
   nothing, since `ctor_args_let_free` makes them an assumption context.
   That is the branch analogue of `wf_ind_predicate_context`, and it is
   shorter, because a branch context has no `as` binder to type. The
   let-freeness of `cstr_branch_context` comes from the same assumption,
   through the same two commutations as on the predicate side.

   The branch bodies are immediate (`case_branch_body_rel`, 2026-09-21):
   the relation carries them in the syntactic
   `inst_case_branch_context`, which `case_branch_context_eq` identifies
   with the context the branch rule computes, so the two differ by a
   rewrite.

   The branch TYPES need a detour, and the reason is worth recording,
   because the obvious route is closed. A branch type is
   `mkApps (lift0 #|cstr_args cdecl| ptm) (indices ++ [cstrapp])` with
   `ptm = case_predicate_term`, an `it_mkLambda_or_LetIn` over the
   predicate context. `clos_rel` has congruences for applications,
   projections, matches and fixpoints, but none for a binder, and none can
   be added cheaply: a new constructor would have to be carried through
   symmetry, renaming and instantiation in
   [PCUICNormalClosure.v](pcuic/theories/Conversion/PCUICNormalClosure.v)
   and through the analysis of
   [PCUICNormalSimTerm.v](pcuic/theories/Conversion/PCUICNormalSimTerm.v)
   and the presentation. Nor can the two lambda telescopes be presented as
   instances of one source: `preturn` sits under the binders of the
   predicate context, so it cannot be an entry of a substitution whose
   entries live in the ambient context.

   The detour is `clos_rel_of_nf`: a closure follows from EQUAL NORMAL
   FORMS, so the type component of `branches_rel` need not be built
   compositionally. A branch type beta-reduces to the return type under
   the indices and the constructor application, and a term and its
   weak-head reduct have the same normal form (`deep_type_reduct`), so the
   two branch types have equal normal forms as soon as the two reducts do,
   and the two reducts are instances of `preturn` and `preturn'` under
   related substitutions, which is the shape the closure lemma already
   handles. The reduction is proved (`lifted_telescope_whred`,
   2026-09-21): a lambda telescope over a let-free context, lifted and
   applied to a spine of itself, weak-head reduces to the substituted
   body, by `lift_it_mkLambda_or_LetIn` and
   `PCUICCaseDiscriminator.beta_telescope`. Its spine comes from
   `PCUICBranchSpine.branch_type_spine_subst`, which reads a branch type
   as such an application.

   The spine is now named (2026-09-21). `branch_type_spine_subst` used to
   hide it behind an existential, which was enough to type a single branch
   but not to compare two, since relating the two sides needs the spine's
   shape. `PCUICBranchSpine.v` now defines `branch_indices` and
   `branch_ctor`, the two halves its proof already named internally, and
   the theorem quantifies only over the substitution, stating the spine as
   `branch_indices ci.(ci_ind) mdecl cdecl p ++ [branch_ctor ci.(ci_ind) k
   cdecl p]`. Both are functions of the predicate alone over declared data,
   so two branches of two related matches give the same source at the two
   parameter lists and universe instances, which is the shape
   `ctxs_rel_of_sources` handles.

   The closure between the two reducts is under way (2026-09-21). Its
   general tool is `clos_rel_of_closed_ueq`: two closed terms that are
   equal up to universes, typed in the empty context at types equal up to
   universes, are related closures in any two contexts. That is the
   argument of `const_clos` with the constant replaced by an arbitrary
   closed head, and it serves at `tInd` and at `tConstruct`. It lives in
   PCUICNormalDeep.v rather than beside `const_clos` in
   PCUICNormalSimTyping.v, to keep the rebuild small; move it if a second
   consumer appears.

   On top of it: `inds_clos` relates the two inductive substitutions of a
   declared block at instances the comparator accepts, entry by entry;
   `branch_index_subst_clos` relates the substitution that instantiates a
   constructor's declared indices in a branch context, which splits as the
   branch's own variables (`clos_list_idsn`), the lifted parameters of the
   two matches (`clos_rel_lift_ctx` over `clos_list` of the parameters)
   and that inductive substitution; and `branch_ctor_clos` relates the two
   constructor applications, through `clos_rel_mkApps`, with the head
   given by `clos_rel_of_closed_ueq` and the argument list splitting as
   the lifted parameters and the branch's own variables
   (`clos_list_of_rels`). `clos_list_of_All2` and `All2_of_clos_list`
   move between the two presentations of a related list; note that
   inducting on `clos_list` directly generalizes the two contexts, since
   the relation is mutual, so proofs go through `All2`.

   The index half is proved too (2026-09-21). Its general tool is
   `clos_rel_of_ueq_sources`, the TERM form of the recipe
   `ctxs_rel_of_sources` uses at a context: two sources equal up to
   universes, in contexts that are, under two related typed
   substitutions, are related closures, since their normal forms agree by
   `deep_normal_ueq` and `clos_rel_of_normal` transports them. On top of
   it, `cstr_indices_clos` relates the declared indices of a constructor
   at two instances the comparator accepts under two related
   substitutions of the constructor's own context; each index is typed
   there by the `on_cindices` field of `on_constructor`, reached through
   `PCUICChainProdInj.ctx_inst_all_typed` and moved to an instance by
   `typing_subst_instance_decl`. It is the closure form of
   `PCUICChainProdInj.cstr_indices_conv`, which does the same for
   declarative conversion, and `branch_indices_clos` is its instance at
   the branch substitution, whose typing is
   `PCUICBranchSpine.branch_decl_subslet` and whose relation is
   `branch_index_subst_clos`. The substitution is turned from a `subslet`
   into a function by `subslet_well_subst` at the empty extension
   followed by `well_subst_app_inv`, as `proj_subst_typed` does.

   The assembly is proved in its two general steps (2026-09-21).
   `clos_rel_lift_subst` takes the two return types to the two reducts: a
   body related in a context extended by the predicate context, lifted
   past the branch context and instantiated by two related substitutions
   of the lifted predicate context, stays related. The renaming that
   inserts the branch context between the ambient context and the
   predicate context is the same on both sides, which is what
   `clos_rel_rename` asks for, and it is `nren_app` of `nren_weaken`;
   `subslet_well_subst` at the empty extension then turns the spine
   substitution into a function for `clos_rel_inst`. `clos_rel_of_reducts`
   closes the gap the missing binder congruence leaves: two types whose
   weak-head reducts are related closures are themselves related, given
   the deep lemma at the left reduct, since `deep_type_reduct` keeps the
   normal form and `clos_rel_of_nf` rebuilds a closure from equal normal
   forms. It takes the `K_prop` instance as a hypothesis, because at the
   neutral match rule that comes from the induction.

   The branch types of two related matches are now related
   (`case_branch_type_rel`, 2026-09-21), which is the third and last
   component of `branches_rel` to be proved: the context component is
   `case_branch_ctxs_rel`, the body component `case_branch_body_rel`.
   It reads both branch types through `branch_type_spine_subst`, relates
   the two spines by `branch_indices_clos` and `branch_ctor_clos`, lifts
   the return type over the branch context by `weakening_typing`, and
   hands everything to `clos_rel_of_telescope_app`. Its one non-obvious
   side condition is that the two predicate contexts have equal length,
   which goes through `case_predicate_context_eq` at both predicates and
   then the alpha to the declaration. It takes the deep lemma as a
   hypothesis quantified over the reduct, `forall R, whred ... R ->
   K_prop (nj_type ... R nT sT)`, because the reduct only appears once
   `branch_type_spine_subst` has produced the spine.

   The builder `case_branches_rel` assembles them (2026-09-21): an
   induction over the constructor list in lockstep with the two `All2i`
   of `case_branch_typing` and the `clos_brs` the relation carries,
   carrying `declared_constructor` through the index shift as a lookup
   hypothesis over `nth_error`. It takes the deep lemma as the hypothesis
   `forall j, normal_derivation Σ j -> K_prop j`, which is exactly the
   type of `deep_closure`, so the caller passes that theorem; the
   per-branch instance at a reduct is then `deep_type_reduct` followed by
   it. Two small things it has to work around: `wf_branch` lives in
   `Prop`, so the head and tail of `Forall2 wf_branch` are extracted
   inside `assert`s whose goals are propositions, as the inversions of
   `assumption_context` are; and `+` is `sum` under `type_scope`, so the
   index arithmetic in its statement is written `(k + i)%nat`.

   What the builder still asks its caller for is the parameter
   substitution that `case_branch_ctxs_rel` needs, which the `ind_inst`
   side condition gives through `ctx_inst_spine_subst` and
   `subslet_well_subst`, and the two return-type typings.

   The rule itself, `oj_case`, is mapped but not written (2026-09-21).
   Both inversions work: `neutral_rel_case_full` returns every component
   the congruence carries, including the relevance of the inductive that
   `neutral_case_right` needs to rule out the two irrelevant match rules,
   and `PCUICIotaTyping.inversion_Case` turns each side's typing into its
   `case_side_conditions` and `case_branch_typing`, which is what
   `case_branches_rel` and `case_result_type_rel` consume.
   `spine_prod_telescope` moved from PCUICNormalCompleteness.v into this
   file so that the spine relation can be built here.

   The parameter substitution is proved (`case_params_subst_typed`,
   2026-09-21): `ctx_inst_spine_subst` turns the `ind_inst` side
   condition into a spine over the parameters AND the indices, whose
   substitution is the reversed spine because the declared telescope is
   let-free, so `subslet_app_inv` splits off the parameter prefix once
   the index count is known, which comes from `ctx_inst_length` and
   `onNpars`. The smash is then the identity, again by let-freeness, and
   `subslet_well_subst` at the empty extension followed by
   `well_subst_app_inv` turns the subslet into the substitution the two
   context relations ask for. It has to sit below `well_subst_app_inv` in
   the file, which is why it is not next to `case_pred_ctxs_rel`.

   The type link is proved too (`type_link_of_reduct`, 2026-09-21), and
   it is general rather than specific to matches. It cannot be read off
   `case_result_type_rel` directly, because the inferred type a
   derivation ends at is a REDUCT of the type it computes, and `clos_rel`
   is not stable under reduction; so the lemma takes the two unreduced
   types, uses the deep lemma at them to see that their normal forms
   agree, `deep_type_reduct` to see that the left reduct keeps the left
   normal form, and `clos_rel_of_nf` to rebuild a closure from the reduct
   to the right unreduced type. The right end of the link is weak-head
   agreement, which the right reduction supplies through
   `wagree_of_red`. Composed with `case_result_type_rel` it gives the
   link the match rule needs, and the sorts come from `beta_telescope`,
   whose first component types the result type at the predicate's sort.

   The rule is proved (`K_neutral_case`, 2026-09-21). It inverts both
   sides with `neutral_rel_case_full` and `neutral_case_right`, turns
   each side's typing into its side conditions with
   `PCUICIotaTyping.inversion_Case`, builds the six component relations
   and reads the `nfCase` off them, with the inferred types linked by
   `case_result_type_rel` and `type_link_of_reduct`. Like the builders it
   feeds on, it takes the deep lemma as the hypothesis `forall j,
   normal_derivation Σ j -> K_prop j`, so it does not yet DISCHARGE the
   `oj_case` obligation: `deep_closure` still uses `hopen` for the match
   cases, and closing that loop is the well-founded restructuring of item
   3 below, where this lemma becomes one case of the single induction.

   The other two components of the neutral match rule are proved too
   (2026-09-21). The spine is `ind_arity_tele_rel`: the parameters and
   indices of two related matches instantiate one declared arity at two
   universe instances the comparator accepts, so `tele_rel_walk` relates
   the two telescopes. It is the middle of `complete_ind` for two
   contexts rather than one, and it takes the two `prod_telescope`s as
   hypotheses rather than calling `spine_prod_telescope`, which lives
   downstream in PCUICNormalCompleteness.v; the caller supplies them.
   The inferred types are `case_result_type_rel`, through
   `clos_rel_of_telescope_app0`, the unlifted form of
   `clos_rel_of_telescope_app`: a match's result type is the predicate
   term applied to the indices and the scrutinee, with no lift, so the
   reduct closure is a plain instantiation and the renaming step of
   `clos_rel_lift_subst` is not needed. Its spine comes from
   `PCUICCasePredicate.case_predicate_spine_subst`. A `type_link` is then
   that closure, `wagree_of_red whred_refl` on the right, and the typing
   of the right result type.

   Those two are combined in `clos_rel_of_telescope_app`: two lifted
   lambda telescopes applied to related spines of themselves are related
   closures. That is the branch type in the shape
   `branch_type_spine_subst` gives it, so what is left for the branch
   types is only to feed it the match's data at the neutral match rule.
   Its spine hypothesis is an `All2` over the arguments, which
   `branch_indices_clos` and `branch_ctor_clos` supply; the substitution
   of a let-free telescope is the reversed spine
   (`context_subst_assumption_rev`), which is how the argument relation
   becomes the substitution relation `clos_rel_lift_subst` needs. What
   remains needs the match's `case_side_conditions` and the induction
   hypothesis, and so belongs to the `oj_case` assembly. It reads the spine
   substitution of `branch_type_spine_subst` as `List.rev` of the spine,
   turns it into a `clos_sub` over the predicate context extended by the
   shift past the branch context, and transports the closure of the two
   return types along it with `clos_rel_inst`; `lifted_telescope_whred`,
   `deep_type_reduct` and `clos_rel_of_nf` then give the branch-type
   component of `branches_rel`. After that, the neutral match rule still needs the
   `tele_rel` for the spine over `idecl.(ind_type)` through
   `tele_rel_walk`, as `complete_ind` does, and the `type_link` between
   the two `case_result_type`s, which is the same lambda telescope again
   and so takes the same detour.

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
   size of the left term.** Re-audited 2026-09-21, after the match and
   fixpoint rules. The first blocker below is gone; two remain, and a
   third has come into view that changes what the restructuring has to
   be.

   `deep_closure` is a STRUCTURAL induction on the left derivation
   (`induction h`), so a case may use the lemma only at sub-derivations.
   `K_neutral_case` and `K_neutral_fix` do not respect that. Most of
   their uses are at sub-derivations the inversions return, but each also
   uses it at a derivation obtained from `deep_type_normalization_in`:
   the match's result type, the fixpoint's spine result type, and the
   intermediate types inside `tele_rel_of_clos`, `clos_rel_red2` and
   `clos_rel_ueq_r`. Those derivations are neither sub-derivations of the
   left one nor about subterms of the left term, so no measure on either
   justifies them, and merging the three proofs into one induction will
   not by itself.

   This is not an accident of how the rules were written: it is what the
   technique costs. Recovering a closure from equal normal forms
   (`clos_rel_of_nf`) means invoking the deep lemma at whatever types are
   in hand, and that is what made the branch types, the type links and
   the spine walk possible at all.

   Stratifying by judgment kind does NOT rescue it. The proposal was to
   prove the lemma first for all TYPE judgments, by an induction that
   never leaves them, and then use it freely elsewhere; every problematic
   use is at a type. But the type fragment is not closed under
   sub-derivations, and the rules say so directly. `dn_type_neutral`
   premises `nj_neutral Γ A nA (tSort s') S`, so a type that is a neutral
   descends into a NEUTRAL judgment; `dn_type_ind` premises `nj_spine`,
   so an applied inductive descends into a SPINE judgment. Both of those
   descend in turn into TERM judgments: `dn_neutral_app` premises
   `nj_normal Γ a na' A nA s1` for its argument, and `dn_spine_cons`
   premises `nj_normal Γ a n A nA s`. So an induction over type
   judgments reaches term judgments in two steps, and there is no
   independent type-level lemma to prove first (checked 2026-09-21).

   What is left, then, is one of three. Either the rules are rewritten so
   that no use falls outside the sub-derivations, which for
   `K_neutral_case` means building the type link from `DE` and `DTc`,
   the only sub-derivations about types it has, and those describe the
   SCRUTINEE's type rather than the result type. Or a measure is found
   that dominates both the derivation and the types normalised along the
   way; note that a match's result type is built from the match's own
   parameters, indices, return type and scrutinee together with data
   from the FIXED environment, so a measure combining term size with an
   environment constant is not obviously hopeless. Or the deep lemma is
   proved by a different global argument altogether, not by induction on
   the derivation. Choosing between these is the next decision, and it
   is a design decision, not a repair.

   The head predicate a fixpoint congruence needs is in place
   (`fix_headed` in PCUICNormalSimTerm.v, 2026-09-21), alongside
   `atom_head` and `case_headed`: it traverses the same spines of
   applications and projections, and the six pairwise exclusion lemmas
   let a three-way head analysis replace the present two-way one. The
   congruence itself is still to come, and one wrinkle is worth knowing
   before it is written. `dn_neutral_fix` concludes about
   `mkApps (tFix mfix idx) args`, the whole application, as
   `dn_neutral_case` does about a match; so the faithful congruence
   concludes about `mkApps` too. That is not a constructor application,
   so `inversion` will not invert it the way `neutral_rel_case_full`
   inverts `nr_case`, and the inversion lemma has to be written by
   induction with a `noconf` on the shape, as the derivation-level
   inversions are. The alternative, relating the bare `tFix` and letting
   `nr_app` build the spine, does not work: a bare fixpoint is not
   neutral, so `neutral_rel_whne` could not prove `whne` of it, and
   `nr_app` has to be GUARDED against fixpoint heads anyway, because
   `neutral_app_right` needs the function of a related application not to
   be a fixpoint application, which today comes from `neutral_rel_head`
   and would stop being true.

   The congruence is proved (`nr_fix`, 2026-09-21). It relates two
   fixpoints at the complete application spine, as `dn_neutral_fix` takes
   them, carrying the two blocks, the two spines and the two `whne`
   witnesses; the witnesses are needed because the relation between the
   spines says nothing about the recursive argument, so
   `neutral_rel_whne` could not otherwise reproduce stuckness on the
   right.

   The guard that keeps the shapes apart is `isFixApp`, not
   `fix_headed`. `dn_neutral_app` already carries `isFixApp f = false`,
   so mirroring it exactly keeps `nr_app` and `nr_fix` disjoint: a
   fixpoint spine is then application frames only, projections over a
   stuck fixpoint stay with `nr_proj`, and `neutral_rel (tApp f a) N'`
   can come from `nr_fix` only when `isFixApp f = true`. So
   `neutral_rel_app_inv` keeps its two alternatives and merely takes
   `isFixApp f = false` as a hypothesis, which every caller has from its
   derivation; `K_neutral_app` takes it too and passes it on.
   `neutral_rel_isFixApp` is what carries the guard to the right-hand
   side: related neutrals are fixpoint applications together, which the
   head analysis alone cannot give. An earlier attempt guarded with
   `fix_headed` and failed here, because that predicate also traverses
   projections.

   Two supporting pieces. `neutral_rel_head` is now three-way, with
   `fix_headed` as the third alternative, and its nine consumers take
   it. And `inversion` cannot see that a fixpoint application is not a
   match, a sort or a projection, because `mkApps` is a function, so
   `fix_app_not`, `fix_app_not_isfix` and `fix_app_not_app` refute those
   shapes from the head predicates; they sit outside the section, since
   an `Ltac` declared inside one does not escape it.

   What the congruence does not yet come with is its deep-lemma rule.
   That is the explicit obligation `oj_fix`, exactly where `oj_case` was
   before `K_neutral_case`: the fixpoint analogue reads the normal form
   off the block, through `closure_mfix`, and off the spine over the
   declared type, through `closure_spine`. The block half is ready
   (`mfix_rel_of_clos_mfix`, 2026-09-21: the congruence of the closure
   relation for a mutual block and the motive the deep lemma takes carry
   the same data). Two things are not, and they are why the fixpoint rule
   is harder than the match rule rather than parallel to it.

   Where the result types are carried is settled, and not the obvious way
   (2026-09-21). Carrying them INSIDE `tele_rel`, by giving `tr_nil` a
   `clos_rel Σ Δ Δ' T T'` field, does not work: `tele_rel_expand_l`
   prepends a reduction to the left type, and for the EMPTY spine the
   start is the endpoint, so it would have to turn
   `clos_rel T1 T'` into `clos_rel T T'` for `whred Σ Δ T T1`, that is,
   close the relation under left expansion, which needs the deep lemma
   and would be circular inside its own proof. Two shapes work instead:
   give `tele_rel_expand_l` the side condition `l = [] -> clos_rel Σ Δ Δ'
   T T'`, which its two callers in `tele_rel_of_sources` can supply from
   the source machinery; or leave `tele_rel` alone and have the BUILDER
   return the endpoint relation in its conclusion, `tele_rel Δ Δ' T T'
   args args' × clos_rel Σ Δ Δ' U U'`, walking the two spine derivations
   in lockstep so that `U` and `U'` are the result types those
   derivations name. The second is the smaller change and does not touch
   any existing consumer.

   The two compositions the walk needs are proved (2026-09-21).
   `type_link_of_clos` turns a closure between two types into a link, so
   `link_prod` can be applied to it; and `clos_rel_ueq_r` composes a
   closure with universe equality on the right, which is needed because
   `link_prod` returns the right product's domain and codomain only up to
   `ueq`. Its proof is the expected one: the normal forms agree by the
   deep lemma on the left and by `deep_type_ueq` on the right, and
   `clos_rel_of_nf` rebuilds the closure.

   The spine walk is proved (`tele_rel_of_clos`, 2026-09-21): two
   related types, applied to related spines, give a related telescope AND
   related result types, which is what a stuck fixpoint needs at both
   ends, for its normal form and for its inferred type. It takes the deep
   lemma as a hypothesis, as the other builders do.

   The walk is an induction on the argument list. At the empty spine,
   `spine_nil_red` reduces each type to its result type and
   `clos_rel_red2` carries the closure across both reductions. At a
   cons, `spine_cons_right` inverts both sides to products, absorbing
   lets and steps into one reduction each; `clos_rel_red2` follows the
   left reduction; `link_prod_red` splits the right one, returning the
   reduction that found it, so weak-head determinism identifies its
   product with the one the right derivation reduced to and the `ueq`
   slack disappears. `tr_cons` then takes the components directly, and
   the tail recurses on the two codomains instantiated by the argument,
   through `clos_rel_inst` along `a ⋅ ids` typed by `well_subst_cons`,
   with the codomains retyped by `type_inst`.

   The spine has no source to walk. For an inductive, both telescopes are
   instances of ONE declared arity at two universe instances, which is
   what `ind_arity_tele_rel` exploits through `tele_rel_walk`; for a
   constructor, likewise. For a fixpoint the two telescopes are the
   declared types of the two BLOCKS, which are different terms related
   only as closures, so `tele_rel_walk` does not apply and nothing else
   in the tree builds a `tele_rel` from a closure between the two types.
   That builder has to be written: an induction on the spine that, at
   each step, presents both types as products with related domain and
   codomain (the `head_rel_prod_inv` and `link_prod` machinery), takes
   the argument from the related spine, and recurses on the two
   instantiated codomains. It needs the deep lemma at the types, which
   at this rule is the induction hypothesis.

   The type link has no result type to point at either. `closure_spine`
   returns the equality of the two spine normal forms and nothing about
   where the two spines END, whereas the inferred type of the neutral IS
   that endpoint. So either the spine walk has to return its result
   types related, or the link has to be recovered another way; the
   match rule sidestepped this because a match's result type is computed
   from its own syntax.

   The right derivation is inverted by `neutral_fix_app_right`
   (2026-09-21), which moved up into PCUICNormalDeep.v as
   `spine_prod_telescope` did and was generalised there to the APPLIED
   fixpoint, `mkApps (tFix ds idx) args`, keeping the spine;
   `neutral_fix_right` remains as its instance at the empty spine, which
   is what `complete_fix` uses, and `deep_normal_fix_inv` stayed behind
   since only completeness needs it. The generalisation costs one case
   the unapplied version did not have: an applied fixpoint IS an
   application, so `dn_neutral_app` has to be ruled out, and it is ruled
   out by its own premise, since the function of such an application
   would be a fixpoint application and the rule requires `isFixApp f =
   false`. The two fixpoint spines are then identified by
   `mkApps_eq_inj`, whose side conditions are `isApp (tFix _ _) = false`
   on both sides.

   The relation is inverted by `neutral_rel_fix_full` (2026-09-21), the
   fixpoint counterpart of `neutral_rel_case_full`, returning every
   component `nr_fix` carries. It discards `nr_app` the same way the
   derivation-level inversion does, by that rule's own `isFixApp` guard,
   and identifies the two spines with `mkApps_eq_inj`. The two
   inversions are now symmetric, one for each side.

   `neutral_fix_app_right` also returns `whred Σ Γ A0 A`, the reduction
   from the spine's result type to the type the neutral is finally at,
   as `neutral_case_right` does; `type_link_of_reduct` needs it, since
   the walk relates the spines' RESULT types while the derivation may
   have reduced past them. The unapplied corollary drops that component,
   so `complete_fix` is unaffected.

   A standing rule for this development: a lemma must not ask for a
   hypothesis that something in the tree already proves; it takes the
   inputs of the proving lemma and calls it, so that a signature shows
   what is really open. Two places were tidied on 2026-09-21.
   `ind_arity_tele_rel` took the two `prod_telescope`s; it now takes the
   two spine derivations and calls `spine_prod_telescope`, which became
   possible when that lemma moved up out of PCUICNormalCompleteness.v.
   `case_branches_rel` took the two parameter substitutions and their
   `clos_sub`; it now takes `declared_inductive` and derives all three,
   the substitutions by `case_params_subst_typed` from the side
   conditions it already had, the relation from the parameters'
   `clos_list` it also already had.

   Two hypotheses that look similar are NOT of this kind and must stay.
   The deep lemma, `forall j, normal_derivation Σ j -> K_prop j`, is
   proved only relative to `hopen`, which `K_neutral_case` and
   `K_neutral_fix` are themselves discharging, so wiring `deep_closure`
   into them would be circular. And `case_pred_ctxs_rel` and
   `case_branch_ctxs_rel` keep their substitution hypotheses: they are
   the low-level lemmas, called where those are already in hand.

   The rule is proved (`K_neutral_fix`, 2026-09-21). It takes both sides
   apart with `neutral_rel_fix_full` and `neutral_fix_app_right`,
   compares the blocks through `mfix_rel_of_clos_mfix`,
   `ctx_rel_fix_context` and the deep lemma at `nj_mfix`, walks the
   spines with `tele_rel_of_clos` and compares them with the deep lemma
   at `nj_spine`, and links the inferred types with
   `type_link_of_reduct` from the walk's result types. The declared type
   the walk starts from does NOT have to be dug out of the typing of the
   application: the block's own derivation carries it, one
   `nj_type Γ d.(dtype) _ _` per entry, which `mfix_nth_type` reads off
   at the index. Like `K_neutral_case` it takes the deep lemma as a
   hypothesis, so it does not yet DISCHARGE `oj_fix`; that is the
   well-founded restructuring, where both rules become cases of the
   single induction.

   (Superseded 2026-09-21: fixpoints are now in the relation, with their
   congruence and their rule. What follows records why they had to be.)

   First, fixpoints are not in the neutral relation at all. `clos_rel`
   has `cr_fix`, but `neutral_rel` stops at `nr_case`, and
   `neutral_rel_head` accordingly says the head of a related neutral is a
   variable, a constant or a match. So the deep lemma cannot yet even
   STATE the comparison of two stuck fixpoints. The fixpoint half of
   item 1 has to be done, and then its deep-lemma rule, which is the
   fixpoint analogue of everything the match needed: a congruence
   carrying the declared types and the bodies in the two fixpoint
   contexts, its full inversion, and a rule assembling the normal form
   from `closure_mfix`.

   Second, all six fields of `ClosureObligations` are still assumed:
   `SimCaseFireObligation` (the three ways a match fires),
   `SimFixObligation`, `SimStuckObligation`, and the three presentation
   counterparts. Nothing in the tree discharges any of them; four files
   take the record as a `Context`.

   Third, `K_neutral_case` closes the `oj_case` case only. The `oj_type`
   and `oj_term` cases of `KOpenObligation`, a stuck neutral in type or
   term position, are untouched.

   A caveat on `K_neutral_case` itself, which the restructuring will have
   to answer. It uses its deep-lemma hypothesis at the match's RESULT
   TYPE, whose derivation comes from normalization and is therefore
   neither a sub-derivation of the left derivation nor a subterm of the
   left term. Every other use is at a sub-derivation that
   `neutral_case_right` returns. So either the eventual measure has to
   justify that use, or the type link has to be rebuilt from the
   sub-derivations the rule already has (`DE` and `DTc`, which describe
   the scrutinee's type rather than the result type, so this is not a
   rewrite of a line or two). The structural induction on the closure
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
  signatures. Conversion boundary stays listed as assumed.

## 3a. `iota_irrel_rhs_stmt` was stated too strongly, checked 2026-09-21

Its two conclusions are a SORTING of the case's result type under the branch
context and a SUBSLET built from the eliminations of the scrutinee. The
sorting is an instance of conversion boundary, so it cannot be proved where that
statement stands. It does not need to be proved there: in the induction of
`cumul_typing` it is the induction hypothesis on the rule's own conversion
premise, which is a sub-derivation.

So the sorting became a PREMISE of `IotaIrrelRhsStatement` in
[PCUICOpenStatementsCore.v](pcuic/theories/PCUICOpenStatementsCore.v), and
was dropped from `iota_irrel_rhs_stmt` in
[PCUICIotaTyping.v](pcuic/theories/PCUICIotaTyping.v), whose conclusion is
now the subslet alone. `cumul_typing` supplies the premise from the
induction hypothesis. No statement was added: both names already existed and
both got weaker.

### The remaining subslet is now a theorem, checked 2026-09-21

`Conversion/PCUICIotaIrrelSubslet.iota_irrel_rhs` proves
`iota_irrel_rhs_stmt` outright, under `ind_telescope_let_free` and
`ctor_args_let_free`, the two declaration-telescope restrictions
[PCUICCumulTypingAssembly.v](pcuic/theories/Conversion/PCUICCumulTypingAssembly.v)
already carries. The analysis below is what the proof had to answer; it is
kept because it records why the rule carries the premises it does.

One thing was missing and has been added: the declared relevance. The rule
already had `idecl.(ind_relevance) = Irrelevant`, but neither
`IotaIrrelRhsStatement` nor `iota_irrel_rhs_stmt` carried it, so it was lost
on the way from the rule to the obligation. Both now carry it and
`cumul_typing` passes it. Through `ind_relevance_compat` it pins
`ind_sort idecl` to `sProp`, and `prop_record_ctor_sorts_gen` then puts every
constructor field in `sProp`; `ind_ctors_singleton` reads the single
constructor off `ind_sorts` rather than assuming it.

Two things the earlier analysis did not foresee turned out to carry the
proof. The first is that the emitted matches and the branch-context
VARIABLES they stand for are interchangeable inside a field's type: both
inhabit the same proposition, so `cumul_PI` relates them one entry at a
time, and `typing_subst_congr_list` carries the comparison through the
field's type (`projs_conv_subslet`). That is what types the branch body of
each emitted match, which was the real content. The second is that the
emitted match carries the CONSTRUCTOR's binders where the rule's own branch
carries the branch's, so the comparison is stated over any context
alpha-equivalent to the branch context; alpha-equality leaves every
declaration's type alone, so nothing in the argument sees the difference.

### What blocked the remaining subslet, checked 2026-09-21

Applying `type_Case` to one generated projection leaves five obligations.
Four are inherited verbatim from the outer match's own side conditions:
`eq_npars`, `wf_pred`, `cons`, `wf_pctx`, `conv_pctx`, `ind_inst`,
`not_cofinite`, `no_projs` and `indices_eq` all read off the premise
`Σ ;;; Γ |- tCase ci p c brs : mkApps ptm (indices ++ [c])`, and
`allowed_elim` is the rule's own elimination premise.

The one that is not inherited is `elim_relevance : isSortRel ps
ci.(ci_relevance)`. `make_projections` builds each match with
`mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant`, and the motive is the
FIELD's type, so this obligation says every field of the record sits at a
sort of relevance `Irrelevant`, that is in `sProp`.

That is true for the inductives the rule is meant to apply to, and
`elim_sort_prop_ind` is why: on an inductive whose sort is in the `fProp`
family, `ind_kelim = IntoAny` holds only in the one-constructor case with
`forallb Sort.is_prop` on the constructor's argument sorts. It also yields
`#|ind_ctors idecl| = 1`, which the singleton branch list needs for
`wf_branches`. So the hardcoded `Irrelevant` is not itself the defect.

The defect is that the rule does not carry what that argument needs, and
the tree's one lemma of the family cannot be reached.
`PCUICProjFieldSort.prop_record_ctor_sorts` proves exactly "the single
constructor of a propositional record has propositional arguments", but it
is gated on `declared_projection Σ p mdecl idecl cdecl pdecl`, which
requires `nth_error idecl.(ind_projs) p.(proj_arg) = Some pdecl`. Any match
on the inductive, including the rule's own left-hand side, forces
`no_projs : idecl.(ind_projs) = []`. The two are incompatible, so that lemma
can never apply to an inductive this rule operates on, although its proof
uses the projection declaration only to extract `ind_kelim = IntoAny`, which
the rule supplies directly.

Two things are therefore needed, and neither is `make_projections`:

- generalise `prop_record_ctor_sorts` to take `ind_kelim = IntoAny` and
  `ind_sort idecl = sProp` in place of `declared_projection`;
- supply `ind_sort idecl = sProp`. The rule gives `is_irrelevant` of the
  scrutinee's type, which is `∑ s, typing Σ Γ A (tSort s) × isSortRel s
  Irrelevant`. Turning that into a statement about `ind_sort` means knowing
  the type of `mkApps (tInd i u) args` is `tSort (ind_sort idecl)@[u]`, and
  the route to that goes through the arity spine and the chain machinery,
  which is where the conversion-boundary circularity of section 3b lives. Adding
  `ind_sort idecl = sProp` as a premise of `cumul_iota_irrel` avoids that and
  is the smaller change; it is implied by the premises the rule already has,
  so it does not widen the rule.

That subslet is not blocked the way `proj_arg_typing_stmt` is.
`make_projections` eliminates the scrutinee by MATCHING, not by projecting:
each entry is a `tCase` on `c` whose single branch returns a variable. So
there is no constructor application to invert and no appeal to `cumul_proj`.
Typing the entries is `type_Case` at each one, which is why the rule carries
`forall s', is_allowed_elimination idecl.(ind_kelim) s'`. Building it is an
induction over the argument telescope with the substitution growing as it
goes, and it looks self-contained.

## 3b. Why `proj_arg_typing_stmt` is blocked, checked 2026-09-21

`ProjRhsStatement`, one of the five conversion-boundary residues, reduces by
`PCUICIotaTyping.proj_rhs_typing` to `proj_arg_typing_stmt`: the projected
argument of a constructor application has the declared projection type,
instantiated by the scrutinee and the parameters. An attempt to prove it ran
into two separate circularities, and neither is visible to the compiler,
since a circular discharge type-checks. Do not close either loop.

**The constructor spine.** Getting at the argument at all means inverting
`Σ ;;; Γ |- mkApps (tConstruct ind 0 u') args : mkApps (tInd ind u) args'`
along the constructor's declared telescope. The tree's only such inversion
is `PCUICConstructSpine.construct_ind_ind_eq`, which takes
`telescope_chain_app Σ` and `ind_telescope_chain_ind Σ`. Every prover of
either one takes conversion boundary: `telescope_chain_app_of` has
`gaps : CumulTypingStatement Σ` as its first argument, and both
`ind_telescope_chain_ind_of_inj` and `ind_telescope_chain_ind_of` name
`gaps` in their `Proof using`. So the inversion cannot be used to discharge
a residue of conversion boundary.

**Projections against fields.** Even granted the spine, the type read off
it is the argument's type under the PRECEDING ARGUMENTS, while
`pdecl.(proj_type)` is, by `on_projection`, the same type under the
PRECEDING PROJECTIONS of the scrutinee. Identifying the two is exactly rule
`cumul_proj`, whose right endpoint is what `proj_arg_typing_stmt` is being
asked to type. The commentary on `PCUICConstructSpine.v` already records
this and the reason it is not a circle upstream: there the conversion is
untyped and subject reduction comes afterwards, whereas on this branch the
two are one statement.

The record eta route suggested there was checked and does not close the
gap on its own. `PCUICRecordEta.record_proj_telescope`, discharged
gaps-free by `PCUICNormalRecord.deep_record_proj_telescope` (`Proof using
wfΣ norm`), does type every `tProj p_i c` at
`subst0 (c :: List.rev args) pdecl.(proj_type)@[univ]`, which is the
conclusion's type exactly. What it does not give is any typing for the
constructor's own i-th argument, so it moves the second obstacle without
touching the first.

The architecture that would resolve both is a simultaneous induction:
prove conversion boundary and the reduct typings together over
`PCUICCumulSize.typing_cumulSpec0_size_ind`, so the spine inversion may use
conversion boundary at strictly smaller derivations. That is a restructuring of
the whole layer, not a lemma, and it should be planned before it is started.

### The first obstacle is gone, 2026-09-23

That restructuring is the one section 3c describes, and it has since landed
for relevant iota. Once it had, the constructor spine stopped being an
obstacle for projections too, and
[PCUICBoundedProj.v](pcuic/theories/PCUICBoundedProj.v) collects what the
projection case now has. Nothing in it uses `CumulTypingStatement`; every
use of conversion boundary is `GapsBelow` at the projection's own typing
premise, which is under the node's `PCUICCumulSize.cumul_size`.

`inversion_Proj_bounded` is `PCUICIotaTyping.inversion_Proj` with the size
bookkeeping the latter does not carry. Only `type_Proj` and `type_Cumul`
conclude at a `tProj` subject and in both the scrutinee's typing is a
sub-derivation, so the scrutinee is typed at an applied inductive strictly
below the bound. This costs nothing at all, not even sort coherence.

`construct_args_length_below` supplies the length premise the iota rule
carries and `cumul_proj` does not. A constructor application typed at an
applied inductive has consumed its whole telescope: `arity_spine_ass_split`
says a spine over a let-free telescope with a rigid conclusion either
exhausted it or stopped at a product, and a product does not convert to an
applied inductive (`PCUICSortedInjectivity.sno_conf_ind_prod` on the sorted
conversion the bounded spine returns).

`proj_field_typing_below` is then the projected argument typed at the
constructor's DECLARED field type, under the preceding arguments, read off
`PCUICBoundedIota.construct_at_ind_below`'s argument subslet. The
declaration it is typed at is the `j`-th entry of `cstr_args` counted from
the inside, which is the entry `on_projection` stores the `j`-th
projection's type from; under `ctor_args_let_free` and
`ind_telescope_let_free` the smashing that invariant applies is the
identity, so the two lookups agree on the nose and what is left is a
difference of SUBSTITUTIONS into one declaration type.

### The second obstacle is an induction, not a circle, 2026-09-23

The note above says that identifying the two substitutions is rule
`cumul_proj`, whose right endpoint is what is being typed. That reading is
too strong. The substitution at index `j` mentions the projections at
indices strictly BELOW `j`, never the one being typed, so what it asks for
is the statement at every smaller index: an induction on the projection
index, which is the same induction
`PCUICProjTypeValid.declared_projections` already runs to type the stored
projection types themselves.

The step of that induction is `proj_step_conv` of the same file, and it is
free. Rule `cumul_proj`'s only premise is the projection's own typing, and
`proj_typed` supplies it from the scrutinee's by `type_Proj`, the sorting
coming from `PCUICValidityProj.validity_Proj`; so the conversion
`tProj p_j c ≡ a_j` exists at the canonical type at every index. Its right
endpoint is typed by the induction hypothesis rather than by endpoint
typing, which is what makes this not a circle.

The de Bruijn work between them is done and the obligation is discharged;
"The projection inside conversion boundary" below says how.

## 3c. `IotaRhsStatement` and the size induction, checked 2026-09-22

`PCUICIotaTyping.iota_rhs_typing` reduces it to `branch_spine_subst_stmt`,
whose only prover is `Conversion/PCUICChainProdInj.branch_spine_subst_of`.
That takes `telescope_chain_app Σ`, and both provers of that name
`gaps : CumulTypingStatement Σ`:
`PCUICInjectivity.telescope_chain_app_of_inj` lists it explicitly, and
`PCUICChainProdInj.telescope_chain_app_of_letin` passes it by hand. Since
`IotaRhsStatement` is one of the four hypotheses
`Conversion/PCUICCumulTyping.cumul_typing` needs in order to produce
`CumulTypingStatement`, discharging it with an UNRESTRICTED `gaps` closes a
loop that type-checks and proves nothing. `ProjRhsStatement` is blocked on
the same constructor spine, so the two are one problem, not two.

### The bound is what is missing, not the spine

An unrestricted `gaps` is circular; a `gaps` restricted to strictly smaller
derivations is not, and it is enough. In the `cumul_iota_rel` case the
constructor's typing `ht` is a PREMISE of the conversion derivation, so
`typing_size' ht < cumul_size c`, and every conversion nested inside `ht` is
smaller still. The chain the telescope machinery walks is built from `ht`,
so every conversion boundary it needs sits strictly below the derivation being
analysed.

`PCUICCumulSize.v` already has the induction, and the size measure already
counts the right premise: `cumul_size` of a `cumul_iota_rel` derivation is
`S (max (typing_size' Ht) ...)` with `Ht` the constructor application's
typing, so `typing_size' Ht < cumul_size c` holds by computation.

Two principles live there and the difference matters.
`typing_cumulSpec0_ind` is the per-constructor mutual one, with premises
already conjoined to the motive; seven files use it, and it does NOT expose
the bound, so it cannot reach conversions nested inside a typing premise.
`typing_cumulSpec0_size_ind` is the raw well-founded one, and its cases do
hand back both motives at EVERY strictly smaller derivation of either kind,
which is exactly the bounded `gaps` wanted. It has no users anywhere in the
tree. `cumul_typing` currently uses the plain `cumulSpec0_ind_all`, which is
why the fact is unavailable to it.

Note that the plain induction alone does not do it: `cumul_iota_rel` carries
no `cumulSpec0` premise at all, so that case has no induction hypothesis to
appeal to. The trick that works for `cumul_iota_irrel`, where the sorting
comes from the IH on the rule's own conversion guard, has nothing to bite on
here. The size measure is what supplies it.

### What the work actually is

Not a new constructor-spine theory built on deep normalization, which was
the first guess. It is:

- restate `telescope_chain_app`, and the chain lemmas it rests on, so that
  the conversion boundary they consume is bounded by the derivation they are
  given rather than being a bare `CumulTypingStatement`;
- give `PCUICCumulSize.v` a per-constructor principle that also passes the
  bound down to each case, which is `typing_cumulSpec0_ind` with the `Xt`
  and `Xc` of its `ConjHelpers` section exposed rather than consumed, and
  reprove `cumul_typing` by it instead of by `cumulSpec0_ind_all`, so that
  the bounded form is available in each case without inverting the rules by
  hand;
- then `branch_spine_subst_stmt`, and with it `IotaRhsStatement`, and by the
  same spine `proj_arg_typing_stmt` and `ProjRhsStatement`.

### Where the bound breaks, checked 2026-09-22

That risk was checked and it MATERIALISES, at one specific place. Every use
of `gaps` in PCUICTelescopeChain.v is `cumulSpec0_typing_of_boundary`
applied to a STEP of a chain: `chain_left_typed` at line 66,
`chain_target_sortings_of` at 78, `type_chain` through the latter, and
`letin_sort_inv_of` through `type_chain`. For the chain the caller supplies,
and for the `tLetIn` branch of `telescope_chain_app_of`, those steps are
sub-derivations and the bound threads.

The assumption branch is the exception, and it is the branch that consumes
the argument. It calls `hInj : chain_tProd_inj Σ`, whose statement is

    Chain Σ Γ (tProd na0 A0 D0) (tProd na A B) ->
    Chain Σ Γ A A0 × Chain Σ (Γ ,, vass na0 A0) D0 B

and then uses `gaps` on the OUTPUT chain, at
`type_chain gaps ha chdom`. Those output chains are not sub-derivations of
the input: both provers build them by propagating through weak-head
reduction, `chain_tProd_inj_of` through `chain_prod_gen` and
`chain_tProd_inj_deep` through `chain_propagate_deep`, and neither states
any size relation to the input chain. `chain_tProd_inj_deep` additionally
consumes `gaps` itself, and `chain_tProd_inj_of_inj` lists it too.

So the bounded `gaps` is enough for the chain-walking layer and not enough
for injectivity. Closing this route therefore needs, beyond the two steps
above, a size-tracking form of `chain_tProd_inj`: injectivity would have to
return chains whose steps are bounded by the input's, and be reproved that
way, without itself consuming an unrestricted `gaps`. That is the piece to
size up before committing to this route, and it is not obviously smaller
than the constructor-spine-from-normalization alternative it was meant to
replace.

Collapsing the chain to a single conversion to avoid the retyping does not
help: the steps sit at different sorts, and composing them needs sort
uniqueness, which needs conversion boundary again.

### The route that does work: decorate the chain, checked 2026-09-22

Bounding `gaps` is the wrong repair. `gaps` enters PCUICTelescopeChain.v in
exactly one way, to discover that the TARGET of each chain step is a type,
which is what `type_Cumul` wants when a term is transported along the step.
A chain that CARRIES those sortings needs no conversion boundary at all, and the
transport in that form already exists:
`PCUICSortRelevance.type_chain_with_sortings` takes
`chain_target_sortings ch` and is `gaps`-free. The decoration is already in
the tree as `Conversion/PCUICAlgoConvBeta.typed_cumul_path`, introduced for
this very reason; its comment says keeping it avoids assuming specification
conversion boundary.

This is the route to take, because soundness must not rest on a
normalization argument, which is what the constructor-spine alternative
would have cost. The shape is:

- `chain_tProd_inj_sorted`: injectivity taking and returning chains with
  their sortings. This replaces the size-tracking that was shown above not
  to thread, and it is a property of injectivity rather than a bound
  relating two derivations, so it does not inherit the reduction-propagation
  problem.
- `telescope_chain_app_sorted`: the telescope application taking a sorted
  chain, plus the SOURCE's sorting separately, since
  `chain_target_sortings` covers targets only. Every caller has the source
  sorting: it is the declared type the telescope belongs to.
- then `branch_spine_subst_stmt` and `IotaRhsStatement` with no `gaps` and
  no normalization, and `ProjRhsStatement` off the same spine.

### What landed, 2026-09-22

`telescope_chain_app_sorted` of PCUICIndSpine.v is the decorated statement,
and `PCUICTelescopeChain.telescope_chain_app_sorted_of` proves it from
rigid-head no-confusion and the decorated product injectivity alone: no
`gaps`, no normalization. Four things are worth recording.

The decorated injectivity did not have to be invented.
`TypedProductPathInjectivity`, written for the beta proof, already had
exactly the statement this section wanted from `chain_tProd_inj_sorted`, so
there is one statement rather than two. It now sits in PCUICTelescopeChain.v
beside `chain_tProd_inj`, with the two bridges between them, and
Conversion/PCUICAlgoConvBeta.v takes it from there. The decorated-path
vocabulary it is phrased in (`typed_cumul_path`, `tcp_refl`, `tcp_cons`,
transitivity, transport along a path) moved down to
Conversion/PCUICSortRelevance.v beside `Chain` and `chain_target_sortings`,
which is what lets the telescope layer speak it at all; substitution and
weakening of a decorated path stay in PCUICTelescopeChain.v with the chain
lemmas they pair with.

`letin_sort_inv_of` is now a THEOREM and takes no `gaps`. The chain it reads
off the derivation comes decorated for free, a step's decoration being just
the typing `type_Cumul` already carries, so `letin_type_cumul_path` replaces
`letin_type_chain`, and the three steps the proof appends are sorted by
hand: `type_LetIn_sort` for the `tLetIn` itself, and `substitution_let`
followed by weakening for the expanded source. The two callers that used to
pass it `gaps`, Conversion/PCUICDeepTypeJoin.v and
Conversion/PCUICAlgoConvInversion.v, no longer do. This is what makes the
definition branch free, and it removes one of the three facts this file was
said to reduce `telescope_chain_app` to.

`letin_sort_intro`, added earlier the same day, was a duplicate of
`PCUICValidity.type_LetIn_sort` and is gone. The lemma the decorated
`tLetIn` branch needs is that one: the fresh zeta step's target is the OLD
source, the `tLetIn` itself, so it has to be typed at the body's sort `sB`
and not at the caller's `s0`.

The plumbing held one surprise. Threading the source sorting through the
induction also means generalizing the SORT, because the definition branch
hands the induction hypothesis the zeta-reduct at `sB` rather than at the
sort it was called with. The new source is sorted by `substitution_let` on
the body's judgement, which is the one-entry `vdef` substitution the earlier
note predicted.

### The decorated injectivity is proved, 2026-09-22

`Conversion/PCUICChainProdInj.typed_product_path_injectivity_of` proves
`TypedProductPathInjectivity` with no `gaps` and no normalization, from the
algorithmic-conversion interface that section already assumes, and it does
not need (O3) at the whnf layer either. Its assembly
`telescope_chain_app_sorted_of_letin`, in the same file, therefore gives
`telescope_chain_app_sorted` on `wf Σ`, (O8) at two types compared at a
sort, (O3) at the checking layer, `no_sort_at_sProp`,
`relevance_exclusive` and `IrrelevantCaseTestConsistent`. Nothing on that
list is `gaps`, so it may be used to discharge an obligation that `gaps` is
itself waiting on, which is the whole point.

The reason it works is that `gaps` entered `step_prod` twice, and both times
to ask for a typing the ALGORITHMIC layer already carries.

The first was the right domain's typing at the sort the two domains are
compared at. The undecorated proof moves that comparison to the
specification with (O3) and then applies the boundary theorem to it. But the
comparison is AT A SORT, and a sort does not reduce, so `cc_red`'s own
witnesses are already at the sort the comparison names and no retyping
backwards along the type's reduction is needed. That is the new
`Conversion/PCUICConvCheckProps.conv_check_at_sort_typed`, which costs
nothing at all, not even (O2), unlike `conv_check_subject_typed` beside it.
The same lemma at the CODOMAIN comparison supplies the typing the
undecorated proof never had to ask for, the right codomain at the codomain
sort, and that is exactly the decoration of the step the proof builds.

The second was the typing of the whole right product, obtained from (O3) at
the whnf layer plus the boundary theorem. It is carried by the typed
reduction that produced that product: `red_typed_check` records a typing at
every intermediate term including the endpoint, so `red_typed_target` gives
it. Hence (O3) at the whnf layer is not needed on this route.

So the decoration of the OUTPUT paths is free, and the input chain need not
be decorated at all: `chain_tProd_inj_sorted_of` takes a bare chain between
two sorted products and returns decorated paths. That is why the doubt
recorded above, that injectivity would inherit the reduction-propagation
problem, did not materialise. It was a doubt about recovering a decoration
from a path after the fact, and nothing here does that.

Two smaller things came with it. The rigid-head fact is now taken in the
`wf_local` form `chain_rigid_not_tProd_wf`: its prover used `gaps` only to
type the chain's left end in order to know the context was well formed, and
every client of the decorated statements has the source's sorting in hand.
Neither `step_rigid` nor `chain_rigid_gen` ever used `gaps`, only their
`Proof using` lines said so. And a proof that goes through `depind` has to
`clear` the section's assumptions first, since `depind` reverts the whole
local context and would otherwise make the induction hypothesis take them as
arguments.

### The branch spine now runs on the sorted statement, 2026-09-22

`branch_spine_subst_of` and the twelve theorems that thread the hypothesis to
it take `telescope_chain_app_sorted Σ` instead of `telescope_chain_app Σ`.
The leaf that actually applies it is
`PCUICConstructSpine.construct_app_arity_spine`, whose decorated form
`construct_app_arity_spine_sorted` walks a constructor application on the
sorted statement: the path is decorated by `construct_app_type`'s own
premises, `cat_cumul` carrying the typing of the new type at the step's sort,
and the first endpoint, the constructor's declared type, is sorted by
`PCUICValidityCtor.validity_Construct`.

That induction is why `telescope_chain_app_sorted` now also RETURNS the
result's sorting. It feeds its own previous endpoint back as the next
telescope, so without that the next source sorting would have to be recovered
from the path, and recovering anything about a path's source is what endpoint
typing is for. In the assumption branch the result's sorting is the
product's codomain sorting with the argument substituted into it, which the
branch already had in hand.

So the telescope is no longer where `branch_spine_subst_of` depends on
conversion boundary. It still depends on it elsewhere, and this is what is left.

### Two of the four sites are closed, 2026-09-22

The telescope's inductive analogue and the conversion spine no longer reach
`gaps`.

`ind_telescope_chain_ind_wf_of` is the `wf_local` form of
`ind_telescope_chain_ind_of`, exactly as `chain_rigid_not_tProd_wf_of` is of
the rigid fact: the bare statement's prover types the chain's left end for no
other purpose than knowing the context is well formed, and
`construct_ind_spine_conv`, the only caller on this path, has that as a
premise. The bare statement keeps its prover here, which pays the boundary
theorem for the non-empty case and reads the empty one off no-confusion.
`step_ind` and `chain_ind_gen` never used `gaps`; only their `Proof using`
lines said so.

`conv_spine_conv_subslet_gen` now takes a spine whose entries carry their two
typings, `conv_typed2` rather than a bare conversion, and needs nothing else:
those two typings were the whole of its `gaps` use. `step_ind_spine` produces
them, because the spine it starts from is ALGORITHMIC, and an algorithmic
comparison's subjects are typed by `conv_check_subject_typed` on the left and
by the new `conv_check_subject_typed_right` on the right. Both cost (O2),
which this layer already assumes; these entries are compared at the declared
telescope's types rather than at sorts, so `conv_check_at_sort_typed` does not
apply. (O2) is now threaded through the twelve theorems between there and
`branch_spine_subst_of`. `conv_spine_conv_subslet` is kept, unchanged, for
PCUICTypeJoin.v, whose parameter spine is a specification spine and has to be
decorated by the boundary theorem first.

### The telescope at two instances, 2026-09-22

`conv_ctx_rel_subst_instance` takes no `gaps` any more, and the suspicion that
it was circular was wrong. The right instance's typing needs the context
conversion between `Ξ0@[u0]` and `Ξ0@[u1]`, which is this very theorem, but
only at a PREFIX of the telescope, and that is the induction hypothesis.
`conv_typed2_ui_rel` takes it as a premise, so nothing is circular:

- the conversion is the instance congruence weakened by the ambient context,
  and that weakening asks only for CLOSEDNESS of the two subjects and of the
  type, which the typing the congruence is applied to supplies. This is all
  `cumulSpec0_weaken_ctx_gaps` ever wanted the boundary theorem for.
- the left typing is that typing instantiated at `u0`.
- the right typing is `typing_right_instance`: instance substitution at `u1`,
  moved into the `u0` context along the prefix's relation, and then to the
  `u0` type. At an assumption the type is a SORT, so the last move is a
  comparison of the two instances of that sort; at a definition it is the
  declaration type's own congruence read backwards.

The sort comparison is `compare_sort_instances_agree`, which with
`val_instances_agree` and `eq_universe_instances_agree` moved from
Conversion/PCUICNormalUnivDet.v down to PCUICUnivSubstitutionConv.v. They are
facts about valuations with no normalization content, and the second client is
far below the first.

### Relevant iota: local sorting gaps closed, 2026-09-22

The two remaining direct uses of `gaps` on the `branch_spine_subst_of` path
have been removed in `PCUICChainProdInj.v`:

- `decl_term_conv_subst` now uses `validity_sort_full` in
  `(Σ.1, ind_universes mdecl)` to sort the declaration term's type. No new
  environment lemma is needed: `wf` concerns the underlying global
  environment, so the existing `wfΣ` applies. Instantiation and weakening
  supply the left sorting, and universe-instance congruence supplies the
  type conversion required by `conv_typed2_ui_rel`. The already available
  context relation supplies its context transport premise.
- `construct_app_conv_ambient` reconstructs the target family's sorting.
  `conv_ctx_rel_subst_instance` and `conv_subslet2_of_conv_subslet` turn the
  argument comparison at `@[u]` into a typed right substitution at `@[u']`.
  `ind_telescope_spine_subst` and `ind_app_sorted` then sort the application
  at `(ind_sort idecl)@[u']`; `compare_sort_instances_agree` moves that
  sorting to `(ind_sort idecl)@[u]`. In the reflexive chain branch, the
  existing `hSR` transports the source sorting along its reduction.

`context_conversion_cumulSpec0` provides context transport with only `wfΣ`:
it moves `Γ ⊢ t ≡ u : A` to `Γ' ⊢ t ≡ u : A`. It preserves the subjects
and the type index. Changing that index from `A` to `B` still requires
sorting of `B` for `cumul_Cumul` (or `type_Cumul` for a typing judgment).
Those sortings, rather than a missing context conversion theorem, were the
two local gaps above.

The `Proof using` annotations along this path have also been narrowed.
Several `Proof using All` annotations still exported unused `gaps` and
`hO3D` parameters after their proof dependencies had disappeared. Signature
checks now confirm that `decl_term_conv_subst` needs only `wfΣ`, and that
`branch_spine_subst_of` has neither of those parameters. The regression
`relevant_iota_from_conversion_facts_interface` in
`Conversion/PCUICAlgoConvSpineTests.v` composes the sorted telescope theorem,
`branch_spine_subst_of`, and `iota_rhs_typing` without conversion boundary.

### What still prevents closing `IotaRhsStatement`

Removing the direct conversion-boundary parameter does **not** make this an
independent proof of relevant iota. The checked signature still requires:

- `SpecImpliesAlgoTypeStatement Σ` and `AlgoImpliesSpecCheckStatement Σ`:
  completeness and soundness of the **legacy** conversion judgment;
- `Whred1CumulSpecAtStatement Σ` and subject reduction for
  `PCUICWeakHead.whred1`;
- `no_sort_at_sProp`, legacy `relevance_exclusive`, and
  `IrrelevantCaseTestConsistent`, besides `wfΣ` and the existing let-free
  inductive-telescope restriction.

The sorted telescope premise is derivable from a subset of these premises
by `telescope_chain_app_sorted_of_letin`; it is not an additional obstacle.
However, substituting a completeness or subject-reduction theorem that
itself uses `cumul_typing` would be circular. The newer deep normalization
and conversion judgments are also distinct from these legacy judgments;
their theorems cannot simply fill the legacy premises.

The next substantive step is independent typed inversion of a constructor
application at an assigned inductive type. It must recover the constructor
argument substitution, agreement of universe instances and parameters, and
conversion between its declared indices and the case's indices. In the
current proof, `construct_ind_spine_conv` obtains these through
`chain_ind_subslet` and the legacy algorithmic premises. The required route
is to base injectivity on the unchanged `TypeCtorInjStatement` alone:
neither normalization nor algorithmic conversion may be assumptions of
the injectivity properties. The current conditional iota interface
regression does not establish that dependency requirement.

The direct `inj_tProd`, `inj_tSort`, `inj_tInd`, and no-confusion lemmas in
`PCUICInjectivity.v` now accept `TypeCtorInjStatement` itself. They do not
require `wfΣ`, normalization, algorithmic conversion, or conversion boundary.
The deep-to-legacy adapter remains available to callers as a separate
lemma. Interface tests check direct product and sort injectivity and
product/inductive no-confusion, including the two one-edge component
chains obtained from a single product conversion. This does not yet
replace inversion along a heterogeneous `Chain`.

There are two typing issues to resolve when replacing the algorithmic
argument by Property 1:

1. `Chain` contains conversions at varying sorts, without typings of its
   intermediate endpoints. Applying Property 1 requires typed weak-head
   normal endpoints. Normalizing every intermediate endpoint, as the
   existing chain proofs do, does not meet the required dependency
   restriction. A typing-derived path should retain its available sorting
   witnesses instead of discarding them into a bare `Chain`; the remaining
   chain reasoning must be justified separately from direct injectivity.
2. Property 1's product case returns `A ≡ A' : Sort sA` and a codomain
   conversion, but no component typings. `conv_ctx` is decorated: moving
   between the binder contexts requires `A' : Sort sA`. Product typing
   inversion supplies sorting at some sort, which is not automatically
   `sA`. Likewise, the output `typed_cumul_path` needs each target at its
   comparison's exact sort. `context_conversion_cumulSpec0` consumes this
   decorated context relation; it does not construct the missing decoration.

The existing `PCUICInjectivity.chain_tProd_inj_of_inj` illustrates the
intended shape argument, but `prod_chain_agree` currently obtains those
component typings from `gaps`. It cannot yet replace the decorated proof
used for conversion boundary. Resolve these sorting obligations independently
(or within a justified simultaneous induction), without strengthening
Property 1, reintroducing `CumulTypingStatement`, or substituting a
normalization or algorithmic-conversion assumption for injectivity.
The inductive case has the analogous
problem of typing the argument comparisons returned in its spine.

At that stage, `PCUICCumulTyping.v` still took `CaseRightStatement`,
`IotaRhsStatement`, `CoFixCaseRhsStatement`, and `ProjRhsStatement`. The
change closed the two local relevant-iota sorting gaps. The cofix-case and
relevant-iota obligations have since been discharged as described below; the
other two remain open.

### Relevant iota inside conversion boundary

`cumul_typing` no longer takes `IotaRhsStatement`. Its recursion is now on
`PCUICCumulSize.cumul_size` rather than on the derivation: `cumul_typing_step`
proves `GapsBelow` at a bound from `GapsBelow` at every smaller one, and
`cumul_typing` is that step under strong induction. Only the
`cumul_iota_rel` case uses the bound. The rule carries the scrutinee's typing
as a premise, whose `typing_size'` is under the node's `cumul_size`, so
`PCUICBoundedIota.iota_rhs_typing_below` types the reduct there.

The chain behind that lemma runs through
[PCUICBoundedIota.v](pcuic/theories/PCUICBoundedIota.v): the constructor
application is inverted at its assigned type inside conversion boundary
(`construct_at_ind_below`), which yields the parameter and index relations at
the two universe instances (`construct_params_conv_subslet2_below`,
`construct_indices_conv_subslet2_below` and
`branch_indices_conv_subslet2_below`), their composition
(`pred_ctx_index_conv_below`), the scrutinee's reindexing at the ambient type
(`construct_app_conv_ambient_below`), and finally `branch_spine_subst_stmt`
(`branch_spine_subst_below`). What it costs is sorted Property 1, unary
normalization (which is where the sort coherence it is read with comes from)
and the two let-freeness restrictions; (O2), subject reduction and the sorted
telescope chain, which `PCUICChainProdInj.branch_spine_subst_of` takes, are
not used.

`branch_spine_subst_of_endpoint` states the same result unconditionally from
`CumulTypingStatement`, and
[PCUICAlgoConvSpineTests.v](pcuic/theories/Conversion/PCUICAlgoConvSpineTests.v)
records the two routes to `IotaRhsStatement` side by side.

### The case congruence inside conversion boundary

`CaseRightStatement` does not yield to the same treatment as relevant iota,
and the reason is not the size bound. Every piece of it, in the decomposition
of [PCUICCongrRight.v](pcuic/theories/PCUICCongrRight.v) as much as in the
statement itself, needs the rule's parameter and index comparisons AT THE
INDUCTIVE'S DECLARED TELESCOPE: the scrutinee's retyping is a congruence
along the arity, the primed side conditions and predicate context need the
two predicate contexts related, and the result-type conversion needs the two
spines related over the predicate context.

`cumul_Case` used to give instead an `All3 (cumul Γ) (pparams ++ pindices)
(pparams' ++ pindices') pty` at a list of types `pty` the rule left
unconstrained, while the two `case_side_conditions` typed the same two
argument lists along the telescope through `ctx_inst`. Each argument then had
two types, and moving the comparison from one to the other is type agreement,
`Conversion/PCUICNormalComplete.DeepTypeAgree`, which is itself proved from
conversion boundary (`PCUICTypeJoin.type_agreement_of_sort_coherence` takes
`boundary`, and `Conversion/PCUICDeepTypeJoin` threads `CumulTypingStatement`
through the whole type-join layer). Using it in a case of `cumul_typing`
would have closed the loop the bounded machinery exists to avoid.

The rule now pins the comparison to the declaration instead: `cumul_Case`
walks `pparams ++ pindices` against `pparams' ++ pindices'` down
`List.rev ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)])` with
`cumul_ctx_inst`, which is the telescope the side conditions' `ctx_inst`
walks and what an algorithmic comparison produces anyway. The obligation
mirrors the rule, so there is no agreement step left and no bounded type
agreement to prove, and the obligation is discharged.

`cumul_typing` no longer takes `CaseRightStatement`. Its `cumul_Case` case
applies `PCUICCaseRight.case_right_of_endpoints`, which takes two judgements
about the rule's own premises rather than the obligation: the scrutinee
premise's two ends, and the right return type's sorting at the LEFT sort,
which is the right end of the predicate's return-type comparison. Both
premises' sizes are under the node's `PCUICCumulSize.cumul_size`, so the size
induction hands the case both.

The chain behind that theorem is:

1. the two readings of the walk, in
   [PCUICCaseWalk.v](pcuic/theories/PCUICCaseWalk.v): as a
   `conv_arity_spine`, which is the walk seen as a spine and is what the
   congruence `ind_app_conv_of_walk` between the two scrutinee types
   consumes, and as a `conv_subslet2` over the declared context at the two
   instances, which additionally consumes the two `ctx_inst`s, since
   `conv_subslet2` carries a typing on each side and the walk carries none.
   Both are unconditional inductions on the telescope;
2. the two predicate contexts, related without conversion boundary:
   `wf_ind_predicate_context_gen` is
   `PCUICProjTypeValid.wf_projection_context_gen` with the indices kept, and
   `pred_ctx_rel_halves` and `pred_ctx_rel_gen2` mirror
   `ind_telescope_rel_halves` and `ind_indices_rel_gen2` with the predicate
   context in place of the indices. At the declaration's own instances the
   parameters are still variables, so the "as" binder's two types differ only
   through the instance and no parameter comparison enters; the parameters
   move afterwards by the walk's own relation;
3. the assembly in [PCUICCaseRight.v](pcuic/theories/PCUICCaseRight.v): the
   right scrutinee is retyped at the right spine, the left case type is
   sorted by `PCUICChainProdInj.pred_spine_typed`, and the two case types are
   related by reducing each to its own substituted return type
   (`PCUICCaseDiscriminator.beta_telescope`) and composing the return types'
   own comparison substituted with the move of the substitution.

What this costs is `wfΣ` and `ind_telescope_let_free` and nothing else; in
particular no type agreement, no Property 1 and no normalization.
`case_right_of_endpoint_typing` states `CaseRightStatement` itself from
unbounded conversion boundary, so the two routes stand side by side as they do
for relevant iota.

### The projection inside conversion boundary

`cumul_typing` no longer takes `ProjRhsStatement`, and it now takes no
reduction obligation at all. Its `cumul_proj` case applies
`PCUICBoundedProj.proj_rhs_typing_below`, whose bound is the rule's own
typing premise, under the node's `PCUICCumulSize.cumul_size` by computation.

The route through [PCUICBoundedProj.v](pcuic/theories/PCUICBoundedProj.v) is
the one section 3b describes, with the two obstacles it recorded removed:

1. the projection's typing is inverted at a bound
   (`inversion_Proj_bounded`), which gives the scrutinee typed at an applied
   inductive strictly below it, and the constructor application is inverted
   there by `PCUICBoundedConstructSpine.construct_spine_of_typing`, as for
   relevant iota. `construct_args_length_below` supplies the length premise
   the iota rule carries as its own and `cumul_proj` does not;
2. `proj_field_typing_below` types the projected argument at the entry of
   `cstr_args` that `on_projection` stores the projection's type from. Under
   the two let-freeness restrictions that invariant's smashing is the
   identity, so the two lookups agree and only the SUBSTITUTIONS differ;
3. `proj_args_conv_subslet2_below` relates those two substitutions, by
   induction on the projection index. It is a `conv_subslet2` over the
   declared context `arities ,,, ind_params ,,, skipn _ cstr_args` at the
   constructor's instance on the left and the assigned type's on the right.
   The base case is the parameter relation
   `PCUICBoundedIota.construct_params_conv_subslet2_below` composed with
   `PCUICChainProdInj.conv_subslet2_inds`; the step adds one field on the
   left and one projection on the right, and its conversion is rule
   `cumul_proj` itself at the smaller index, whose right endpoint is typed by
   the induction hypothesis rather than by conversion boundary. That is why the
   circularity section 3b recorded is not one;
4. `proj_arg_typing_below` reads the result off the walk. The two sides are
   sorted at the two INSTANCES of one declared sort, which
   `compare_sort_instances_agree` reconciles, and
   `Conversion/PCUICNormalRecord.declared_projection_domain` identifies the
   stored `proj_type`, instantiated by the scrutinee and the parameters, with
   the field type under the projections. That last identity is the de Bruijn
   rearrangement upstream's `PCUICSR.v` performs inline; it was already in
   the tree, written for record eta, and nothing new was needed for it.

What this costs is `wfΣ`, sorted Property 1, unary normalization (which is
where the sort coherence it is read with comes from), the two let-freeness
restrictions and `IndParamsStatement`. The last is the parameter
substitution of PCUICValidityProj.v, which `cumul_typing` already applies as
`deep_ind_params_subslet`; it is taken as a hypothesis in PCUICBoundedProj.v
for the same reason PCUICValidityProj.v takes it. `proj_rhs_of_endpoint`
states `ProjRhsStatement` itself from unbounded conversion boundary, so the two
routes stand side by side as they do for the other two.

### Independent cofix-case conversion boundary

`PCUICCoFixCaseTyping.cofix_case_rhs_typing` now proves
`CoFixCaseRhsStatement` from exactly `wfΣ`, `DeepNormalizationIn Σ`, and
`ind_telescope_let_free Σ`. It does not use `CumulTypingStatement`, any of
its three remaining obligations, Property 1, or algorithmic conversion.
The previous `deep_cofix_case_rhs` merely applied conversion boundary to
`cumul_cofix_case` and could not discharge this obligation. It now wraps
this independent proof, and `cumul_typing` and the public soundness and
coincidence wrappers no longer ask for `hCoFixCase`.

The proof uses the existing `not_cofinite` and `no_projs` case side
conditions. An explicit cofix telescope retains its final mutual block
through substitution, let reduction, and spine normalization. For a
relevant cofix scrutinee, a supplied normal derivation identifies that block
with the scrutinee's declared family. `wf_cofixpoint` says the block is
coinductive, contradicting `not_cofinite`. For an irrelevant scrutinee,
`unfold_cofix_apps_typing` types the unfolding independently and proof
irrelevance compares the two scrutinees. The new
`case_result_scrutinee_conv` transports that comparison through the fixed
predicate, including its index spine; it itself needs no normalization.

The signature regression `cofix_case_rhs_without_endpoint_typing` checks
that this closure does not silently recover the removed obligation through
a Section parameter. This uses the unary normalization assumption already
present in conversion boundary; it does not finish normalization-free soundness.

That was written when three obligations were still open. Two of them have
since been discharged, by the two routes described above: relevant iota
through the constructor spine typed at a bound, and the match congruence
through the walk down the declared telescope, which the rule now pins its
predicate's comparisons to. Only `ProjRhsStatement` is left, and it needs
what relevant iota needed, an independently typed constructor spine at an
assigned inductive type followed by the transport from its declared
parameters and indices to the assigned ones; the bounded construct spine of
[PCUICBoundedConstructSpine.v](pcuic/theories/PCUICBoundedConstructSpine.v)
is where that starts. No new obligation replaced the two that were closed.

[PCUICBoundedProj.v](pcuic/theories/PCUICBoundedProj.v) carries that out,
and `ProjRhsStatement` is discharged. See "The projection inside endpoint
typing" below; section 3b records how the two obstacles it was said to be
blocked on were removed.

### The assumed-but-proved audit, 2026-09-23 and 2026-09-24

`checkclosure.py` reports every pair (statement, file) where the tree proves a
named statement and some file still takes it as a hypothesis. Its ACTIONABLE
list had 27 entries. Sixteen were removed, and the eleven that remain are
explained here so the list is not read again from scratch.

The first removal was `SortCoherence` in
[PCUICCumulTyping.v](pcuic/theories/Conversion/PCUICCumulTyping.v).
`Conversion/PCUICDeepTypeJoin.sort_coherence_deep` proves it from `wf` and
unary normalization, and that section already has both, so parameterising over
it bought a caller nothing: no caller can use `cumul_typing` without `norm`
anyway. It is now a `Let` bound to that theorem, and `cumul_typing`'s type is
down to `wf`, `DeepNormalizationIn`, the two telescope restrictions and sorted
Property 1. The two call sites that passed the proof no longer do.

The other entries fall into four kinds, none of them a defect.

- The reported prover is not a proof. `Whred1CumulSpecStatement` of
  Conversion/PCUICConvCheck.v is the environment-quantified LIFT of
  `Whred1CumulSpecAtStatement`, so the three pairs at that name compare a
  statement with a statement. `rename_case_data` and `rename_case_data_nren`
  of Conversion/PCUICNormalRename.v take an `irrelevant_case_data` and rename
  it, so the four pairs at `irrelevant_case_data` and `nren` compare a
  construction with its own input.
- The reported prover is conditional in a way the script cannot see, because
  it reads only a `Proof using` list and not the section context in force.
  `chain_tProd_inj_of` is `Proof using All` inside a section that takes
  `gaps : CumulTypingStatement Σ`, so wiring it into PCUICTypeJoin.v would
  close exactly the loop the bounded machinery exists to avoid, and
  `deep_no_sort_at_sProp` takes Property 1.
- Wiring the proof in trades a hypothesis for a NORMALIZATION dependency in a
  file that has none. `SortCoherence` was in this class and has since been
  wired in anyway, at the owner's instruction: PCUICBoundedEndpoint.v,
  PCUICSortedTelescope.v, PCUICBoundedConstructSpine.v, PCUICBoundedIota.v and
  PCUICBoundedProj.v now take `DeepNormalizationIn` and apply
  `sort_coherence_deep` to it, so the five entries are gone and the premise is
  no longer threaded through them. What is left in this class is the
  `IndParamsStatement` entry in PCUICBoundedProj.v and the `ReductionSound`
  entry in Conversion/PCUICAlgoConvTrans.v, whose provers
  `deep_ind_params_subslet` and `reduction_sound_from_normalization` need the
  same thing.
- `IrrelevantCaseTestConsistent` is proved on `wf` alone by
  Conversion/PCUICNormalDet.irrelevant_case_test_consistent. The ten entries
  at that name are gone: every one of those files now applies the theorem, and
  the ones that never imported PCUICNormalDet.v now do. Only three files still
  take it as a premise, Conversion/PCUICWeakHead.v,
  Conversion/PCUICConvCheckProps.v and Conversion/PCUICNormalReduction.v, and
  those are what the proof itself is built on: requiring the file that proves
  it would be a cycle. The comment at the statement in
  Conversion/PCUICNormal.v said general consistency remained to be proved,
  which had not been true for a while; it now says what the theorem is and
  which three files cannot use it.

  Two further statements went the same way while that was being done.
  `TypeWhnfCertificateUnique` of Conversion/PCUICAlgoConvInjectivity.v used to
  be derived from the irrelevant-match test, so it became unconditional with
  it: `type_whnf_certificate_unique_closed` proves it on `wf` alone, and the
  section below it and `sound_from_deep_injectivity` now apply it instead of
  taking it. And `deep_whred_typed_sound` of
  Conversion/PCUICNormalReductionSound.v no longer advertises the test in its
  type.

`Check` on `sound_closed` and `complete_closed` shows neither an
conversion-boundary obligation, nor sort coherence, nor the irrelevant-match test:
what is left in their types is `wf`, `DeepNormalizationIn`, the two telescope
restrictions, Property 1, and for completeness the type-comparison obligation.

### Algorithmic soundness without normalization

The target is a soundness proof with no `DeepNormalizationIn` premise,
including indirect uses through conversion boundary or type agreement. The
existing `impl_spec_all_of_red_sound` mutual induction already avoids that
premise, but its inputs must also be discharged independently. Merely
exporting `sound_from_residues` does not finish this task.

One unnecessary use has been removed: `deep_record_proj_telescope` now
requires only `wfΣ` and the two existing declaration restrictions. Its
parameter telescope is an input, so identifying its residual type needs
only a syntactic telescope built from the same argument list. The new
`assumption_context_prod_telescope` constructs that telescope by induction
on the context. Instance consistency follows from the typing boundary and
`ind_spine_inversion`. There is no need to normalize the record type or
recover a typed parameter substitution here. The interface regression
`record_projection_telescope_without_normalization` checks this signature.

The record parameter obligation now also has a normalization-free proof.
`ind_params_subslet_of_property_one` applies the unchanged
`TypeCtorInjStatement` to a reflexive comparison of the sorted applied
inductive. Its conclusion supplies a specification spine against the
actual declared arity. `spec_spine_subslet` reads its left endpoints, using
only the existing `CumulTypingStatement` to obtain their typings.
`ctor_param_telescope_of_property_one` then builds the constructor parameter
telescope. `sound_closed` uses this route. The older
`deep_ctor_param_telescope` remains available for consumers without
Property 1. This removes normalization from the parameter lemma, not from
the current producer of its conversion-boundary premise.

Zeta conversion at an arbitrary assigned type now follows the typing
derivation (`cumulSpec_zeta_at_type`), carrying its `type_Cumul` steps into
`cumul_Cumul`. Consequently `zeta_type_conv` needs only `wfΣ`, and
`spine_rel_mkApps` and `spine_rel_decl_ne` need `wfΣ` and conversion boundary,
without normalization. Both literal-sort cases in
`normal_derivation_to_conv` also use direct conversion at the assigned type
instead of global sort uniqueness. Finally, `deep_normal_sort_type` now
uses structural inversion of the supplied sort derivation; it no longer
calls `sorts_agree` or requires normalization existence.

Product chains and type agreement now have direct proofs in
`PCUICTypeJoin.v`, conditional on the explicit `SortCoherence` statement:

```coq
forall Γ A s s',
  typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') ->
  compare_sort Σ Conv s s'.
```

`chain_collapse_at_sort` reindexes each specification edge and composes the
whole chain at the supplied source sort. Intermediate nodes are arbitrary;
none is normalized. `chain_tProd_inj_of_sort_coherence` then applies the
unchanged Property 1 once to the product endpoints, returning one-edge
domain and codomain chains. `typed_product_paths_of_sort_coherence` preserves
the target typings required by beta. `type_agreement_of_sort_coherence`
instantiates the existing structural `typing_join` proof using direct
product/sort injectivity and this general chain collapse.

The existing `chain_tProd_inj_deep` and `deep_type_agree` now use these proofs
and no longer require irrelevant-test consistency. Their compatibility
producer `sort_coherence_deep` still obtains coherence from normalization.
This is a reduction of the proof dependency, not a completed removal:
`sort_coherence_of_type_agreement` proves the reverse implication using
Property 1. Thus the newly exposed coherence obligation is equivalent to
type agreement under the existing endpoint and declaration hypotheses.
Do not count it as an independently established or weaker assumption.

The outstanding target is to derive this coherence without normalization,
algorithmic conversion, or type agreement itself. Using the existing
`sorts_of_type_step` here is circular: it invokes `typing_join` with the
product-chain hypothesis that coherence is intended to discharge.

Before pursuing global coherence, use the comparisons already present at
each soundness client. `normal_derivation_to_conv` now uses the explicit
sort equalities in its inductive and neutral type cases. Its constructor,
cofixpoint, and neutral term cases transport term conversion through each
supplied type conversion at that conversion's original sort. The spine
step keeps its native sorting witness. Proof/nonproof mismatches follow
from the supplied derivations' normal-form shapes. None of these cases
needs a fresh normalization or global sort agreement.

`conversion_retype_of_join` likewise transports a term comparison along the
path supplied by `typing_join`, without collapsing that path. `sound_closed`
now uses this lemma for match scrutinee retyping instead of
`spec_retype_of_agree`. Its current path producer `typing_join_deep` still
depends on normalization; this change removes the unnecessary demand for
a single comparison between the assigned types, not that remaining premise.

At the raw beta caller, `typing_lambda_cumul_path` preserves arbitrary
`type_Cumul` steps between the native and assigned products. No algorithmic
type-comparison induction hypothesis is available there. Direct product
injectivity from Property 1 is already proved, but it takes one conversion;
the caller provides a heterogeneous path. This is the precise remaining
product-chain obligation, rather than a missing call to sort injectivity
on an already available comparison of sorts.

The public `sound_closed` theorem is still normalization-dependent. The
remaining uses in its current proof are:

- Beta: `head_sound_closed` invokes `chain_tProd_inj_deep` and the endpoint
  typing assembly. Chain inversion itself is now direct, but its coherence
  producer still requires normalization.
- Type alignment: match scrutinee retyping uses `typing_join_deep`, whose
  coherence producer still requires normalization. Irrelevant-iota index
  transport also retains the older normalized-chain helpers.
- The irrelevant-iota deep test: `deep_type_comparison_sound` uses
  `normal_derivation_to_conv`; its helper `sorts_agree` normalizes two
  sortings of the same type. Soundness of the supplied finite derivations
  must be established without invoking existence of new normalizations.
- Conversion boundary: the current `gaps` assembly itself still uses unary
  normalization. Omitting the explicit normalization argument from the
  outer soundness proof would therefore not be a sufficient audit.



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
- [ ] Documentation states that conversion boundary is still assumed.

## 6. First implementation session

Start with milestone A and the function fragment of milestone B: the
relation, the motive of (K), instantiation of the machine for beta and zeta,
and step 4 with its lexicographic measure. Then test the design against
milestone C's irrelevant guard before expanding to inductives and recursive
definitions. Public wrappers wait until both checkpoints have passed.
