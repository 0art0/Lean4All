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

- [ ] Prove (K) for sorts, products, abstractions at product types,
  variables, applications and the beta and zeta steps, including step 4
  above with its lexicographic measure.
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
