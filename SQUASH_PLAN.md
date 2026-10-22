# Squashing the checker's certificates

## Why

Extracting `check_template_environment` to Haskell shows that the extracted
program still applies `Property1` (constructor injectivity and no-confusion)
54 times. The reason is structural: the checker returns typing and conversion
DERIVATIONS as data, and building them uses injectivity. So the extracted
program cannot run, however the normalizer is organised.

The remedy is to make every certificate propositional, with `∥ _ ∥` of
`MRSquash`. A proof of a proposition is erased by extraction whatever it was
obtained from, so the comparison soundness machinery, the metatheory it calls,
and the three open assumptions all leave the extracted program, which becomes a
decision procedure. Soundness is then a separate theorem, exactly as in
MetaCoq's safechecker.

## What is data and what is a proposition

Data, which the checker must still compute: terms, types, sorts, contexts,
universe instances, normal forms, booleans, the `All`/`All2` list skeletons,
and the guard decision procedure.

Propositions, to be squashed: `typing`, `cumulSpec0`, `wf`, `wf_local`,
`ctx_inst`, `on_def_type`/`on_def_body`, `on_global_decl`, the branch and case
side conditions, `template_adaptation`, `is_irrelevant`, and the three
assumptions `Property1`, `DeepNormalizationIn`, `CertifiedNeutralAppComparison`.

The normalizer's own output stays computational: `normal_form` is compared by
`normal_form_eqb`, and the evaluator's recursion inspects its own
`deep_normal` certificates. Those certificates are built from syntax and cost
no assumption, so they may stay.

## Done

- `safechecker/theories/PCUICNormalization.v`: the evaluator takes
  `∥ wf Σ ∥`. It uses the certificate twice, both times to derive an equality
  of declarations from the uniqueness of names, which is a proposition. Every
  other file keeps a real certificate and squashes it on the way in. Committed,
  and the whole safechecker builds.

  This step is forced: the walk's own `wf` certificate can only be squashed if
  the evaluator accepts a squashed one, and the walk feeds it to the evaluator.

## The three places where data came out of a proof

These were the only real obstacles, and each has a fix that does not weaken
anything.

1. `annotated_typing_boundary` turns a typing derivation into the SORT of the
   type. The sort is data, so it cannot come from a squashed derivation.
   Fix: read the sort from syntax. `principal_type Σ Γ A` gives A's type and
   `reduce_head` exposes its sort; the derivation only justifies the reading,
   which is a proposition. This is what `certified_reader_sort` does, and
   `computed_sort` and `computed_assigned_sort` are its two instances.

2. `certified_type_head` falls back to the normalizer, which must be called at
   a sort. Fix: the sort and its squashed certificate are arguments, supplied
   by the caller through the readers of (1).

3. `argument_certificates` turns a `ctx_inst` derivation into each argument's
   type. Fix: read each type with `principal_type` and prove the reading
   correct under the squash. The `All` over the arguments is data, so the
   squash distributes over it (`distribute_squash`).

## Two patterns that make the rest mechanical

- Keep every certified lemma, and add a `_sq` wrapper whose proof is `sq.`
  followed by the certified lemma. `telescope_head_sq`,
  `telescope_argument_context_sq`, `cons_abs_sq` and
  `principal_type_typing_sq` are examples. The elaborator uses only the
  wrappers; the theory keeps the certified forms.
- In a proof, destruct every squashed hypothesis while the goal is still
  squashed, and only then build the result. The `sq` tactic of `MRSquash` does
  exactly this: it destructs the squashes in the context and then applies the
  constructor. A squash obtained AFTER that cannot be destructed, because the
  goal is no longer a proposition.

## What the sweep did to the completeness theory, and the choice it forces

Converting the computational path revealed something the first pass did not
anticipate. Two of the three obstacles above are solved by reading data from
syntax, and that changes the ALGORITHM, not just the plumbing:

- The sort readers no longer fall back to the normalizer, because normalizing a
  type needs that type's own sort, and a sort cannot be read off a squashed
  derivation. So `certified_reader_sort` only head-reduces the reading, and
  its completeness becomes conditional on that reduction reaching a weak-head
  normal form. That holds whenever the reading is already a sort, which is the
  case the annotated syntax produces, but it is a weaker theorem.
- Every completeness statement that destructures an elaborator result has to be
  restated: the result's certificates are propositions now, and a proof of a
  Type-valued goal cannot destructure them. The statements must take the term,
  its type and the certified derivations as separate arguments instead of
  taking the record apart.

So the ~6200 lines of completeness proofs are not a mechanical `sq` repair.
There are three ways on:

1. Accept conditional completeness and restate the eight completeness files.
   About forty theorems, each a small design decision about which hypothesis
   replaces the record it used to destructure.
2. Keep two elaborators, the certified one for the theory and the squashed one
   for the executable. The completeness files stay untouched, at the cost of
   maintaining two copies of 1900 lines.
3. Restore the normalizer fallback by making the sort reader recursive on fuel:
   read the reading's own sort first, then normalize at it. That recovers
   unconditional completeness and keeps ONE elaborator, so the completeness
   files need only the restatement of (1) and not its weakening.

Recommended: (3) then (1). The recursive reader is about sixty lines and it is
the only one of the three that neither weakens a theorem nor duplicates the
elaborator.

### (3) is done

`read_type_sort` and `expose_type_head` in `TemplateAnnotationSearch.v` are the
recursive pair. `read_type_sort` reads a type's sort: `principal_type` gives the
type's own type, `reduce_head` exposes its head, and when shallow reduction is
not enough the normalizer is called at the sort the reader finds ONE LEVEL UP,
recurring on the fuel. `expose_type_head` exposes a type's head the same way and
returns the weak-head form together with `∥ whred * whnf ∥`, so callers no
longer need a separate whnf lemma. `is_type Γ A := ∥ ∑ s, typing Σ Γ A (tSort s) ∥`
is the hypothesis both run on: the term inhabits SOME sort, never a given one.
`certified_type_head`, `normalize_assigned_head`, `certified_reader_sort` and
`computed_sort` are gone; `computed_assigned_sort` is now one line of the
reader. The whole computational path compiles.

Note for the next session: `is_type` must be declared `: Prop`, not `: Type`,
or destructing a squash inside it is refused as an incorrect elimination.

### Restating a completeness theorem: the recipe

The first attempt gave each theorem the elaborator's syntactic steps as
hypotheses and a CERTIFIED witness beside every squashed payload, since a
Type-valued conclusion cannot open a squash. That works for a theorem whose
caller already holds the derivations, and
`TemplateAnnotationCompleteness.v` was restated that way; it does NOT work
for the typing induction of `TemplateMetadataCompleteness.v`, which would
have to BUILD a real derivation for every answer the validator computes,
in parallel with the squashed one the validator returns. That is the
duplication the squash exists to remove.

So completeness is stated in a squash:

```coq
Lemma sort_metadata_at_complete {Γ t s} (hw : ∥ wf_local Σ Γ ∥)
    (assigned : typing Σ Γ t (tSort s)) (ev : validation_evidence Γ t hw) :
    ∥ {result & sort_metadata_at ... Γ hw t s = Some result} ∥.
```

Nothing is lost: completeness says a checker does not fail, which is a
proposition, and no construction reads a witness out of it. What is gained is
that the proof may open every squash it receives, so the real derivations the
argument needs come from the payloads instead of from extra hypotheses.

Each theorem then needs the same changes, and the first is where the thought
goes.

1. State the conclusion in a squash, `∥ {result & f ... = Some result} ∥`, and
   begin the proof by destructing the squashes received (the payloads, the
   exposures, the inductive hypotheses) BEFORE `apply sq`: the goal is a
   proposition only until then.
2. Replace a record argument by its parts, the squashed payload ABSTRACT, so
   it matches whatever the definition builds (`map_squash` is opaque and
   `sq (ht, readback)` is not convertible with it).
3. Add the elaborator's syntactic steps as hypotheses, since they can now fail
   for a well-typed input. They are collected once, in
   `validation_evidence`: the validator's answer, the head exposure of the
   answer's type, and the reading of that type's sort. A `validation_available`
   gives one for every context certificate.
4. Squash the assumptions at the call sites, `(sq wfΣ)` and so on, and keep the
   section's own assumptions certified, since the theory reasons with them.
5. Use `transport_reduced_type_cert` where a real derivation is needed, and
   `map_squash`/`sq2`-`sq4` where a squashed one must be combined without being
   cleared.

The helpers that thread an option through a proof (`from_some_success`,
`when_verified_complete`, `eventually_pair`, `eventually_all`) each need a
squashed twin, since their continuation now returns a proposition. The fuel
BOUND of `eventually` stays data: it is computed from fuel arithmetic, never
from a derivation.

One function had to change for this to be stateable. `check_inferred` used to
take the expected type's well-formed sort out of the expected typing, which
blocked every statement about it from computing once that typing was abstract;
it now DECIDES `wf_sort` on the syntax, like `sort_metadata_at` already did.

## Remaining work, in dependency order

| File | lines | state |
| --- | --- | --- |
| the conversion layer: `PCUICSafeConversion.v`, `PCUICSafeConversionView.v`, `PCUICNormalization.v` and the 15 fuel and properties files, `PCUICPartialNormalization.v`, `PCUICCertifiedNormalizationFuel.v`, `PCUICNormalizationTypedValidity.v` | ~9500 | converted, compile |
| `TemplateAnnotationSearch.v` | 2030 | converted, compiles: the recursive reader, `SortReaderComplete`, and the `answers`/`answered` bridges |
| `TemplateBidirectional.v` | 499 | converted, compiles |
| `TemplateAnnotationCompleteness.v` | 600 | restated propositionally, compiles |
| `TemplateMetadataCompleteness.v` | 560 | restated, compiles: the settings record carries the reader assumption |
| `TemplateElaborationCompleteness.v` | 1210 | restated, compiles |
| `TemplateGlobalHeadCompleteness.v` | 1030 | restated, compiles: both argument walks now run on squashed instances |
| `TemplateEnvWalk.v`, `TemplateEnvCheck.v`, `TemplateIndCheck.v` | 1400 | converted, compile |
| tests (`PCUICSafeConversion*Tests`, `TemplateBidirectionalTests`) | ~500 | converted, compile |
| `TemplateGlobalApplicationCompleteness.v` | 748 | restated, compiles |
| `TemplateCaseCompleteness.v`, `TemplateProjectionCompleteness.v` | 1700 | restated, compile |
| `TemplateCaseIntegration.v`, `TemplateFixpointCompleteness.v`, `TemplateRecursiveIntegration.v` | 1700 | restated, compile |
| `TemplateAnnotationRecovery.v` | 140 | restated (it only reassembles the above) |

Three spec questions the last files forced, decided here:

- the reference derivation's readout (`annotation_recovery`) was ALREADY
  propositional, by design: a derivation's conversion steps are the decision
  procedure's answers.  So every reference hypothesis of the uniform
  reconstruction theorems is squashed too: `parameters`, `hret`, `hc`, the
  case's `side` conditions and its `branches`.  What those theorems still
  need as data is the decidable part of the annotation, so
  `uniform_reconstruction_Case` takes the `case_annotation_constraints`
  record (the checker decides it with `check_case_shape`) as its own
  unsquashed hypothesis instead of reading it out of `side`;
- `recover_template_annotations` used to return the reference type's SORT as
  data, read from the reference derivation with `annotated_typing_boundary`.
  That sort can no longer be extracted, so the theorem now concludes
  `∥ ∑ s, ... ∥`: the search is what computes, the sufficient fuel is not;
- a decision whose negation must contradict a squashed fact is closed by
  `exfalso` FIRST and then opening the squash, since `False` is a
  proposition.  That is how `decide_reflected (wf_branchesP id brs)` is
  discharged from a squashed `wf_branches`.

### What the restatements in flight taught

Beyond the recipe, four things recur and are worth knowing before touching
the remaining files:

- a certificate is COPIED before it is opened, `pose proof (c := h);
  destruct c as [h0]`, whenever `h` occurs in the statement or in a local
  definition; casing it in place would change what is being proved, and
  `clear` fails on a section variable that a `Local Definition` mentions;
- everything squashed is opened BEFORE `apply sq`, never after: after it the
  goal is Type-valued again.  A Prop fact the data needs (a relevance
  equation, a length) is proved in an `assert` block of its own, where
  opening is allowed;
- a context conversion `conv_ctx` recovered from the checker's answers is
  itself squashed, so everything transported along it is too.  That is what
  forced both argument walks to run on a squashed `ctx_inst`: the shape of
  the argument list is read from the `All2` of readiness (data) or by
  destructing the list, and the absurd cases are closed by opening the
  instance in a `Prop` goal;
- a walk that recursed on the `ctx_inst` derivation recurses on the FUEL
  instead, since the derivation is no longer data.

## How to tell it worked, and what it says now

Extract `check_template_environment` to Haskell and look at the resources
record and at `Print Assumptions`. Both have been checked, with the
computational path converted:

- the extracted `Elaboration_resources` is
  `Build_elaboration_resources (Global_env_ext -> FixCoFix -> Context ->
  Mfixpoint Term -> Sumbool) Nat Nat Nat`: the guard decision and the three
  fuels, nothing else. `Property1`, `DeepNormalizationIn` and
  `CertifiedNeutralAppComparison` do not appear anywhere in the 1.5 MB of
  extracted code;
- the entry point is
  `check_template_environment :: Checker_flags -> Elaboration_resources ->
  Global_env0 -> Option (Checked_global_env ...)`, a decision procedure whose
  answer carries only the declarations it built;
- `Print Assumptions` reports the primitive axioms of Int63, floats and
  strings, `ProofIrrelevance.proof_irrelevance`, plus
  `PCUICCumulativitySpec.guard_checking` and
  `PCUICGuardSpecification.guard_checking_correct`. Nothing else: no
  `Property1`, no `DeepNormalizationIn`, no
  `CertifiedNeutralAppComparison`, and no `SortReaderComplete`.

Re-checked after the last file (`TemplateAnnotationRecovery.v`) was
restated, with the whole safechecker building.

There is now a second, sharper witness, in
`safechecker/theories/TemplateQuoteCheck.v`: the checker RUNS inside Rocq on
a quoted Rocq definition. `MetaRocq Quote Recursively Definition` gives the
`Ast.Env.global_env`, `check_template_environment` is applied to it, and
`vm_compute` answers `Some` for a polymorphic identity, for the inductive
`nat`, and for `two : nat := S (S O)`, in about a second each. The three
assumptions are supplied as `Axiom`s and never scrutinized, which is exactly
what the sweep was for: before it, a derivation-returning checker could not
reduce at all.

It also showed what the sweep does NOT fix. A decision the checker reduces
has to be TRANSPARENT: the four `For_all` decisions of
`TemplateEnvUniverses.v` were closed with `Qed`, and `vm_compute` ground on
for five minutes and four gigabytes around the stuck `match` before they were
made `Defined`. Opacity in the computational path is a separate failure mode
from a non-propositional certificate, and it is invisible to extraction,
which erases the proof either way.

The driver used is `extract_check.v`: import `TemplateIndCheck`, set the
extraction language to Haskell, `Print Assumptions
check_template_environment` and extract it. OCaml extraction of this tree
still fails on an informative inductive with a `Prop` instance, which is a
separate matter from the squash.

## What is still assumed

- the abstract guard, `guard_checking` with its correctness, which stands in
  for a recursion checker;
- `Property1`, `DeepNormalizationIn`, `CertifiedNeutralAppComparison`, now as
  propositions, used only to justify that the checker's answers are correct
  and that normalization is defined;
- `SortReaderComplete`: the sort reader answers at the fuel it was configured
  with. It is the only assumption the COMPLETENESS theory adds, and the
  checker never needs it. It would follow from a bound on the depth of the
  tower of types of types, which is open.
