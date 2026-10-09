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

Each theorem about the elaborator needs the same four changes, and the second
is where the thought goes.

1. Replace a record argument by its parts: the squashed payload ABSTRACT (so
   it matches whatever the definition builds, since `map_squash` is opaque and
   `sq (ht, readback)` is not convertible with it) plus a certified witness for
   the reasoning. `check_inferred_complete` and `expose_sort_complete` in
   `TemplateAnnotationCompleteness.v` are the worked examples.
2. Add the elaborator's syntactic steps as hypotheses, since they can now fail
   for a well-typed input: `sorted : computed_assigned_sort ... = Some ...` and
   `runs : expose_type_head ... = Some ...`, with the real `whred` and `whnf`
   beside them when the proof needs to see the exposed head.
   This propagates into the "ready" predicates of the telescope and recursive
   sections: `validation_available` has to say that validation succeeds AND
   that its exposure does.
3. Squash the assumptions at the call sites, `(sq wfΣ)` and so on, and keep the
   section's own assumptions certified, since the theory reasons with them.
4. Use `transport_reduced_type_cert` where a real derivation is needed, and
   `map_squash`/`sq2`–`sq4` where a squashed one must be combined without being
   cleared.

## Remaining work, in dependency order

| File | lines | state |
| --- | --- | --- |
| `PCUICSafeConversion.v` | 229 | converted, compiles (in the WIP patch) |
| `PCUICSafeConversionView.v` | 348 | converted, compiles (in the WIP patch) |
| `PCUICNormalization.v` (conversion glue only) | 30 | converted (in the WIP patch) |
| `TemplateAnnotationSearch.v` | 1960 | converted with the recursive reader, compiles (in the WIP patch) |
| `TemplateAnnotationCompleteness.v` | 525 | the head, sort, agreement, checking and metadata sections restated and compiling; telescope, recursive-metadata and search sections to go |
| `TemplateBidirectional.v` | 499 | converted, compiles: the recovery theorem is propositional now |
| `PCUICNormalization.v` and the 13 fuel and properties files | ~9000 | converted, compile; `normalization_from_termination` is gone, since no fuel can be read out of a squashed typing |
| `PCUICPartialNormalization.v`, `PCUICCertifiedNormalizationFuel.v` | 260 | converted, compile |
| tests (`PCUICSafeConversion*Tests`, `TemplateBidirectionalTests`) | ~500 | converted, compile |
| `TemplateEnvWalk.v` | 300 | converted, not yet compiled |
| `TemplateEnvCheck.v`, `TemplateIndCheck.v` | 1113 | to do, including `∥ wf Σ' ∥` in `checked_global_env` |
| `TemplateAnnotationRecovery.v` | 127 | to do |
| completeness and integration proofs | ~6200 | to RESTATE, see the section above |

The ten `PCUICNormalization*` fuel and properties files do NOT break: they use
only `when_verified`, `decide_reflected`, `instance_dec`, `check_case_shape`
and `context_names_dec` from the elaborator, none of which carries a
certificate. The single exception is
`PCUICNormalizationTypedValidity.v:587`, which applies a
`normalization_function` to two typing derivations and so needs `sq` at that
one call.

The sweep is atomic for the build: the conversion layer and the elaborator
cannot compile against each other half converted, so the tree stays red from
the first file until the last. The work in progress is therefore kept outside
the branch:

- `git stash` entry "squash sweep WIP 3: recursive sort reader; computational path green"
- the same diff at `/home/rocq4lean/vendor/metalean-squash-wip.patch`

## How to tell it worked

Extract `check_template_environment` to Haskell and check that
`Property1` and `DeepNormalizationIn` no longer appear in
`Elaboration_resources`, and that the extracted entry point takes only the
environment, the guard oracle and the declarations. `Print Assumptions` should
still report the abstract guard and nothing new.
