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

## Remaining work, in dependency order

| File | lines | state |
| --- | --- | --- |
| `PCUICSafeConversion.v` | 229 | converted, compiles (in the WIP patch) |
| `PCUICSafeConversionView.v` | 348 | converted, compiles (in the WIP patch) |
| `PCUICNormalization.v` (conversion glue only) | 30 | converted (in the WIP patch) |
| `TemplateAnnotationSearch.v` | 1611 | about two thirds converted (in the WIP patch) |
| `TemplateBidirectional.v` | 499 | to do |
| `TemplateAnnotationRecovery.v` | 127 | to do |
| `TemplateEnvCheck.v`, `TemplateIndCheck.v` | 1113 | to do, including `∥ wf Σ' ∥` in `checked_global_env` |
| `PCUICPartialNormalization.v`, `PCUICCertifiedNormalizationFuel.v` | 260 | to do: `∥ wf Σ ∥` and squashed typing arguments |
| completeness and integration proofs | ~6200 | mechanical repair: `sq` on construction, `destruct` on use |
| tests | ~500 | mechanical repair |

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

- `git stash` entry "squash sweep WIP: conversion layer + elaborator (partial)"
- the same diff at `/home/rocq4lean/vendor/metalean-squash-wip.patch`

## How to tell it worked

Extract `check_template_environment` to Haskell and check that
`Property1` and `DeepNormalizationIn` no longer appear in
`Elaboration_resources`, and that the extracted entry point takes only the
environment, the guard oracle and the declarations. `Print Assumptions` should
still report the abstract guard and nothing new.
