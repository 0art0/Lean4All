# Sharing of argument comparisons

Status: implemented on branch `argcmp-share`, by the user's ruling of
2026-11-25 ("go with option 1"). It caches positive conversion answers in the
trusted extraction layer. An independent review of the same day found nothing
blocking and asked for the restriction to positive answers, which is what
this document describes.

## The profile

Measured on the sine statement (the `sin` benchmark input, about 35 s before
this change), with the production checker and a counting prototype.

- The statement issues 134 hinted probes, 22 of them outermost. Two
  outermost probes, on the same two sides, cost 17.4 s and 14.5 s: 31.9 s of
  32.4 s. Every weak-head request of the second is already a hit of the
  weak-head table.
- Each of the two contains 4 probes at depth 1, each of which contains 4 leaf
  probes at depth 2 (0.8 to 1.0 s each). A leaf does one `arguments_only`
  pass, in which one comparison (`Grind.CommRing.Expr.denote e` against a
  difference of `Complex.exp` terms) takes half of the work and is done
  twice.
- Counted over the whole statement by (level, context, left, right), the
  three argument comparers receive 5992 comparisons, of which 109 are
  distinct. The conversion requests are 78485, of which 825 are distinct.

The weak-head table does not remove this cost: the repeated work is the walk
of the comparison itself, whose weak-head requests are already replayed.

## The design

Source: `UntypedOpaqueConversion.argument_share level declarations universes
backend Γ t u reference := reference tt`, wrapped around the bodies of
`opaque_frontend_probe`, `opaque_structural_probe` and
`opaque_argument_probe`. The three definitions are equal to their former
bodies by reflexivity (`opaque_frontend_probe_reference` and the two others
in `UntypedOpaqueReplay.v`), and no statement about them changed.

Sanity lemmas about the source hook (`UntypedOpaqueReplay.v`, no axiom):

- `opaque_frontend_answer_unique`, `opaque_structural_answer_unique`,
  `opaque_argument_answer_unique`: a comparer has at most one answer for its
  inputs;
- `opaque_frontend_answer_replay` and the two others: a value that returns
  this answer has exactly the answers of the comparer.

These hold of every Rocq function. They say nothing about the extracted
comparer, whose answer depends on the state of the native tables, and they
are not the justification of the table (see "Which answers are stored").

Extraction: `argument_share` is realized by `Argument_memo.share`
(`pipeline/argument_memo.ml`), a table that lives in the declaration scope
of `Whnf_memo`.

### The key

| component | how it is compared | why it is needed |
|---|---|---|
| level | integer | the three comparers are different functions |
| declarations | physical identity | argument of the comparer |
| universe comparison | physical identity | argument of the comparer |
| staging tag of `Whnf_memo` | physical identity | defensive, see below |
| backend record | physical identity | carries selection, proposal, request body, executor and what they close over |
| local context | field by field, as `Whnf_memo` | argument of the comparer (it has one context) |
| left term, right term | physical identity, in order | arguments of the comparer |

A comparer has no other input: no fuel, no section variable, and no guard
argument. Its guarded runs are started by itself with the guard
`opaque_request_allowed declarations`. The oracle is forced inside a guard
node of the caller's tree, not sent as a request, so a guard in force around
the caller cannot forbid anything inside the comparison.

A staged request body enters a comparer only as a field of its backend
(`staged_split_backend`), so the backend component separates staged and
reference comparisons. The staging tag is kept as well so that a breach of
the extent invariant of `whnf_memo.ml` would separate entries instead of
mixing them.

### Which answers are stored

Only `Some true`, when a completed run of the comparer on the keyed inputs
returns it. `Some false` and `None` are declines; they are never stored and
are computed again each time.

Why a stored `Some true` may be replayed: it is sound whenever it is
returned, whatever the native tables held during the run
(`opaque_frontend_lazy_sound`, `opaque_structural_lazy_sound`,
`opaque_argument_lazy_sound` in `UntypedOpaqueCorrectness.v`, through
`RequestGuard.run_replays` for the guarded runs). These lemmas conclude the
convertibility of the two terms in the context, a fact about the keyed inputs
that does not depend on when it is asked. Consumers of a comparer treat
anything else as a decline and keep their own comparison for it.

What stays trusted: the consumer theorems (`untyped_complete_with`,
`recursive_request_sound_with`, `recursive_defined_with`) are stated for a
fixed oracle function, sound on `Some true` and defined. The shipped oracle is
not that function. The extracted comparer depends on the state of the native
tables (`whnf_memo.ml`, "Guarded probes": a replayed weak-head answer hides
its requests from a guarded run; `oracle_memo.ml`: the evaluator answers as
at another fuel), and this table adds its replays. The shipped oracle differs
from the Rocq function only in when it answers `Some true` rather than a
decline, and it never answers `Some true` unless a completed run did.

Why declines are not stored. A stored decline would need a further, unproved
argument (that a decline replayed where a second run would succeed never
changes a verdict), and it is the only way this table could turn an accepted
declaration into a timeout. It also brings almost nothing. Measured on the
all-answer table: every hit was `Some true` on sine (4199) and on
`Complex.exp_zero` (565), 2575 of 2578 on the fixture `oracle_arith`, 50,087
of 50,146 on an omega reproducer, and `None` was never stored. With positive
answers only, a comparer that declines first and succeeds later gives its
later answer, as it does without the table.

### Scope, bound, check mode

The table is dropped when the declaration scope ends, also by an exception,
and is emptied when it reaches 1,048,576 entries. An answer is stored when the
forced value returns, and only if the same scope is still active; a comparison
that raises stores nothing.

`ROCQ4ALL_WHNF_MEMO_CHECK=1` makes every hit run the comparison again; the
new answer is returned and must be `Some true` (exit code 4 otherwise). In
that mode the weak-head table does not replay either, but the evaluator table
(`oracle_memo.ml`) still replays, so the extracted comparer is not the Rocq
function there either. Check mode validates the key on the inputs it is run
on. It does not validate the trusted step of the previous section.

## What is trusted

- A key match implies Rocq equality of the inputs (physical identity of
  extracted values implies their Rocq equality).
- An entry is written only when the reference returned `Some true` for its
  key (read off the code: the store follows the call, with no interpreter in
  between).
- That the machines consuming a comparer reach the same verdicts with the
  shipped, state-dependent oracle as with a fixed one. The proved part is
  that every `Some true` it gives is sound and that the consumer theorems
  hold for any fixed sound and defined oracle.

## Measurements

Single declaration replays, sequential, one process at a time, two rounds
alternating the two binaries. Kernel seconds of the declaration, both rounds.

First run: "no table" is the tree with the extraction of `argument_share`
replaced by the identity (`reference ()`); "all answers" is the table as
first committed, which also stored declines.

| declaration | no table | all answers |
| --- | --- | --- |
| `Real.sin` hotspot (sine) | 32.92, 32.70 | 5.37, 5.50 |
| `Complex.exp_zero` | 0.720, 0.719 | 0.706, 0.722 |
| `link2._proof_40` | 7.63, 7.69 | 7.40, 7.43 |
| balance | 20.83, 21.13 | 19.64, 19.54 |
| o3 | 0.532, 0.511 | 0.513, 0.515 |
| o4 | 1.625, 1.654 | 1.529, 1.522 |

Second run, for the restriction to positive answers: the table storing all
answers against the table as it is now.

| declaration | all answers | positive only |
| --- | --- | --- |
| `Real.sin` hotspot (sine) | 5.23, 5.21 | 5.29, 5.29 |
| `Complex.exp_zero` | 0.696, 0.698 | 0.693, 0.695 |
| `link2._proof_40` | 7.03, 7.02 | 7.05, 7.06 |
| balance | 19.23, 19.26 | 19.36, 19.44 |
| o3 | 0.480, 0.492 | 0.491, 0.489 |
| o4 | 1.433, 1.446 | 1.453, 1.434 |

The restriction costs at most about one percent (sine, balance).

Table reach on the pipeline fixture `oracle_arith`: 3438 requests, 2575 hits
(2578 when declines were stored); in check mode 4890 requests, 4027 hits, all
4027 recomputed, no mismatch. The pipeline test requires at least 1000 hits
there, since the 105 entries of the manifest never hit the table. The 38
timeout reproducers keep their verdicts (33 accepted, 5 over the 150 s limit,
without the table, with all answers and with positive answers only); in check
mode no mismatch is reported. An omega reproducer with about 50,000 hits was
considered as a pipeline fixture and left out: it takes about 30 s (34 s in
check mode).
