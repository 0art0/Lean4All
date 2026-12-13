# CSLib optimization proof handoff

Start with the three transform operations. The benchmark workers in
[prepare-transforms.py](prepare-transforms.py) use the cached syntax cutoff
before descending into a subtree. Implement the corresponding optimization
at the Rocq level and use the extraction hooks for the cached implementation.
Keep the generated-source rewrite available for benchmark comparison.

## 1. Subtree shortcuts for lift, substitution, and closedness

Prove pointwise equality of the optimized workers with `Ast.lift`,
`Ast.subst`, and `Ast.closedn` for every term, cutoff, and lift or
substitution argument. Reuse `syntax_closed_lift` and
`syntax_supported_subst` in
[`TemplateSyntaxSharing.v`](../../../template/theories/TemplateSyntaxSharing.v)
and `syntax_summary_exact` in
[`TemplateSyntaxSummary.v`](../../../template/theories/TemplateSyntaxSummary.v).

- Connect a finite cached cutoff to `syntax_supported` and to both answers
  of `Ast.closedn`. Prove that a requested depth below the recorded cutoff
  makes `Ast.closedn` false. Track the unknown and noncanonical sentinels
  through extraction.
- Substitution can normalize a nested application spine even when a term is
  closed. Use supportedness for the identity step and retain the reference
  recursion and `mkApps` on noncanonical or unknown summaries.
- Prove that the machine-integer cutoff tracks the Rocq natural under
  binders, predicates, branches, and recursive definitions. Cover bounds
  for cutoff conversion and arithmetic. Include array and string expansion
  children in the summary invariant.
- Show that a memo hit has the current operation and argument, exact cutoff,
  and identical source term. Preserve this invariant across nested scopes
  and cache disposal. The summary metadata and annotation bit must remain
  independent in the extracted representation.

## 2. Skipping annotation on invariant terms

State an annotation identity predicate in Rocq. Show that every marked
term satisfies it, then prove that the active `CAnnotate` program returns
the original term for any admissible environment and context. Cover the
mutual-projection override in
[`LeanMutualTranslate.v`](../../../export/theories/LeanMutualTranslate.v)
and application rebuilding. The prototype marks canonical applications
whose head and arguments are annotation-invariant.

Prove the corresponding refinement of `amemo`. An early return omits
memo writes, so relate states by the existing memo invariants and equality
of subsequent annotations. Include fallback to `CAnnotate`, and check
that a memo lookup for a context and source stamp remains correct across
both paths. The implementation under review is
[annotation-shortcut.patch](annotation-shortcut.patch).

## 3. Sort-family query

In [`LeanTranslate.v`](../../../export/theories/LeanTranslate.v), prove
that each successful `infer_sprop` answer agrees with `Sort.is_sprop`
applied to the result of `sort_of` under the translator's admissible
context and environment invariants. Extend
[RelevanceSketch.v](../../../export/theories/RelevanceSketch.v) through application arity,
local definitions, instantiated global signatures, and both sides of
a product. Carry the result through `annotate_name`, the theorem sort
check, and declaration relevance.

`rwp_is_sprop_of` in
[`LeanTranslateRun.v`](../../../export/theories/LeanTranslateRun.v)
already checks the continuation for either boolean. A separate theorem
must establish agreement with the reference result. Check failure and
diagnostic behavior separately, especially when resolving a signature or
validating a product domain. Keep dependent signatures and unresolved
forms on the `sort_of` fallback.

## 4. Native replay and the bounded memo

In [`fast_constant.ml`](../../../prototype/fast-checker/fast_constant.ml),
show that each memo entry maps an identical Template object to the
translation for the current declaration scope. A structural hash chooses a
bucket and a hit requires physical identity. Clearing or evicting entries
must preserve the translated result, including native interning and
fixpoint side data used by the guard checker. Cover declaration reset and
the separate native arena used for reentrant literal validation.

That cache argument is one part of a larger obligation. Relate the
experimental native inference, cumulativity, and constant-checking hooks to
the extracted LN checker for the same checked prefix and configuration.
Show that an accepted native declaration has the reference checked view
and satisfies the kernel judgment. Account for the native carried index
against the reference lookups. The proved staged carrier already merged
on this branch is a separate component with its own exactness lemmas.

## 5. Translation indices and compact memos

The opt-in [translation index patch](translation-index.patch) changes
lookups and memo storage in the extracted translator. Establish their
refinement against the persistent maps and sets in `LeanTranslate.v`
and `LeanMutualTranslate.v`.

- For the frozen symbol and skeleton indices, prove that converting
  the identifier to a native byte string preserves equality. Show that
  folding over the map indexes exactly the empty module path, that the
  cache belongs to the current map root, and that other paths use the
  reference lookup.
- The certified translator now uses `completed_name_mem` and
  `completed_name_add` for the completed-name set. They are the reference
  set operations in Rocq. The native mirror is limited to the exact set
  root and the `LeanDirect` and `LeanDirect.Rec` paths. See
  [TO_REVIEW.md](../../../TO_REVIEW.md) for the extraction invariant and
  reference-checking switch. On the first 60,000 source records of CSLib,
  the same extracted binary took 60.267s and 61.234s with the mirror
  disabled and 57.945s and 58.488s with it enabled. These times measure
  translation after parsing on one pinned CPU. All four runs and the
  reference-checking run translated 63,020 declarations. A smaller
  2,000-record run produced byte-identical environments in both modes.
- Relate each Patricia trie to `ParseTable` by pointwise lookup. Prove
  that integer stamp conversion is injective on its accepted range,
  that wide keys stay exact through the fallback, and that compressed
  branches preserve the common low-bit prefix and discriminate on the
  next differing bit. Cover update, preservation of earlier roots,
  and insert-if-absent behavior.
- Lift the trie refinement to `tm_store`, `am_find`, and `am_ret`.
  The nested annotation memo must still distinguish context stamps
  from source stamps. Use the existing translation and annotation memo
  invariants in `LeanTranslateRun.v` to connect observations of the
  new tables to the reference computation.
- For the [integer memo keys patch](integer-memo-keys.patch), give each
  stored key a reference positive stamp. Show that compact parsing
  assigns the positive successor of each expression ID on both dense
  and sparse paths, including the machine-integer boundary. Metadata
  records reuse their child skeleton and its stamp. Show that advancing
  the annotation context stamp implements positive successor across the
  same boundary. Extend the pointwise trie refinement to the context and
  binder-interning maps and use it to preserve the fresh-context and
  binder-reuse invariants.

## Full-path correctness

For end-to-end equivalence, connect
[`Lean_compact.prepare`](../../../pipeline/lean_compact.ml) to the
extracted decoder and resolver. Compare source order, resolved expressions,
mutual groups, and the skeleton information supplied to the translator.
Include fallback at chunk boundaries, sparse IDs, duplicate definitions,
and invalid references.

The batch driver in [`template_first.ml`](../../../pipeline/template_first.ml)
now calls extracted `Driver.template_first_check` on the translated
environment. `template_first_check_accepts` relates acceptance to sealed
LN replay with the final universe and retroknowledge data. The replay
checks each declaration before sealing it and extending the carried
declaration and positivity-rank indexes. Their Rocq invariants identify
both maps with fresh construction on the exact sealed prefix.
`ROCQ4ALL_CARRIED_INDEX=0` selects ordinary index sharing for comparisons.
The remaining full-path proof connects preparation and translation,
including the selected universe-specialization policy, to the raw
environment passed to this checker.

## Validation for the proof-backed implementation

Run the exact-sharing suite and the deep-binder and noncanonical-spine
comparisons in [transform_edges.ml](transform_edges.ml). Re-run the
incremental and compact-parser fixtures. For the annotation changes,
compare whole translated environments as well as native verdicts. For
the translation indices, also run with `CSLIB_LOOKUP=verify` and check
the compact memo against `ParseTable` with wide keys, duplicate entries,
and earlier persistent roots. For
CSLib use the pinned export, `OCAMLRUNPARAM=o=120`, reference weak
interning, and identical parser and checker settings when comparing
arms. The [benchmark guide](README.md#full-run-with-subtree-shortcuts)
records the measured configuration and the full-run parity check.

## LN comparison backports on the pinned CSLib export

The comparison order in fast-checker commit `240014f8f` exposes a head,
tries congruence, and delays unfolding algebra operations. The LN path
implements parts of this order as proved positive shortcuts. It keeps
the existing relevance, context and operand checks. An inconclusive
probe continues through ordinary LN conversion. The reference guard
assumptions listed in `pipeline/Driver.v` still apply.

| Changes | Regression to watch |
| --- | --- |
| `d2ee06763`, `8a677b540` expose beta applications and functions stored under projections, then compare arguments using proof irrelevance | `Complex.isCauSeq_norm_exp`, `Complex.exp_zero` |
| `4818b6abb`, `59253e6e6`, `7e2c97d2b`, `100968282` compare evaluated constructor fields, indexed families and scalar operations, adapting the word policies in `249035ca6` and `09265bfb3` | UTF-8 assembly bounds, `USize.ofInt_neg_one`, `Int32.ofNat_div` |
| `3f26bb18c`, `b85c4e693` use the staged arithmetic backend for context and operand validation | `Char.toLower._proof_1`, `String.length_utf8EncodeChar` |
| `c76d9455b` compares lambda bodies in an extended context | `instCommSemiringNNRat._proof_5`, `Nat.pairwise_one_le_dist` |
| `88e5cb436` reuses lift and substitution results across nonadjacent DAG edges within a declaration | `Lean.Meta.DiscrTree.mergeTries` |
| `e7a0da359` checks the dependent branch type before singleton contraction during comparison of Grind denotations | `Real.sin_pos_of_pos_of_le_one._proof_1_3` |
| `84669b17a` compares the weak heads of distinct applications returning the same applied inductive family. `951a9354f` reuses successful direct inference within a declaration | `HasFTaylorSeriesUpToOn.comp`, `hasFTaylorSeriesUpToOn_succ_nat_iff_right` |
| `c26032d6d` defers repeated validation of Algebra and RCLike instances to LN conversion | `Algebra.tensorQuotientTensorEquiv_tmul`, `IntermediateField.splits_of_splits` |
| `8abced1c8` compares the arguments of `Nat.lor` when an append meets a bit-vector cast | `String.utf8EncodeChar_lt_utf8EncodeChar_of_utf8Size_lt` |
| `ec72ddb68` resolves carrier aliases through the declaration index carried by `0bb4efdd8` | `Matrix.instL2OpNormedRing`, `Matrix.l2_opNorm_conjTranspose` |
| `2d429d729` compares projected norm bounds and strict measure inequalities before unfolding | `FormalMultilinearSeries.nnNorm_changeOriginSeries_le_tsum`, `MeasureTheory.setToFun_finsetSum_measure` |
| `56be2dfba` shares the addition, multiplication and predecessor scans in separate weak tables keyed by declaration-list identity | `String.toList_eq_toListImpl` |

The Taylor proofs compare class instances obtained through different
projections. The declared result family selects the attempt. The guarded
evaluator and argument comparison must still establish conversion, and the
context and operand checks still run. The OCaml inference cache uses the
existing declaration replay policy with a separate table keyed by all nine
inputs. Its entries expire at the end of the declaration. Set
`ROCQ4ALL_WHNF_MEMO_CHECK=1` to recompute hits and compare the results.

On the pinned CSLib export, focused replays using the normal extracted
library took 30.15 s for declaration 76,964 and 11.50 s for declaration
73,989. Both had previously exceeded the 60 s per-declaration budget.

The carrier alias walks consume one cell of the declaration list for each
unfolding. This bounds recursion without searching the list for each name.
The source replay and renaming lemmas in `TemplateLNKernelConversion.v`
cover the new traversal. For the comparison scheduling changes, also time
`MeasureTheory.condExpIndSMul_ae_eq_smul`. Enabling every subtype
projection in a measure context can force validation of nested membership
proofs. The shortcut for projected norms checks the shapes on both sides.

With downstream-lean4 `b0acc7a5e2eaf68d5fc97ae71a631b65c9536ada`
and Lean `nightly-2026-11-17`, a 59-declaration regression selection at
`2d429d729` had 49 accepts, eight timeouts at 60 seconds and two rejections.
At `a341e4ff6` the same selection had 38 accepts, 19 timeouts and the same
two rejections. With the arithmetic dependency cache at `56be2dfba`,
50 passed, seven timed out and two were rejected. The newly passing
`String.toList_eq_toListImpl` took 55.05 seconds. The series bound at position 61,082 exceeded the budget in
the earlier sequential run and took 0.51 seconds on its prepared prefix
at `56be2dfba`. The November rejections involve `Acc.rec_eq_recC` and
`PFun.fixInduction_spec`. Preserve the existing restrictions on elimination
from irrelevant structural arguments when investigating these cases.

The separate `nightly-2026-12-12` export from downstream-lean4
`36ef0862d5c831bbd4039c756c931572e86b1fb6` uses leanexport 3.2.0.
Commit `b0c684aff` adds a 3.2.0 reader and reconstructs omitted proof
branches for ordinary Prop-valued recursors without large elimination.
The ordinary recursor checks still validate the generated terms. The
`PropRec32` fixture exercises two constructors and a higher-order recursive
field. With this reader, the December CSLib file (SHA-256
`185c9c585a4bad5d7f029b1046c23b1478da7f4a7ee9b3071f51fa85cf9687d0`)
translated from 474,771 source declarations to 499,168 checker declarations.
This measures translation only. Building the input required selecting
`.2` from the tuple returned by `getParamKinds` before mapping in Mathlib's
`Tactic/Widget/Conv.lean`. CSLib sources were unchanged.

For focused regression tests, compile `TemplateLNConversionTests.v`
and run `make -C pipeline test`. For a whole-library verdict, run the
normal `pipeline/checker.exe --lean --template-first` on the entire
pinned export. A replay starting from a prepared prefix only measures
the selected declarations. It cannot establish acceptance of the prefix.

### Quotients of propositions in the December nightly

Lean now declares the target universe of `Quot.{u}` as `max 1 u`.
For a proof carrier, the 3.2 importer supplies a one-field record in Type.
Its field is the proof. The constructor wraps a proof, and lifting and
induction use the projection. Every 3.2 file starts with the checked
support declarations and reserves the names `_Rocq4All.QuotProp`,
`_Rocq4All.QuotProp.mk` and `_Rocq4All.QuotProp.down`. This adds two
declarations to the resolved input. The original source needs no PLift
declaration. The ordinary quotient primitive and signature checks remain
in place. To reproduce the fixture, compile
`pipeline/fixtures/lean/QuotProp32.lean` and run
`leanexport QuotProp32 -- QAll QFun QProof`.

### December LN performance checks

With the two quotient support declarations, the same December file at
`880acaba3` yields 474,773 resolved inputs and 499,170 checker declarations.
The replay uses `--lean --template-first`, `ROCQ4ALL_CARRIED_INDEX=1`,
`ROCQ4ALL_COMPACT_MATCHER=1`, `OCAMLRUNPARAM=o=120` and an unlimited stack.
The 60-second wall-clock limit applies separately to each declaration.
Translation time is separate.

In focused tests, the extracted checker accepted 41 selected declarations
from prepared prefixes. The selection covers the Graphviz equation, nine
character proofs, 29 machine arithmetic cases and two earlier analysis
regressions. The worker checked each selected declaration with the recursive
guard enabled and compared its result to the prepared declaration view.
The following times exclude loading the prefix.

| Position (1-based) | Declaration or enclosing definition | Seconds |
| ---: | --- | ---: |
| 112472 | `Real.volume_eq_stieltjes_id` | 7.66 |
| 193982 | `Std.Internal.Sat.AIG.toGraphviz.go._unary.eq_def` | 4.16 |
| 216892 | `Char.of_all_eq_true_aux._proof_1_18` | 0.28 |
| 216980 | `Char.succ?._proof_7` | 5.26 |
| 217016 | `Char.succ?_eq._proof_1_11` | 3.84 |
| 217074 | `Char.of_any_eq_false_aux._proof_1_18` | 0.10 |
| 271192 | `Lean.Runtime.Big.mul1Loop._unary.eq_def` | 2.19 |
| 271733 | `Lean.Runtime.Big.mul._unary.eq_def` | 21.05 |

These measurements do not establish whole-library acceptance. A separate
screen of other slow declarations still hit the limit on
`Lean.Runtime.Big.divNLoop._unary` (271259) and its equation (271280).

The projection comparison in `f3d720253` exposes the definitions of
`wfParam` and the dependent pair projections before reducing a hash.
The later change in `880acaba3` compares pending byte writes before
unfolding the bounds checks. For character proofs, keeping the nested
validation functions shared is significant because the prefix cache keys
include the validation backend. The indexed lookup for Lean's `Bool`
still checks the candidate's literal type and searches the declarations
if the candidate fails.

### Comparison on 180 previously slow declarations

The [December results](december-ln-regressions.tsv) compare five extracted
checkers on the same prepared prefixes. The sample consists of 180
declarations that hit the time limit in earlier exploratory runs. It
overlaps the 41 focused tests above. It is deliberately biased towards
slow declarations, so these fractions cannot estimate the acceptance
rate or total runtime of CSLib.

| Outcome within 60 seconds | `898134c5d` | `880acaba3` | `2ab90b0b1` | `0ae3aad71` | `cdee5a156` |
| --- | ---: | ---: | ---: | ---: | ---: |
| Accepted with matching declaration view | 84 | 130 | 147 | 149 | 180 |
| Timed out | 96 | 50 | 33 | 31 | 0 |
| Rejected or returned a different view | 0 | 0 | 0 | 0 | 0 |

At `0ae3aad71` the table retains the first timeout at position 455022.
The same declaration passed in 50.53 seconds in isolation and 37.44 seconds
when its group was replayed. That replay brought the count to 150.
At `cdee5a156` all 180 declarations passed within the limit. The slowest
was position 455022 at 49.06 seconds.

Each position is one-based in the translated export. Each timing covers
one invocation of the declaration worker. A timeout records the elapsed
time when the alarm interrupted that invocation. Small differences in
elapsed time can reflect other jobs running on the same host. Only a
sequential check of the complete export can establish the final verdict.
