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
