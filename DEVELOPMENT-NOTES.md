# Development notes

See [PLAN.md](PLAN.md) for the 2026-09-17 assumption audit and the next steps
toward a certified conversion and type checker.
The current dependency order for conversion soundness and completeness is in
[SOUNDNESS_COMPLETENESS_PLAN.md](SOUNDNESS_COMPLETENESS_PLAN.md).

The binary normalization field was removed on 2026-09-18. Property 1 and
conversion boundary are explicit hypotheses; completeness has additional open
comparison and inversion obligations. See the current table at the start of
`PLAN.md`; the milestone descriptions below predate this change.

Working notes for whoever continues this branch. Source comments explain the
purpose of definitions, important hypotheses, and local proof invariants.
Longer explanations and development history are collected in these notes:

- [Shared metatheory and active normalization](proof-commentary.md)
- [Legacy conversion proofs](proof-commentary-legacy.md)
- [Extended code commentary](EXTENDED-CODE-COMMENTARY.md)

The archives preserve historical wording, including superseded proof-status
claims. Current definitions and theorem signatures determine the assumptions.
[`TO_REVIEW.md`](TO_REVIEW.md) records changes for review; this file tracks
statements that moved and old references to that review log.

## Unused legacy sources removed

The import closure of the non-legacy PCUIC and safe-checker modules keeps
nine modules in [`Conversion/Legacy`](pcuic/theories/Conversion/README.md).
Nine unused modules were removed first: `PCUICAlgoConvComplete`, `PCUICAlgoConvEta`,
`PCUICAlgoConvLegacyIncomplete`, `PCUICAlgoConvSym`, `PCUICAlgoConvTrans`,
`PCUICConvAssembly`, `PCUICNormalBridge`, `PCUICSymAudit`, and `PCUICWhredSR`.
The unbuilt, unreferenced root file `oldLoopChecking.v` was also removed.

A second pass traced references lemma by lemma through the `.glob` files
instead of module by module. Seven further modules were still imported but
had no definition or lemma reachable from any non-legacy module:
`PCUICAlgoConvCtx`, `PCUICAlgoConvRename`, `PCUICAlgoConvRenameIota`,
`PCUICAlgoConvType`, `PCUICSoundnessOf`, `PCUICSubstAudit` and
`PCUICWhnfProgress`. They were removed together with the dead lemmas that
referred to them in four retained modules: the fixpoint symmetry proof in
`PCUICFixContext` (its four fixpoint-context lemmas stay), the progress
theorem, its irrelevant-fixpoint closure and the blocking refutation in
`PCUICValueShape`, the `CaseCtxStatement` and `NoBlockStatement` interfaces in
`PCUICConvStatements`, and an unused soundness instantiation in
`PCUICConvCheckSubst`. Every lemma deleted this way was unreachable from
active code, so no active theorem changed.

The nine remaining modules then left `Conversion/Legacy` for
`Conversion`, under names that describe what they provide today:

| Former name | Current name |
|---|---|
| `PCUICNormalLegacy` | `PCUICWeakHead` |
| `PCUICAlgoConv` | `PCUICConvCheck` |
| `PCUICAlgoConvProps` | `PCUICConvCheckProps` |
| `PCUICAlgoConvSound` | `PCUICConvCheckSound` |
| `PCUICAlgoConvSubst` | `PCUICConvCheckSubst` |
| `PCUICAlgoConvSymFix` | `PCUICFixContext` |
| `PCUICOpenStatements` | `PCUICConvStatements` |
| `PCUICNoBlock` | `PCUICValueShape` |
| `PCUICWhnfTypeShape` | `PCUICWhnfTypeShape` |

The two commentary archives keep their historical section names; only their
source links follow the files.

Source comments now describe the retained definitions without pointing to
removed modules. Historical Markdown links to deleted sources point to their
last version in Git; the notes below preserve their earlier status.

Validation: a clean PCUIC and safe-checker rebuild passed (`make -j4 all`),
compiling 139 PCUIC modules and all seven checker modules. The regenerated
import graph confirms that each retained legacy module has an active consumer.
The public theorem signature and axiom audit is identical to the pre-cleanup
output.

## Statements that moved, and where they went

This table records an earlier refactor. The `cumul_typing_gaps` and
`deep_cumul_typing_gaps` records have since been removed. Public endpoint
typing now follows from well-formedness and deep normalization in
[`PCUICCumulTyping.v`](pcuic/theories/PCUICCumulTyping.v); shared helpers
moved to `PCUICCumulTypingCore.v`.

The comments no longer record these, because a reader of the current tree has
no reason to look for them where they are not.

| statement | was | is now |
|---|---|---|
| `ValidityProjStatement` | a `Context` in eight files of `Conversion/`, and a hypothesis of `PCUICValidity.v` | a theorem, `PCUICRecordEta.validity_proj_of_telescopes`, from the two telescope facts (O10) already assumes and from the typing boundary |
| `validity_global` | a `Context` in most files that needed a sort | a theorem, `PCUICValidityFull.validity_global_of`, since `type_Proj` carries the typing of its conclusion type |
| `telescope_chain_app_env` | the environment-quantified residue every `Conversion/` file carried | replaced by `IndParamsStatement`, strictly weaker, and by `telescope_chain_app` at the ambient environment |
| `DeepTypeContextChange` | an open statement | a theorem, `Conversion/PCUICNormal.deep_type_ctx` |
| (G1), the typing boundary in `cumul_typing_gaps` | a field of the record | no field: the five rules that would need a sort carry it themselves |
| (G4), the substitution congruence at one hole | a field of `cumul_typing_gaps` and of `whred_sr_gaps` | a theorem, `Typing/PCUICSubstCongr.conv_subst0_statement` |
| `wsr_validity` | a field of `whred_sr_gaps` | no field; the `wh_zeta` case applies the theorem |
| `wsr_iota_of_spine`, `wsr_proj_of_spine` | wrappers in `Conversion/PCUICWhredSR.v` for clients holding the constructor spine facts | removed; `cumul_typing_gaps` carries the spine facts itself |
| `relevance_indices_independent` | a gap of (O2), for `wh_iota` | not needed; the rule reads relevance off the declaration. The statement is kept in `Conversion/PCUICConvCheckSound.v` because clients name it |
| `branch_spine_subst_stmt` and the other two `_stmt`s of `PCUICIotaTyping.v` | fields of `cumul_typing_gaps` | the record carries the SPINE facts instead, and `PCUICIotaTyping.v` proves the three from them |
| `red_typed_cumulSpec0_conv` and the three `_subject_typed` lemmas | `Conversion/PCUICAlgoConvEta.v` | `Conversion/PCUICConvCheckProps.v`, at the AT-form of (O2), because `Conversion/PCUICConvCheckSound.v` needs the last one and is upstream |
| `fix_arg_ind_type` | a hypothesis everywhere | a theorem, `PCUICInjectivity.fix_arg_ind_type_of_inj`; it stays a `Definition` in `PCUICConstructSpine.v` because that file is upstream |
| `whred_normalize`, `whred_whnf_or_blocked` | untyped normalizers in `Conversion/PCUICWhnfProgress.v` | removed with untyped progress; nothing consumed them |
| the five ill-typed `whne`/`whnf` shapes | rules of the legacy presentation | removed, so that the two presentations coincide; typed progress rules the shapes out instead |

## The `TO_REVIEW.md` section numbers the sources used to cite

`TO_REVIEW.md` was a chronological log with numbered sections and is now a
thematic document. The numbers survive only as parenthetical tags on a few
bullets, so the citations were removed from the sources. The ones that had
been cited, and what they were about:

- 1: the judgement call that `cumul_Ind` and `cumul_Construct` type the left side only
- 116 to 120: the presupposition principle, the five rules that gained a sort premise, and the saturation of `type_Proj` that made the typing boundary a theorem
- 122: `cumul_typing_gaps` carrying the constructor spine facts rather than the three `PCUICIotaTyping.v` statements
- 123: `wsr_validity` and what `checkclosure.py` cannot see inside a record
- 124: the `cumul_Case` mirror premises and the shrinking of (G8)
- 125, 126, 137, 145, 149: the substitution congruence at many holes
- 128 to 130, 133: the circularity around `IndParamsStatement`, and its resolution
- 131, 132: the elimination premise of `cumul_iota_irrel`
- 135, 136: `ind_telescope_chain_ind` and the entries, not merely the lengths
- 141: the let-free restriction on declared telescopes in `conv_spine`
- 152: the branch context at the constructor's parameters against the case's
- 161, 162: the sort `branch_spine_subst_stmt` is stated at
