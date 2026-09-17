# Development notes

See [PLAN.md](PLAN.md) for the 2026-09-17 assumption audit and the next steps
toward a certified conversion and type checker.

Working notes for whoever continues this branch. Source comments explain the
purpose of definitions, important hypotheses, and local proof invariants.
Longer explanations and development history are collected in two archives:

- [Shared metatheory and active normalization](proof-commentary.md)
- [Legacy conversion proofs](proof-commentary-legacy.md)

The archives preserve historical wording, including superseded proof-status
claims. Current definitions and theorem signatures determine the assumptions.
[`TO_REVIEW.md`](TO_REVIEW.md) records changes for review; this file tracks
statements that moved and old references to that review log.

## Statements that moved, and where they went

The comments no longer record these, because a reader of the current tree has
no reason to look for them where they are not.

| statement | was | is now |
|---|---|---|
| `ValidityProjStatement` | a `Context` in eight files of `Conversion/`, and a hypothesis of `PCUICValidity.v` | a theorem, `PCUICRecordEta.validity_proj_of_telescopes`, from the two telescope facts (O10) already assumes and from validity |
| `validity_global` | a `Context` in most files that needed a sort | a theorem, `PCUICValidityFull.validity_global_of`, since `type_Proj` carries the typing of its conclusion type |
| `telescope_chain_app_env` | the environment-quantified residue every `Conversion/` file carried | replaced by `IndParamsStatement`, strictly weaker, and by `telescope_chain_app` at the ambient environment |
| `DeepTypeContextChange` | an open statement | a theorem, `Conversion/PCUICNormal.deep_type_ctx` |
| (G1), validity in `cumul_typing_gaps` | a field of the record | no field: the five rules that would need a sort carry it themselves |
| (G4), the substitution congruence at one hole | a field of `cumul_typing_gaps` and of `whred_sr_gaps` | a theorem, `Typing/PCUICSubstCongr.conv_subst0_statement` |
| `wsr_validity` | a field of `whred_sr_gaps` | no field; the `wh_zeta` case applies the theorem |
| `wsr_iota_of_spine`, `wsr_proj_of_spine` | wrappers in `Conversion/Legacy/PCUICWhredSR.v` for clients holding the constructor spine facts | removed; `cumul_typing_gaps` carries the spine facts itself |
| `relevance_indices_independent` | a gap of (O2), for `wh_iota` | not needed; the rule reads relevance off the declaration. The statement is kept in `Conversion/Legacy/PCUICAlgoConvSound.v` because clients name it |
| `branch_spine_subst_stmt` and the other two `_stmt`s of `PCUICIotaTyping.v` | fields of `cumul_typing_gaps` | the record carries the SPINE facts instead, and `PCUICIotaTyping.v` proves the three from them |
| `red_typed_cumulSpec0_conv` and the three `_subject_typed` lemmas | `Conversion/Legacy/PCUICAlgoConvEta.v` | `Conversion/Legacy/PCUICAlgoConvProps.v`, at the AT-form of (O2), because `Conversion/Legacy/PCUICAlgoConvSound.v` needs the last one and is upstream |
| `fix_arg_ind_type` | a hypothesis everywhere | a theorem, `PCUICInjectivity.fix_arg_ind_type_of_inj`; it stays a `Definition` in `PCUICConstructSpine.v` because that file is upstream |
| `whred_normalize`, `whred_whnf_or_blocked` | untyped normalizers in `Conversion/Legacy/PCUICWhnfProgress.v` | removed with untyped progress; nothing consumed them |
| the five ill-typed `whne`/`whnf` shapes | rules of the legacy presentation | removed, so that the two presentations coincide; typed progress rules the shapes out instead |

## The `TO_REVIEW.md` section numbers the sources used to cite

`TO_REVIEW.md` was a chronological log with numbered sections and is now a
thematic document. The numbers survive only as parenthetical tags on a few
bullets, so the citations were removed from the sources. The ones that had
been cited, and what they were about:

- 1: the judgement call that `cumul_Ind` and `cumul_Construct` type the left side only
- 116 to 120: the presupposition principle, the five rules that gained a sort premise, and the saturation of `type_Proj` that made validity a theorem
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
