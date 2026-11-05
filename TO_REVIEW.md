# Spec changes awaiting review

Short list of what still needs a ruling and of decisions taken without one.
The current state is in `PLAN.md`, `safechecker/theories/README.md`,
`docs/abstract-positivity.md` and `UNIFORM_PARAMETERS_HANDOFF.md`. The long
historical log (detailed change list, 2026-10-21 status, untyped checker
plan, primitives plan) is in git: `git show b095d2c13:TO_REVIEW.md` (the last
long version); older ones at `6a9cc119f` and `eb88a8f0`. Comments in the
code citing "section N" or numbers like (49) refer to those versions.

Guiding principle: duplicated data in a node is compared, never forced equal.

## 1. Awaiting your ruling

**1.1 SProp subsingleton large elimination** (`e75a09764`). In
`check_ind_sorts` an SProp inductive with one constructor eliminates into any
sort when every relevant field occurs literally as an index of the conclusion
(`constructor_indices_cover`, EnvironmentTyping.v); gives `Eq`, `HEq`, `Acc`.
The singleton iota rules require `constructor_fields_are_proofs`.
*Question:* is Lean's literal test `In (tRel k) cstr_indices` the right one?

**1.2 Matches and fixpoints on records are ruled out** (`8571bf412`,
`f7999a5c1`). `case_side_conditions` has `no_eta`, `wf_fixpoint` has
`check_no_projections` (PCUICCumulativitySpec.v). Alternative: an
eta-expanding weak head rule as in Lean (`toCtorWhenStructure`) and Rocq,
needed if Lean `casesOn` on structures should stay a match. Which one?

**1.3 Structure-like inductives without projections are not records**
(`f7999a5c1`). `eta_record` requires declared projections; Lean treats every
one-constructor non-indexed inductive as a structure. Deliberate divergence,
closed only by the rule of 1.2.

**1.4 `dn_neutral_proj` carries `consistent_instance_ext`** (`fe8c0340c`).
Premise put on the normalization rule (normalization assumption asks more)
rather than derived through the typing boundary (which would make
`normal_derivation_typing` depend on `wf Σ`).

**1.5 `Property1` is assumed in its sorted form** (`c3a271b26`). Both types
and the returned component comparisons are typed at sorts. A strengthening:
equivalent to the unsorted form only under the conversion boundary.

**1.6 `ind_type_sort` may be removable** (`85c004e63`, `f75562469`). Only
reader is `idecl_binder`, where only the name matters
(Environment.v:479). *Question:* remove it or keep it as recorded data?

**1.7 `destArity_spec` only under `sorted_arity`** (`edd37e7b3`,
PCUICLiftSubst.v:710). Alternative: a `destArity` that checks recorded sorts.

**1.8 Guard contract strengthenings** (`ef2dfeb4e`, `4c7a14c16`).
`guard_extends` uses `lookup_agree` (forced by `arities_env`) instead of
`extends`; `guard_term_reannotation`/`guard_environment_reannotation` added;
the axiom `guard_red1` was dropped. *Please confirm* the contract shape
(PCUICGuardSpecification.v).

**1.9 Template guard coincidence** (2026-10-22). `TemplateGuardCoincide`
(`template_guard ... <-> fix_guard/cofix_guard`) is stated for every block,
typed or not; the earlier interface only asked it of well-typed blocks, which
suffices. Plus the class `TemplateGuardObligations`. Extraction uses
`direct_unguarded_template_guard` at `accept_all_guard`. Keep the stronger
statement?

**1.10 Lean quotients** (2026-10-23; the overall approach was ruled, the
details below were not). `cst_quot`/`on_quot_decl` against a schema;
retroknowledge `retro_quot`, `retro_quot_mk`, `retro_eq`; `quot_eq_shape`
pins `Eq` and its constructor `Eq.refl`; the `QuotType`/`QuotMk` constants
are the ones retroknowledge names (unique, as in Lean); no declaration order
imposed beyond what typing the schema forces; `cumul_quot_lift`/
`cumul_quot_ind` as typed redex rules; checked by `direct_quot_declaration`.

**1.11 Quotient reductions in normal forms** (2026-10-23/25).
- Matched argument must be relevant (Lean also reduces in Prop): divergence.
- `cumul_quot_lift` asks the `Quot.mk` codomain annotation to be
  non-propositional (needed by the set model): second divergence.
- `Quot.sound` is a safe axiom (setmodel `quot_sound_type`); a second shape
  `sprop_eq_type` (ConsistencySpec.v) admits the importer's `Quot.sound@1`.
  Checked only on hand-written terms (`AxiomExamples`), not on importer output.

**1.12 Uniform parameters** (`85144f509`, `958644196`, `b095d2c13`; see
`UNIFORM_PARAMETERS_HANDOFF.md`). Status unclear whether these need a
ruling: `ind_npars_rec` is recorded and authoritative (your choice);
`constructor_uniform` rejects the Rocq-accepted phantom-hidden neutral
application (you authorized this); SProp proofs stay opaque to the
uniformity comparison.

## 2. Decisions taken without you, still relevant

- **Abstract positivity** (`f241695b3` and follow-ups): `PositivityCriterion`
  is a parameter of `wf`; the production instance is opt-in
  (`PCUICPositivityDefault.v`), never global.
- **Nested kernel is the executable kernel** (`318d62e03`, `be6d7aa41`,
  `b095d2c13`); the direct kernel is the refinement reference; no Core/public
  split, uniformity checked per declaration.
- **Nested positivity restrictions**: fixpoint unfolding refused inside
  opened containers (`986ccbc6a`); openings bounded by an LPO on erased
  boundaries (`ba14db925`, `e6fc6cc34`), which decides which nested blocks
  are accepted; `rc_notin` capture condition (`ead08ea79`). Completeness is
  only for `nested_env_fixfree` environments.
- **Only the typed nested checker kept** (`e6ebf5e2d`, `9f922142a`).
- **Template inductives** translated as polymorphic blocks with Prop copies
  (`7834d9fe2`, `d04ec95fe`, `4cf83141f`); irrelevant variance decided on
  Template blocks and required well formed (`ca9477dbc`, `9176752e9`,
  `c346c39bd`).
- **Positivity up to reduction** (`17d8e19c3`): `pos_arg_red` with the
  untyped `positivity_step` (iota only at relevant inductives, fixpoints only
  on relevant declared arguments, closed bodies). Applies to the ordinary
  criterion; the production criterion is comparison-based. Status unclear
  whether still relevant.
- **Spec choices** (numbers refer to the long log): no inductive
  cumulativity (49, 50, 53, your ruling); `Property1` and
  `DeclarativeComparisonInjectivity` are assumptions (`32a978b72`); redex
  equations stay (`02672c34a`); constructor instance free in iota/proj;
  `cumul_LetIn` keeps `vdef` (`977d0bd84`); both iota rules use the declared
  relevance; `cumul_Case` without operational relevance selector
  (`c3818d02a`); match carries `pindices`/`psort` (`b9b981d39`);
  deterministic weak head strategy (19, 20); `DeepNormalizationIn` repaired
  (`0319b7fb5`).
- **Primitives** (`651531c67`, `a3e191d21`): `type_Prim` is active;
  `RetroknowledgeWellformed` replaces the primitive-free assumption; the
  set model keeps an empty-retroknowledge premise.

## 3. Open (not rulings)

- Normalization, `Property1`, declarative injectivity remain assumptions.
- No structural Template guard; consistency corollary for checker runs.
- `UntypedSafeChecker` is complete but not used by the kernel; lazy delta
  (old plan step 4) not done.
- General nested set-model completion unfinished.
