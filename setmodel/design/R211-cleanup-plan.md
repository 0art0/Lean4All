# R211: reorganisation of setmodel/theories (nesting files into theories/Nested/, merge small files)

Base af5ec37b0 (run 210). Pure reorganisation: no statement, definition body or proof script changes.

## 1. Inventory and classification

Before: 663 `.v` files in `theories/` (209882 lines), 321 of them under 150 lines.

Rule: seed CORE = the set-model / non-nested files (names without `Nested` and outside the M6 capture/copy/head/generic-block families: `ModelGeneric*`, `ModelCapture*`, `ModelCopy*`, `ModelHead*`, `ModelRealizedEnvironment`, `ModelTypedOccurrences`, `ModelSharedParametersTests`); CORE is closed under dependencies (.Makefile.rocq.d). Everything else is NESTING.

- CORE (42 files, stay in `theories/`): `AccNExample`, `Assumptions`, `AxiomExamples`, `CheckerConsistency`, `CheckerConsistencySpec`, `Consistency`, `ConsistencySpec`, `FreshNameInvariance`, `ModelAbsSem`, `ModelAbsSyntax`, `ModelAbsTyped`, `ModelAxioms`, `ModelBlocks`, `ModelCase`, `ModelCountable`, `ModelFibreSmall`, `ModelFix`, `ModelFixOk`, `ModelFixSol`, `ModelFixType`, `ModelGlobal`, `ModelInductive`, `ModelInterp`, `ModelPCUICLemmas`, `ModelQuot`, `ModelRecursive`, `ModelRel`, `ModelRelBlock`, `ModelSets`, `ModelSound`, `ModelTelescope`, `ModelW`, `NestedUnaryObservations`, `SetLogic`, `SetTheory`, `SupportedDec`, `SupportedPositivity`, `SupportedPositivityUp`, `SupportedSpec`, `ZFAcc`, `ZFLibrary`, `ZFNat`.

- NESTING (621 files, move to `theories/Nested/`), 311 of them under 150 lines.

- Borderline (decided as stated): `NestedUnaryObservations` is CORE because `ModelInductive` requires it (name says nested, content is a structural view of unary containers); `FreshNameInvariance` is generic (its header says it could move to pcuic), used only by NESTING files, kept CORE (no set-model or nesting content); `SupportedPositivityUp` (positivity reader through universe lifts, only client `ModelNestedPosUp`) kept CORE with the other `Supported*` files; `ModelFibreSmall` (D118-1 fibre smallness, no client) CORE. The 16 non-`Nested`-named NESTING files are the M6 capture/copy/head/generic-block files listed above, all of which depend on NESTING files.

## 2. Name resolution after the move

- `-R theories MetaRocq.SetModel` maps `theories/Nested/X.v` to `MetaRocq.SetModel.Nested.X`; every client uses `From MetaRocq.SetModel Require ... X` (partial qualification), which keeps resolving. No `Require` line changes for the move.
- Fully qualified `MetaRocq.SetModel.X` occurrences: none in theories, tests-long, tests-extracted, tools, ../Makefile, design/r185 (only an archived diff `design/r194/experiment-A1.diff.txt`, left as is).
- Print Assumptions (`design/r185/PA10.out.txt`) names only `Z.`/`C.` and Stdlib primitive modules, so the move cannot change it.
- Extraction: module names are the short file names, unchanged by the move.
- Build artefacts `theories/X.{vo,vos,vok,glob}` and `.X.aux` of moved files are deleted (otherwise `Require X` would be ambiguous between `MetaRocq.SetModel.X` and `MetaRocq.SetModel.Nested.X`). The 21 stale `.vo` without source in `theories/` (old `ModelNestedTau*Np*`, `NestedMvpNokIx`) are left alone.
- Paths outside theories: `_RocqProject.in`; `README.md` links `theories/X.v`; `tools/test-staged-uniformity-capture.py` hard-codes `setmodel/theories/NestedSourceCaptureKernelTests.v` and `.../ModelNestedStagedUniformity.v` (path strings updated); `tools/test-nested-positivity.py` only passes `-R setmodel/theories` (unchanged). `tools/check-build-coverage.py` reads the project files (no hard-coded setmodel theory names).

## 3. Merge plan

Safety rules used to select merges (conservative):
- never absorb a file whose name is used outside theories (tests-long, tests-extracted, design/r185, design/r205 driver sources, tools) -- it may only be the surviving name;
- never absorb a file referenced elsewhere as a qualified module/library prefix (`X.name`, e.g. functor `X.X`), never absorb a non-leaf file that defines a Module (constraint 3: no functor merges, no new module wrappers);
- nothing in the transitive dependency set of `ModelNestedEnvTests`/`NestedEnvConsistency` (191 files) is merged, so the protected files and their dependency set are untouched apart from paths; `ModelNestedEnvTests`, `NestedEnvConsistency` and `ModelNestedEnv` are never merged;
- no theory file is merged with a tests file (tests keep paying vm_compute alone);
- a merge is a concatenation in dependency order; the `Require` sentences drop the names of the cluster members; clients' `Require` tokens are renamed to the surviving name; a separator comment `(* ---- run 211: merged from X.v ---- *)` is added and the duplicated MIT header line removed;
- verification of name resolution: the `.glob` reference/definition stream of every file (offsets and library-reference entries ignored, library paths renamed by the file map) must equal the concatenation of the streams of its sources in the baseline build: this proves that no identifier in any file (merged or client) resolves to a different constant.
- a merge that needs any proof edit (collision, option, hint) is dropped and listed.

### Batch A: linear absorption (A has exactly one client B; A merged into B under B's name)

No dependency is added anywhere: B's clients already loaded A through B.

| surviving file | absorbed | total lines |
|---|---|---|
| ModelNestedJointCompilationTests | NestedActiveCompilationTests | 143 |
| ModelNestedSupportedCorrTests | NestedSupportedTargetTests | 195 |
| ModelNestedKKBornFoldTests | ModelNestedBornIxKTests | 136 |
| NestedSharedParametersTests | NestedConstructorRecordsTests | 111 |
| ModelNestedTauNp | NestedMvpNpCtorShape, ModelNestedTauRecArgNp | 3463 |
| NestedMvpArgCoverN11 | NestedMvpArgCoverN10 | 272 |
| NestedMvpBornBodiesIx | NestedMvpBornCopiesIx3 | 350 |
| NestedMvpBornFieldCkC | NestedMvpUnivL | 177 |
| NestedMvpBornPreG | NestedMvpBornPre | 233 |
| NestedMvpCopyZ | NestedMvpContainerZ | 136 |
| NestedMvpMutualizeKKeptP | NestedMvpConvP | 188 |
| NestedMvpMutualizePos | NestedMvpMutualizeWf | 149 |
| NestedMvpNpOnInd | NestedMvpNpPositivity | 233 |
| NestedRigidSources | NestedRigidExpansion | 428 |
| NestedTypedGenericReflection | NestedUniformInstantiationInvariants, NestedUniformInstantiationTemplate, NestedTypedGenericFieldReadback | 539 |

### Batch B: leaf clusters (files without any client, same topic)

Tests leaves are grouped by the theory they exercise; a few theory leaves (no clients) are grouped with their sibling. The merged file requires the union of the members' dependencies; it has no client, so no other file gains a dependency.

| new file | members | total lines | why |
|---|---|---|---|
| ModelCapturesTests | ModelCopyCapturesTests, ModelGenericCopyCapturesTests, ModelGenericHeadCapturesTests | 71 | model tests of the copy/generic copy/generic head capture files |
| ModelNestedOpeningTests | ModelNestedCompositionalOpeningTests, ModelNestedModeledOpeningTests, ModelNestedPolynomialOpeningTests, ModelNestedRecursiveOpeningTests, ModelNestedUnitArityTests | 403 | model tests of the opening family (compositional, modeled, polynomial, recursive, comparison/unit arity) |
| ModelNestedObservationTests | ModelNestedComputedObservationTests, ModelNestedConstructorObservationTests, ModelNestedGenericObservationTests, ModelNestedObservationRecoveryTests, ModelNestedObservedChildrenTests | 411 | model tests of the observation family |
| ModelNestedLetterTests | ModelNestedExTests, ModelNestedRxTests, ModelNestedGx2Tests, ModelNestedYxTests, ModelNestedFxTests | 377 | short client tests over the Cv/Gx/Ax fixtures (Ex, Rx, Gx2, Yx, Fx) |
| ModelNestedEnvClientTests | ModelNestedOpenKeyTests, ModelNestedZetaTests, ModelNestedYcvTests | 196 | leaf tests over the ModelNestedEnvTests fixture (open key, zeta, Ycv); the protected file itself is untouched |
| ModelNestedRealizationTests | ModelNestedBlockRealizationTests, ModelNestedContainerRealizationTests, ModelNestedFiniteTargetTests, ModelNestedSupportedCorrTests, ModelNestedPolynomialSetsTests, ModelNestedLawfulSlicesTests, ModelNestedSupportedSlicesTests | 656 | block/container/polynomial/finite-target realization and slice tests |
| ModelNestedTelescopeTests | ModelNestedTelescopeSignatureTests, ModelNestedUniformTelescopeTests, ModelNestedStratifiedTests, ModelNestedFibresTests | 522 | telescope signature, uniform telescope, stratified and fibre tests |
| ModelNestedCompilationTests | ModelNestedCatalogCompilationTests, ModelNestedCheckingTests, ModelNestedJointCompilationTests, ModelNestedMarkerTests, ModelNestedInstantiationTests, ModelSharedParametersTests, ModelNestedConstructorErasureTests, ModelNestedMutualGuardRepairTests | 495 | catalog/joint compilation, checking, marker, instantiation, shared parameters, erasure, guard repair tests |
| ModelNestedSourceTests | ModelNestedProjectionParameterLetsTests, ModelNestedStagedConstructorLocalityTests, ModelNestedStagedUniformityTests, ModelNestedSourceExtractionTests, ModelNestedExtractedFixedPointTests, ModelNestedSourceIndexGuardTests, ModelNestedCaptureZetaTests | 285 | source extraction, parameter lets, staged locality/uniformity, source index guard, capture zeta tests |
| NestedCaptureTests | NestedCaptureBindersTests, NestedCaptureCertificatesTests, NestedHeadTranslationTests, NestedPositivityMaterializationTests | 254 | syntactic capture tests (binders, certificates, head translation, positivity materialization) |
| NestedCompiledTests | NestedCompiledArityTests, NestedCompiledConclusionTests, NestedFamilyArityTests, NestedExpansionNumberingTests | 280 | compiled arity/conclusion, family arity, expansion numbering tests |
| NestedObservationTests | NestedGuardedObservationTests, NestedObservationMutualTests, NestedObservedEncodingTests, NestedFixedPointLocalityTests | 244 | syntactic observation tests (guarded, mutual, encoding, fixed-point locality) |
| NestedMvpMutualizeKVariantTests | NestedMvpMutualizeKIsoTests, NestedMvpMutualizeKKeptTests, NestedMvpMutualizeKLastTests, NestedMvpElabDTests | 286 | tests of the mutualize-K variants (Iso, Kept, Last) and ElabD |
| NestedMvpCheckTests | NestedMvpBodyCheckTests, NestedMvpInferXTests, NestedMvpNormTests, ModelNestedUpIndATests | 268 | MVP compile-side checks: body check, inferX, norm, UpIndA |
| ModelNestedRechain | ModelNestedRechain, ModelNestedRechainD | 78 | theory leaves: rechain and its D variant |
| ModelNestedSignatures | ModelNestedGuardedSignature, ModelNestedObservedSignature | 194 | theory leaves: guarded and observed signatures |
| ModelNestedFamilies | ModelNestedFamilies, ModelNestedCompletedMutual | 86 | theory leaves over NestedFixedPoint: families and completed mutual |
| NestedMvpMutualizeKRename | NestedMvpMutualizeKGuard, NestedMvpMutualizeKRename | 220 | theory leaves of mutualize K: guard and rename |

Expected effect: 18 files absorbed in batch A, 57 files fewer in batch B: 663 -> 588 files.

### Not merged (by rule), for the record

- Functor/module files with clients (constraint 3), ~230 NESTING files: most small NESTING files are `Module X (Z) (C). Include Y.Y Z C. ... End X.` units used as `X.X` by their clients; merging them needs inner module wrappers (qualified names change) -- not done.
- Theory files with a single client that is a tests file (`NestedCatalogShape`, `NestedFixedPointLocality`, `NestedSharedParameters`, `NestedMvpMutualizeKScan`): would mix theory into tests.
- `NestedInductiveRenamingCases` -> `NestedInductiveRenamingTyping`: in the protected dependency set.
- Files used by tests-long / tests-extracted / design driver sources (190 names) are never absorbed.
- Born test leaves other than the `ModelNestedBornIxKTests` absorption, and `ModelNestedBornChecksTests`: left (born chain caution, run 193).

## 4. Perf protocol

- Baseline: from-scratch `make -j8 real-all TIMED=1` of a copy of the base tree in the scratch dir (per-file times and wall). After: same on a copy of the final tree. Load recorded every minute.
- Protected: `ModelNestedEnv.v`, `ModelNestedEnvTests.v` (3 interleaved rounds base/final with `rocq c ... -o scratch`), born chain `ModelNestedBornCorrR.v`, `ModelNestedBornNp.v` likewise.

- Baseline measured at af5ec37b0 (scratch copy, from scratch `make -j8 -f Makefile.rocq real-all TIMED=1`, load avg 5.5-9.9,
  partly another user's jobs): wall 919 s, sum of per-file user times 3268 s (real 3736 s); ModelNestedEnv 20.5 s user,
  ModelNestedEnvTests 108.3 s, ModelNestedBornCorrR 4.5 s, ModelNestedBornNp 6.3 s, ModelNestedTauNp 12.1 s.

## 5. Result (executed)

Commits: 21133938d move; 096b1e649 batch A; d720ec84b batch B; 826e5e689 batch C (ModelNestedBornIxTests ->
ModelNestedKKBornFoldTests, NestedGenericActiveRefinementTests -> ModelNestedCompilationTests); 0594d72d7 README links;
final docs commit (handoff, file map, perf).

- Files: 663 -> 586 (root 42, Nested 544); files < 150 lines: 321 -> 223 (Nested: 311 -> 213).
- Every commit: `make -j8` ok, `make -f Makefile.rocq -q real-all` = 0, check-build-coverage only the upstream
  RelevanceSketch line, PA10 byte-identical to design/r185/PA10.out.txt, glob streams of every new file equal to
  the concatenation of its sources' streams (0 mismatches over the whole tree).
- Text check af5ec37b0 -> final: modulo Require sentences, blank lines, separators and the MIT header line, every
  final file equals the concatenation of its sources; ModelNestedEnv.v, ModelNestedEnvTests.v,
  NestedEnvConsistency.v byte-identical.
- Perf (design/r211/perf.txt): from-scratch wall 919 s -> 880 s (-4.2%); sum of user times 3280 s -> 3021 s
  (-7.9%; files not touched by merges -1.0%); interleaved medians: ModelNestedEnv -0.3%, ModelNestedEnvTests +0.1%,
  ModelNestedBornCorrR -0.6%, ModelNestedBornNp +1.8%. Every merged file is faster than the sum of its sources
  (largest: NestedMvpMutualizeKVariantTests 28 s, ModelNestedLetterTests 25 s).
- Remaining small Nested files: multi-client leaves of the dependency graph (≈130, many used externally),
  functor units with qualified clients, and ~17 genuine dead-end leaves on distinct topics (listed in §3); merging
  them would need Module wrappers or would touch the protected set.

## Run 212 (2026-12-08): functor/module chains merged with inner `Module X. … End X.` wrappers

User approval (run 212 brief): merge the remaining small chains keeping their names through inner wrappers; move
`FreshNameInvariance.v` and `SupportedPositivityUp.v` into `theories/Nested/`. No statement, definition body or
proof script changes; only file location, concatenation, `Require`/`Import`/`Export` lines, project lists.

### R212.1 Inventory (at c299f49e0)
586 files (root 42, Nested 544); 213 Nested files under 150 lines. Of those: 58 are named from outside the theory
(design/r205 TyList driver, design/r185 TyList/exthead/head, tests-long `TypingAcceptanceDefs*`, tools) and keep
their names; 3 are Required by name by the protected files (`NestedMutual{Syntax,Declarations,Box}Tests`);
4 contain file-level `Local` constants (reachable only as `H.X.c` once wrapped). ~65 small files are functor
files (`Module X (Z : IZFU) …` at top level, clients use `X.X`/`Include X.X Z`, or `X.name`); the rest plain.
Client forms found: `From MetaRocq.SetModel Require Import|Export X…` (all but a few), `Module M := X.F(...)`,
`Include X.F Z`, `X.name`. Plain `Require X` (no Import) occurs only for `SupportedNestedSpec`,
`NestedMvpNorm`, `NestedMvpZeta`, `NestedMvpZetaTypingG`, `NestedMvpConv`, `NestedMvpConvD`, `NestedMvpCvLead`,
`NestedMvpCtorTyping`, `NestedCaptureCertificates`, `ModelGenericBlockRealization`: never absorbed (after
`Require H` without Import, `X.c` is not visible, only `H.X.c`).

### R212.2 Wrapper scheme (prototyped on ModelHeadCaptureSupport + ModelHeadTranslation → ModelGenericHeadCaptures)
- Host H keeps its own content unwrapped at file level (its kernames unchanged). Each absorbed X becomes
  `(* ---- run 212: merged from X.v ---- *)` / `Module X.` / X's text / `End X.`, in dependency order; a member that
  depends on H ("down" merge) is placed after H's text.
- `Require` inside a module is fragile (warning), so the libraries required by members are hoisted as plain
  `Require <fully qualified>.` lines at the top of H; inside the wrapper, X's former `Require Import|Export L…`
  sentence becomes `Import|Export <fully qualified L>…` at the same position (qualified names read from X.glob,
  so resolution is unchanged); sibling members become wrapper names (`Import Y.`); a reference to H itself is
  dropped (H's text precedes, already in scope).
- Clients: `Require Import … X …` → `Require Import … H …` + `Import X.` right after the sentence
  (`Export` for `Require Export`). Checked: `X.name`, `X.F`, `Include X.F Z`, `Module M := X.F(...)` keep working.
- Side effects: hints/instances/notations/`#[export]` items of X are activated by `Import X.` exactly where
  `Require Import X` activated them; `Local`/`#[local]` items and `Set`/`Local Open Scope` become module-local
  (they were file-local; the text after them is inside the same wrapper, so unchanged). Verified that
  `Set Default Goal Selector "!"` and `Import Lia` inside a wrapper do not leak past `End X.`.
- Kernames change `MetaRocq.SetModel.Nested.X.c` → `MetaRocq.SetModel.Nested.H.X.c`. (i) Print Assumptions of
  the 17 public theorems prints only axioms: byte-identical in the prototype. (ii) No test quotes a SetModel
  kername (`<% %>`/MPfile strings in tests are invented test names; one PCUIC kername) — none affected.
  (iii) Native extraction driver (design/r185 gen.py, design/r205): DFS paths go through functor instances
  (`TyList.F.FX…`), unchanged; externally named files are never absorbed, so no driver source edit. At the next
  re-extraction only the set of OCaml files changes: absorbed X becomes submodule `H.X` inside `H.ml`; delete the
  stale `ext/X.ml{,i}`.
- Check tool: glob comparison with wrapper renaming (old lib X path p → lib H path `X.p`; definitions inside a
  wrapper prefixed by `X.`; binder numbers ignored; wrapper `Import X.` refs ignored). Negative test: a wrong
  prefix is reported.

### R212.3 Grouping algorithm (tools archived in design/r212/)
Fixpoint over the contracted graph: (up) small unlocked X is absorbed by a client H of the same class
(test/theory) that every other client of X depends on (convex: no new edge, no cycle); when no up-move remains,
(down) X is absorbed by a dependency D of the same class with no other dependency of X depending on D (acyclic;
if D lies in the protected closure, D must already cover all deps of X, so protected files load no new
library). Limits: merged file ≤ 4000 lines, sum of source compile times ≤ 60 s. Locked: protected trio,
root files, externally named files, files named by the protected files, plain-Required files, file-level
`Local` constants, files ≥ 150 lines (may only host). Groups are applied flat (every member a sibling wrapper).
Expected: 128 files absorbed into 74 hosts; 586 → 458 files; small Nested 213 → 85.

Commits: 1 = move of the two generic files; then one verified commit per batch (T, N, B, P). Born-chain and
protected-closure batches are timed (3 interleaved rounds vs c299f49e0); any group regressing > 3% is reverted
and listed.

#### Batch T: tests (test-class hosts, no protected file involved) — 8 hosts, 26 absorbed

- `ModelNestedCompilationTests` (607) ← NestedSharedParametersTests (111)
- `ModelNestedLetterTests` (381) ← ModelNestedGxTests (92), ModelNestedAxTests (71)
- `ModelNestedOpeningTests` (407) ← ModelNestedRepeatedSpecializationTests (70)
- `ModelNestedRealizationTests` (661) ← ModelNestedPolynomialRealizationTests (107)
- `ModelNestedSourceTests` (291) ← ModelNestedParameterLetsTests (104)
- `NestedCapturePruningTests` (37) ← NestedCaptureMinimalityTests (50, down), NestedCaptureIndependenceTests (114, down), NestedMutualTypingTests (117), NestedMutualCheckingTests (115, down), NestedCopyCapturesTests (80, down), NestedOriginalConstructorRecordsTests (85, down)
- `NestedGenericHeadCapturesTests` (163) ← NestedUniformInstantiationTests (49), NestedGenericCopyCapturesTests (73, down), ModelCapturesTests (73, down), ModelNestedAbstractionTests (58, down), ModelNestedConstructorParameterLetsTests (137, down), NestedParameterViewsTests (124), NestedCompositionalOpeningTests (130), NestedPolynomialOpeningTests (142), NestedSourceExtractionTests (87, down), NestedEnvironmentCatalogTests (99, down), NestedFiniteTargetTests (88, down), NestedGenericLexicalCapturesTests (149), NestedNumberedCompilationTests (65, down)
- `NestedGenericMaterialCapturesTests` (364) ← ModelNestedProjectionCaptureTests (135, down)

#### Batch N: theory, outside the protected closure, not born chain — 26 hosts, 40 absorbed

- `ModelNestedBetaInst` (793) ← ModelNestedNokBeta (59)
- `ModelNestedComparisonRecursiveOpening` (183) ← ModelNestedComparisonGenericObservation (140)
- `ModelNestedConstrainedFibres` (164) ← ModelNestedObservationRecovery (47, down)
- `ModelNestedConstructorErasure` (242) ← ModelNestedSignature (134)
- `ModelNestedConstructorObservations` (322) ← ModelNestedObservedConstructors (92)
- `ModelNestedExpandedSource` (186) ← ModelNestedExpandedGuards (81)
- `ModelNestedJointCompilation` (213) ← NestedActiveCompilation (95)
- `ModelNestedJointPositivity` (246) ← NestedCatalogCompilation (129, down), ModelNestedCatalogCompilation (112, down)
- `ModelNestedLawfulSlices` (321) ← ModelNestedSupportedSlices (99), ModelNestedNonrecursiveFixedPoint (141, down)
- `ModelNestedObservationMonotonicity` (643) ← ModelNestedProjectionParameterLets (107, down)
- `ModelNestedSignatures` (195) ← ModelNestedObservedTransport (115), ModelNestedGuardedTransport (124)
- `ModelNestedTauNp` (3466) ← ModelNestedTauCapNpB (88, down)
- `ModelNestedTypedReconstruction` (316) ← ModelNestedObservedChildren (104, down)
- `ModelNestedUniformTelescope` (348) ← NestedUniformTelescope (47)
- `NestedConstructorRecords` (332) ← NestedSharedParameters (102, down)
- `NestedCopyCaptures` (422) ← NestedCapturedParameters (136, down), ModelCapturePruning (46, down), ModelCaptureContext (87, down), NestedCaptureOpening (108), ModelCopyCaptures (90, down), ModelGenericCopyCaptures (92, down), ModelHeadCaptureSupport (23), ModelHeadTranslation (119), ModelGenericHeadCaptures (99, down), ModelGenericLexicalCaptures (43, down), ModelNestedCapture (75, down)
- `NestedEnvironmentCatalog` (173) ← NestedCatalogShape (19, down)
- `NestedMvpArgSOpenZ10` (290) ← NestedMvpNonUniformCheck (83, down)
- `NestedMvpMutualizeK` (436) ← NestedMvpMutualizeKModel (90, down), NestedMvpMutualizeKScan (25, down)
- `NestedMvpNonUniformCheck2` (64) ← NestedMvpConvPTmpl (117)
- `NestedMvpNpIndSortsB` (71) ← NestedMvpNpIndSorts (84)
- `NestedMvpNpOnCtor` (254) ← NestedMvpNonUniformTyping (89)
- `NestedMvpRechainD` (51) ← ModelNestedRechain (80, down)
- `NestedMvpXOracleS` (162) ← NestedMvpXOracleSTyp (71, down)
- `NestedRigidSources` (428) ← NestedRigidCaptures (136, down)
- `NestedTypedGenericBlockChecking` (166) ← NestedTypedGenericEnvironment (126, down)

#### Batch B: born chain (outside the protected closure; measured specifically, revert on >3%) — 16 hosts, 22 absorbed

- `ModelNestedBornCert` (411) ← ModelNestedBornArgsAr (97), ModelNestedBornArgsArX (123), ModelNestedBornCertAr (102)
- `ModelNestedBornCorrR` (368) ← ModelNestedBornPk (77)
- `ModelNestedTauSourceG` (2225) ← ModelNestedBornPass (87)
- `NestedMvpBornArity` (196) ← NestedMvpBornCons (110), NestedMvpBornAll (115)
- `NestedMvpBornBodiesIx` (352) ← NestedMvpBornFinalStepNpIx (96, down)
- `NestedMvpBornBody` (504) ← ModelNestedBornInst (123, down)
- `NestedMvpBornBodyFinalU2` (87) ← NestedMvpBodySortsU2 (149)
- `NestedMvpBornChecks` (626) ← NestedMvpBornLeadX (77, down)
- `NestedMvpBornDenIn` (167) ← NestedMvpBornDen (100)
- `NestedMvpBornFinalStepU` (107) ← NestedMvpBornFinalStepU2 (118, down)
- `NestedMvpBornFinalStepU3` (104) ← NestedMvpBornBodiesFinalU3 (149)
- `NestedMvpBornIxW` (401) ← NestedMvpBornSortA (143, down), NestedMvpCapTSound (60, down)
- `NestedMvpBornMtB` (369) ← NestedMvpBornCtorB (131)
- `NestedMvpBornN14` (100) ← NestedMvpBornN13 (100)
- `NestedMvpBornN2Bridge` (117) ← NestedMvpBornBodyN2 (100), NestedMvpBodySortsN2 (107, down)
- `NestedMvpBornUp` (269) ← ModelNestedSyntax (59, down), ModelNestedBornUp (34, down)

#### Batch P: hosts inside the dependency closure of the protected files (perf gate: 3 interleaved rounds) — 24 hosts, 40 absorbed

- `ModelNestedFibres` (159) ← ModelNestedPathBound (146), ModelNestedObservedFamily (74, down)
- `ModelNestedFiniteAlgebra` (262) ← ModelNestedFiniteTarget (66)
- `ModelNestedIndexedRealization` (899) ← ModelNestedStep (65)
- `ModelNestedMutualRealization` (122) ← ModelNestedChecking (41)
- `ModelNestedPolynomialRealization` (418) ← ModelNestedFinitePair (100, down)
- `ModelNestedTypedReduction` (459) ← ModelNestedMarker (106), ModelNestedAbstraction (135, down), ModelNestedInstantiation (45, down)
- `ModelRealizedEnvironment` (351) ← ModelNestedMvpParsFit (122), ModelNestedNorm (50, down)
- `NestedCaptureMinimality` (179) ← NestedCaptureSupport (52), NestedCaptureNonrecursive (57, down)
- `NestedCapturePruning` (173) ← NestedCaptureInstantiation (40, down), NestedCaptureRenaming (133, down), NestedCaptureTyping (93, down), NestedHeadTranslation (109), NestedHeadTranslationRenaming (100), NestedHeadCaptureSupport (93, down)
- `NestedCaptureReduction` (225) ← NestedCaptureZeta (92, down)
- `NestedCompositionalOpening` (346) ← NestedCompositionalShape (98, down)
- `NestedExpansionNumbering` (443) ← NestedCaptureSourceScope (81, down)
- `NestedFixedPoint` (137) ← NestedFixedPointLocality (83, down), NestedFixedPointTransport (76, down), NestedObservationMutual (98, down), NestedGuardedObservation (116, down)
- `NestedGenericActiveRefinement` (162) ← NestedGenericNumbering (133, down), NestedRepeatedSpecialization (146, down)
- `NestedGenericCopyCaptures` (289) ← NestedCaptureBinders (94), NestedGenericCaptureInstance (115), NestedGenericOpeningOrigin (63, down)
- `NestedGenericHeadCaptures` (219) ← NestedLexicalHeadBindings (100, down)
- `NestedInductiveRenamingTyping` (1017) ← NestedInductiveRenamingCases (12)
- `NestedMvpBetaChain` (422) ← NestedMvpCapSort (81, down) — **SKIPPED** (see R212.4)
- `NestedMvpBetaX` (94) ← NestedMvpXOracleTyp (74)
- `NestedMvpCapT` (91) ← NestedMvpFixT (39, down)
- `NestedMvpIContainer` (1647) ← NestedMvpIContainerNpr (26, down)
- `NestedMvpLateG` (311) ← NestedMvpS2L (130, down)
- `NestedPolynomialOpening` (244) ← NestedParameterViewOpening (119)
- `NestedPositivityExpansion` (163) ← NestedFreshMarkers (64)

#### Left small files (by reason)

- extref (58): `ModelNestedBornArgs`, `ModelNestedBornCaps`, `ModelNestedBornGate`, `ModelNestedBornKbx`, `ModelNestedBornStep`, `ModelNestedBornWf`, `ModelNestedFieldOkG`, `ModelNestedKKBornFinal`, `NestedFixedPoint`, `NestedMutualTyping`, `NestedMvpBetaX`, `NestedMvpBodyCheckAr`, `NestedMvpBornArIx`, `NestedMvpBornArityFinal`, `NestedMvpBornArityN2`, `NestedMvpBornBodyFinal`, `NestedMvpBornBodyFinalU2`, `NestedMvpBornCopiesIx`, `NestedMvpBornFinalStepNp`, `NestedMvpBornFinalStepU`, `NestedMvpBornFinalStepU3`, `NestedMvpBornInstIx`, `NestedMvpBornKb`, `NestedMvpBornKey`, `NestedMvpBornLeadN2`, `NestedMvpBornLevelsSrc`, `NestedMvpBornN14`, `NestedMvpBornN15`, `NestedMvpBornN2Bridge`, `NestedMvpBornNuU`, `NestedMvpBornTwinsIx`, `NestedMvpBornTyckAll`, `NestedMvpBornValidN2`, `NestedMvpCapT`, `NestedMvpConvZT`, `NestedMvpCopyArity`, `NestedMvpEnvLevels`, `NestedMvpFixLeq`, `NestedMvpFixLeq2`, `NestedMvpFixN2`, `NestedMvpIndexed3`, `NestedMvpMutualizeKKept`, `NestedMvpMutualizeKWf`, `NestedMvpMutualizePos`, `NestedMvpNonUniformCheck2`, `NestedMvpNormGenCopy`, `NestedMvpNormGenS`, `NestedMvpNormGenUpA`, `NestedMvpNormGenWl`, `NestedMvpNpIndSortsB`, `NestedMvpOrcTab`, `NestedMvpOrigIxChecks2`, `NestedMvpRechain`, `NestedMvpRechainD`, `NestedMvpTyping`, `NestedMvpUeMono`, `NestedMvpZetaTypingG`, `NestedSourceCaptureKernelTests`
- no-dominating-host/limit (17): `ModelNested`, `ModelNestedJointPositivityTests`, `ModelNestedMutualRealization`, `ModelNestedPaths`, `ModelNestedSourceIndexGuard`, `NestedCapturePruningTests`, `NestedInductiveRenamingPrefix`, `NestedMvpArgsMt`, `NestedMvpBetaMt`, `NestedMvpBornFieldCk`, `NestedMvpCtxInst`, `NestedMvpLamX`, `NestedMvpNctConv`, `NestedParameterLetInstantiation`, `NestedRepeatedCheckingTests`, `NestedUniformInstantiation`, `SupportedNestedDec`
- named-by-protected (3): `NestedMutualBoxTests`, `NestedMutualDeclarationsTests`, `NestedMutualSyntaxTests`
- no-client (3): `ModelNestedFamilies`, `ModelNestedProjectionData`, `NestedMvpCopyZ`
- file-level Local (4): `ModelNestedBornChecksTests`, `ModelNestedBornTests`, `NestedMvpMutualizeKTests`, `NestedMvpMutualizeTests`

### R212.4 Result (executed)

Commits: 648d4b601 (move FreshNameInvariance.v, SupportedPositivityUp.v to theories/Nested; this plan),
fa3c72858 (batch T), bb1b93bdd (batch N), 33fb5bb46 (batch B; self wrapper imports written `H.X`),
d22f2bbf0 (batch P), then the docs/archives commit.

- Absorbed 127 files into 73 hosts (T 26/8, N 40/26, B 22/16, P 39/23). Files 586 → 459 (root 42 → 40,
  Nested 544 → 419). Under 150 lines: 223 → 85 (Nested 213 → 76, root 10 → 9). The count is lower than
  planned (85) because several small hosts grew above 150 lines.
- Skipped: `NestedMvpBetaChain` ← `NestedMvpCapSort`. `ModelNestedTauSource.v` (in the protected closure)
  writes `NestedMvpCapSort.mvp_cap_sort_cvb_sound` but never Requires `NestedMvpCapSort`; the library was
  loaded transitively, and a loaded library is reachable by its qualified name without any Import. A wrapper
  is not reachable that way: `H.X.name` only resolves once H is Imported. Fixing it needs a new
  `Import …NestedMvpBetaChain` in ModelNestedTauSource, which brings the whole host into scope, so the merge was
  dropped. `tools/qscan.py` (archived) now checks this case before every build. The only hits it still reports are
  references made from inside wrappers that import their host chain; those compile.
- Scheme lessons:
  1. After `Import …H.X`, the short name `X` denotes the functor `X.X`, so every generated Import uses the
     full path `MetaRocq.SetModel.Nested.H.X`.
  2. A file's references to its own wrappers must be written `H.X`, not the full path. With
     `rocq c … -o <scratch>/H.vo` the library dirpath differs, and full self-paths fail.
  3. Clients that use `X.name` need `Import H` before `Import H.X` (fixq).
- Kernames: `…Nested.X.name` becomes `…Nested.H.X.name`. No test, quote or hard-coded dirpath names an absorbed
  library. PA10 output is **byte-identical** to design/r185/PA10.out.txt after every commit, so there is no
  r212 copy. Functor instance paths in TyList (`TyList.F.…`) are unchanged.
- Verification after each commit: `make -q real-all` = 0; coverage reports only RelevanceSketch; globcmp2
  (wrapper-aware glob streams) 0 mismatches; textcheck (sources = concatenation, ignoring
  Require/Import/Export, wrappers, separators, blanks, MIT line) 0 mismatches; PA identical.
- Perf (design/r212/perf.txt):
  - From-scratch `make -j8` wall: 880 → 851 s. Sum of user times: 3021 → 2758 s.
  - Protected files, interleaved median: ModelNestedEnv -1.1%, ModelNestedEnvTests +1.1% (mean +1.6%).
  - Protected-closure compile sum: 1216 → 1120 s (-7.9%).
  - Born hosts are all faster: BornCorrR+Pk 10.4 → 6.6 s, BornCert 35 → 16 s, NestedMvpBornUp 12.3 → 5.8 s.
- Driver (design/r205): no source edit needed. Absorbed files are never named by exthead/TyList/gen.py/main.ml.
  At the next re-extraction, every absorbed module X becomes submodule H.X of H.ml. `ext.sh` never deletes
  files, so first remove the stale `$S/ty/ext/X.ml{,i}` for each absorbed X (the `[module X]` lines in
  design/r212/file-map.txt).
