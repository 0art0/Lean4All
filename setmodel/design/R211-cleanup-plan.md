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
