# Direct Lean export to Template import

This executable reads Lean 4's NDJSON export (format 3.1.0), builds a Template
environment, and runs the extracted Rocq4All environment checker. It does not
declare the input in ordinary Rocq, invoke `Lean Import`, or repair proof bodies
to satisfy Rocq's conversion. In particular, an original `rfl` proof using unit
eta reaches Rocq4All directly.

```text
Lean NDJSON → Template environment → extracted Rocq4All environment checker
```

## Build and run

The build uses the existing arena extraction; it does not rebuild the theories.
The defaults below match the current workspace. Override `METALEAN_PIPELINE`,
`ROCQ4ALL_EXTRACTION`, `ROCQ4ALL_DIRECT_BUILD`, and `ROCQ4ALL_SWITCH` to use other
locations or an opam switch other than `rocq-dev`.

```sh
bash tools/lean-template-import/build.sh
bash tools/lean-template-import/run.sh export.ndjson
METALEAN_CONVERSION=both bash tools/lean-template-import/run.sh export.ndjson
METALEAN_BISECT=1 bash tools/lean-template-import/run.sh export.ndjson
```

The runner defaults to the certified conversion view. `both` runs the direct
Template comparator too, reports disagreements, and uses the certified view's
verdict. `ROCQ4ALL_DIRECT_IMPORTER` selects an executable built elsewhere.
Exit codes are 0 for acceptance, 1 for rejection, and 2 for unsupported input or
translation failure. The environment is checked by the direct kernel checker
(`check_template_kernel_environment`), which needs every match to carry its
scrutinee's indices; the importer supplies them. `METALEAN_CHECKER=bounded`
selects the fuel-bounded elaborating checker instead, for which
`--fuel`/`METALEAN_FUEL` bounds annotation recovery depth. Translation has a
separate operation budget.

The local arena runner also supports `METALEAN_IMPORT=direct`; its default
remains the existing host importer path. For example, from the pipeline:

```sh
METALEAN_IMPORT=direct METALEAN_CONVERSION=both \
  lean-kernel-arena/checkers/metalean/run.sh input.ndjson
```

## What is constructed

* Definitions and axioms retain their exported types; definitions retain their
  bodies, with binder relevance reconstructed from their types.
* Names preserve component boundaries and distinguish numeric components from
  strings. Sparse DAG identifiers are supported.
* Lean `Prop` maps to SProp. Universe-polymorphic declarations are checked at
  abstract positive universes; referenced SProp specializations are generated
  and checked separately. This is specialization of the imported environment,
  not a representation of Lean's sort polymorphism inside Rocq4All.
* A single inductive's parameters, indices, constructor fields, sorts,
  elimination permissions, and record projections are reconstructed. Constructor
  parameters take the shared parameter context's names and types; where Lean's
  types differ (convertibly, e.g. `id Type` for `Type`), a certificate in
  `LeanDirectCtorParams` makes the checker verify the conversion.
* Recursors become Template eliminations, with a fixpoint for recursive
  families. Their exported computation rules supply branch bodies. The complete
  constructed definition must check at the exported recursor type. Recursors
  are definitions, never imported as axioms.
* Eta records use projections when interpreting their recursors; empty records
  need no projection. Indexed singleton propositions whose constructor indices
  permute their data fields can instantiate a branch directly from the indices.
  The checker verifies this definition at the original recursor type.
* Projections from ordinary proof structures become eliminations when primitive
  projections are unavailable. Lean's restriction on proof projections after a
  dependent data field is checked before that translation.
* Quotients use the existing importer's one-constructor wrapper and its `mk`,
  `lift`, and proof-valued `ind` interface. All four Type/SProp lift combinations
  are supported, including the nonuniform SProp translation that first obtains
  a proof-valued representative. Each primitive's exported type is checked
  against the canonical interface. Quotient representative projections are
  rejected in source terms; Template has no host `Private Inductive` marker.
  `Quot.sound` remains an axiom when the export declares it as an axiom; the
  wrapper does not prove it or generate an additional axiom for it.

Only the environment checker can produce acceptance. Translation and relevance
discovery are unverified OCaml code and can refuse inputs; this is not a proved
translation from Lean typing. The executable retains the pipeline's temporary
guard checker that always answers guarded. It adds no Rocq axioms or proof
assumptions. The kernel's ban on unfolding fixpoints over proofs is unchanged.

## Current coverage

This first implementation supports single inductives, ordinary and dependent
recursors, recursive data, records, unit eta, SProp elimination, quotients, and natural
literals up to 100000. Mutually defined inductives, nested inductive encodings,
and string literals are explicitly declined. Legacy text exports are not read.

Kernel restrictions still apply: reduction of recursive `Acc` over proofs is not changed here. Source
declarations with proof fields in Type can also be rejected by the current
constructor sort rule. The existing Rule K policy differs from Lean's.

## Tests

`tests/DirectImport.lean` is the source of the checked-in NDJSON fixture. It
covers an opaque unit inhabitant, empty unit eta, record eta, recursive data
reduction, proof elimination, and indexed SProp elimination with computation.
The test driver also mutates proof bodies, recursor types/rules, declaration
names, and universe parameters to check rejection.
`tests/QuotImport.lean` covers the four quotient lift specializations, their
computation rules, induction, and the exported soundness axiom. Its mutations
check primitive signatures, metadata, and the source elimination interface.

```sh
python3 tools/lean-template-import/tests/test_import.py \
  /home/rocq4lean/lean-arena-pipeline/direct-template-build/_build/default/importer/main.exe
```

Add `--tutorial PATH/TO/_build/tests/tutorial` to report the full arena tutorial
comparison. The three existing unit eta tests are `075_typeSingletonRecReduction`,
`108_unitEta1`, and `109_unitEta2`; all run on their original exports.

The full run agrees with Lean on **139/141** tutorial verdicts, with
zero disagreements between the two Rocq4All conversion backends. The differences
are the intentional `Acc` reduction rejection and the existing Rule K policy
difference. All six quotient tests
pass. In particular, `094_projProp6` is now rejected by the direct importer.

To regenerate the fixture with Lean 4.34.1 and lean4export 3.1.0:

```sh
cd tools/lean-template-import/tests
lean -o DirectImport.olean DirectImport.lean
LEAN_PATH=. lean4export DirectImport -- \
  emptyEta opaqueEta pairEta copyNext projectProof readIndexMk > DirectImport.ndjson
lean -o QuotImport.olean QuotImport.lean
LEAN_PATH=. lean4export QuotImport -- \
  liftTypeType liftTypeProp liftPropType liftPropProp liftTypeTypeMk liftPropTypeMk \
  indType indProp soundType soundProp > QuotImport.ndjson
```
