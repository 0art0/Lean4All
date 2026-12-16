# Direct Lean export to Template import

This executable reads Lean 4's NDJSON export (format 3.1.0), builds a Template
environment, and runs the extracted partial nested Rocq4All environment checker.
The backend accepts nested Template blocks without a universal termination
proof. Lean nested eliminators (`rec`, `rec_1`, ...) are translated together:
container helpers are placed inside the main recursive definition, recursive
containers use their own fixpoints, and record containers use projections.
This preserves the kernel restriction that a fixpoint recurses over one
inductive block. When emitting auxiliary definitions, recursive inductive helpers
precede record wrappers, and later helpers reuse already completed definitions.
This avoids introducing a forbidden fixpoint over an eta record such as `Array`
in the nightly `Lean.Elab.InfoTree.rec_4` container pattern. The single and mutual
variants, helper-order permutations and malformed controls are covered by
`tests/NestedRecordRecursors.lean` and `tests/test_nested_record_recursors.py`.
Temporary recursor signatures are never emitted as axioms.
`pipeline/fixtures/lean/NestedPipeline.ndjson`, exported with Lean 4.34.1 from
`tests/NestedPipeline.lean`, exercises Box, List, repeated nesting, indexed
containers and universe-polymorphic parameters. Its eight `rfl` computation
proofs are checked unchanged. General read-back of nested eliminators is not
yet covered by the admissible round-trip theorem; ordinary inputs retain that
theorem. A declined import remains distinct from positivity rejection.

```text
Lean NDJSON → Template environment → extracted Rocq4All environment checker
```

Primitive-projection types pass through the same staged term view as constructor
fields when their imported metadata does not already match the checked fields.
The exact projection validator still checks names, relevance, counts, record
flags and canonical types; the returned declaration stores the validated viewed
metadata. This handles higher-order eta expansion such as `H FreeM` becoming
`H (fun F A => FreeM F A)`, without accepting arbitrary replacement types.
`tests/EtaProjection.lean` and its Lean/raw Template exports reproduce this case;
the importer suite also checks malformed projection metadata remains rejected.

## CSLib corpus

The current corpus is the `cslib/` subtree of
[leanprover/downstream-lean4](https://github.com/leanprover/downstream-lean4),
pinned by `cslib-source.json`. It uses snapshot
`adace974e353c9a5b430b42827969b08a337a675` and
`leanprover/lean4:nightly-2026-11-17` (Lean 4.37.0 nightly). This snapshot has a
successful upstream CSLib CI build. The newer tip inspected on November 18,
`09d95794`, fails with a duplicate `Relation.reflTransGen_symmGen` declaration;
the selected snapshot needs no local CSLib source changes.

Keep its sibling dependency trees and tracked `.lake/package-overrides.json`
files together. The ordinary manifests name upstream releases; replacing the
overrides or reusing the previous Lean 4.34/mathlib artifacts mixes snapshots.
Historical corpus checkouts and benchmark exports remain frozen.

With Git, Python 3 and elan on `PATH`, prepare the matched sources and artifacts:

```sh
python3 tools/lean-template-import/prepare_cslib.py /path/to/downstream-lean4 --cache --build
```

`--storage /path/to/artifacts` places new build outputs there and defaults the
toolchain/cache locations there too, useful when the checkout filesystem has
little space. The script preserves existing build outputs and the tracked
dependency overrides. It validates CSLib with `lake build --wfail --iofail`,
builds the matched exporter library, and compiles a separate exporter copy with
irreducibility metadata. Its final JSON reports the corpus and exporter paths.

For example, using `--storage "$CSLIB_STORAGE"`, export a dependency closure:

```sh
export ELAN_HOME="$CSLIB_STORAGE/elan"
export LAKE_CACHE_DIR="$CSLIB_STORAGE/cache"
export LAKE_CONFIG="$CSLIB_DOWNSTREAM/.meta/lake-config.toml"
export LEAN_PATH="$CSLIB_STORAGE/rocq4all-exporter"
export LEAN_ABORT_ON_PANIC=1
cd "$CSLIB_DOWNSTREAM/cslib"
elan run leanprover/lean4:nightly-2026-11-17 lake env lean --run \
  "$CSLIB_STORAGE/rocq4all-exporter/Main.lean" Cslib -- Cslib.FinFun > FinFun.ndjson
```

Omit `-- Cslib.FinFun` to export the full imported `Cslib` environment.

On the shared workspace, `/home/rocq4lean/cslib-current` selects this corpus;
the checkout is `/home/rocq4lean/downstream-lean4` and artifact storage is
`/dev/shm/cslib-downstream`. `/home/rocq4lean/cslib-current.ndjson` selects the
fresh full export. Rerun preparation and export after temporary storage is cleared.

## Lean kernel reducibility hints

The importer retains `abbrev`, `regular h`, and `opaque` hints. Abbreviations
are tried before regular definitions; two different abbreviation heads expose
their bodies before speculative argument congruence. A shared demanded constant
head first gets a positive argument-congruence attempt, even for getters and
abbreviations. Failure retains the original unfolding fallback; neither a
matching name nor a negative argument result establishes conversion. Universe
instances are still compared by the original congruence checker.
`SameHeadCongruence.lean` covers a huge getter, dependent motive transport,
binder traversal, discarded arguments, raw replay and an invalid payload claim.
Regular definitions retain the source
height ordering (`h + 1` in the target, reserving zero for deferred unfolding).
Opaque hints and the independent irreducibility attribute defer speculative
unfolding. All original bodies and the reference-comparison fallback remain.

Checked raw environments carry optional `abbrev` and `height` metadata, so
raw replay preserves this policy. Lean source normalization/read-back retains
its existing semantic convention of erasing scheduling attributes; it does
not promise the same scheduling metadata. Scheduling is never evidence of
a typing or conversion result.

`pipeline/test_lean_hints.py` checks a genuine nightly alias/large-recursion
closure, source metadata, both readers, exact raw replay, and forged-body
rejection. The kernel-checked `TemplateDeltaHintsTests.v` covers priority,
symmetric ordering, regular heights and the zero-height guard.

## Lean irreducibility attributes

Lean's `@[irreducible]` attribute is separate from the kernel `hints` field.
To preserve it, create a patched copy of lean4export's `Export.lean` with
`python3 patch_lean4export_reducibility.py INPUT_EXPORT_LEAN OUTPUT_EXPORT_LEAN`
and rebuild the exporter from that copy. The patch is tested with Lean 4.34.0
and nightly-2026-11-17.
It adds `"irreducible":true|false` to definition records without changing
kernel hints. Existing exports omit the optional field and default to false.
The Rocq printer omits the field when false.

The importer retains the attribute as `xc_irreducible` and assigns these
constants delta height zero, deferring speculative unfolding. Lean `opaque`
declarations receive the same scheduling preference. Their actual bodies
remain in the imported environment and are still checked. Speculative argument
comparisons abort before a WHNF request unfolds a height-zero definition.
The whole probe declines, allowing lazy delta to choose its next unfolding;
abbreviation priority and regular heights order the remaining candidates. An unsuccessful probe never decides
the final verdict. The retained reference comparator can unfold the definition
if required; the attribute cannot authorize a conversion.
Raw Rocq exports preserve both advisory fields. Canonical Lean
read-back comparison ignores the attribute, as it does kernel hints.

## Build and run

The importer is part of the extracted pipeline, `pipeline/checker.exe`: the
Lean reader (`export/theories/LeanFormat.v`) and the translation
(`export/theories/LeanQuotient.v`, `LeanTranslate.v`) are Rocq code,
extracted together with the checker.  It replaces the OCaml importer that
used to live here (`lean_export.ml`, `direct_template.ml`, `template_util.ml`,
`quotient_template.ml`, `main.ml`, with `yojson`; see "The old OCaml
importer" below).  Build the theories first (`make` at the top level), then:

```sh
bash tools/lean-template-import/build.sh          # make -C pipeline checker.exe
bash tools/lean-template-import/run.sh export.ndjson
ROCQ4ALL_BISECT=1 bash tools/lean-template-import/run.sh export.ndjson
pipeline/checker.exe [--sprop|--prop] [--rocq|--lean] [--bisect] [--explain] [--back FILE] [--reprint] INPUT [OUTPUT]
```

`ROCQ4ALL_SWITCH` selects an opam switch for the build, `ROCQ4ALL_CHECKER`
another executable for `run.sh`.  The checker reads both dialects of the
lean4export 3.1 NDJSON format and detects which one from the meta line: a
Lean export, or the `rocq4all` dialect that the checker itself prints
(`export/FORMAT.md`).  `--lean` or `--rocq` insists on one; a file of the
other dialect is then `DECLINED`.  `--sprop` (the default) checks with
SProp and no Prop, which is what Lean exports need (Lean `Prop` is SProp);
`--prop` checks with Prop and no SProp.  On acceptance the checked
environment is written to OUTPUT, if given, in the `rocq4all` dialect; it
can be checked again (`--rocq`) and prints to the same bytes.
`--reprint` prints INPUT back in its own dialect without checking it
(lean4export's files come back byte for byte).  `--bisect` reports, after
a rejection by the checker, the first declaration whose prefix is rejected.
The verdict is the checker's, in both dialects.  That the checked
environment, read back, is the input up to the normal form ("What is
proven") is proved for an admissible input: for a Lean export, constants,
inductive types with their recursors and quotients, projections in
constants only, which every Lean export of the tests is except the
fixtures that witness the exclusions (`export/FORMAT.md` section 15).  After `ACCEPT` the shell reports on stderr whether a Lean
export is admissible, and whether a `rocq4all` file is plain or
admissible.  `--explain`, after `ACCEPT` of a Lean export, compares the
read-back with the normal form of the input and reports that they agree
(`agrees:`) or the first declaration that differs (also a declaration
that does not read back, or an input without a normal form); it is
diagnostics and does not change the verdict.  `--back FILE` writes, after
`ACCEPT`, the back-translation to FILE, in the dialect of the input: for a
Lean export a lean4export 3.1 file (lean4export's own reader parses it),
which the checker accepts again and whose own `--back` is the same file.

The executable uses compact byte-string slices backed by a private,
memory-mapped input snapshot (`pipeline/byte_string.ml`). The shell copies
INPUT in 64 KiB chunks into an unlinked temporary file, so it needs temporary
disk space equal to the input size. The snapshot keeps checking, read-back
validation and diagnostics consistent even if INPUT changes or OUTPUT names
the same file. It avoids both a whole-input OCaml string and a linked heap
node for every input byte. The extraction representation and file I/O remain
part of the trusted shell.

For Lean checking, `export/theories/LeanStream.v` fuses the existing JSON
parser, record decoder, reference validation and resolver, consuming records
without retaining the intermediate `list lline`. The parser's multiline-JSON
and whitespace behavior is preserved. A resolution rejection or refusal is
remembered while the remaining syntax/references are checked, so a later
parse error still takes precedence. `import_env_stream_spec` proves equality
with the batch importer for every input; `Driver.streamed_main_equiv`
proves equality of the complete checker outcome. Kernel checking and
round-trip validation are unchanged.

Resolved expression DAGs, declaration environments and reference-ID sets still
consume memory. Read-back validation, `--reprint`, and diagnostics can still
construct parsed files; the change does not bound the memory needed by those
phases. `make -C pipeline test` includes compact-runtime tests and differential
checks against the retained batch entry point, including errors after a
refusal, multiline JSON, and exact output/diagnostic equality.

CSLib memory regression (2026-10-27): the arena export of CSLib
`990e65a685bed413f43b139db900a36ad5322a10`, Lean 4.34.0, contains
2,422,584,798 bytes and 42,689,984 lines. Under the same 24 GiB address-space
limit, the original `468296f5c` executable aborted after 48 seconds with
23.2 GiB peak RSS. The compact incremental reader completed the scan in
6 minutes 41 seconds with 3.65 GiB peak RSS, returning `DECLINED` for nested
inductives. `Lean.Syntax` is the first unsupported nested inductive in the
export. This historical measurement predates nested-eliminator support; the current
mutual-import result and remaining limits are described below. The scan
continued after the refusal to preserve later parse-error precedence. Reproduce the resource limit with:

```sh
(ulimit -s unlimited; ulimit -v 25165824
 /usr/bin/time -v pipeline/checker.exe --lean cslib.ndjson)
```

### String literals

Lean `strVal` terms reuse MetaRocq's existing `PrimString.string` payload; no
new literal datatype, primitive registration or extraction override is added.
The bridge checks canonical UTF-8 and Unicode scalar validity, detects primitive
capacity truncation, and elaborates through the imported `Char.ofNatAux` and
`String.ofList` interface. These dependencies are included by `lean4export`.

Each literal carries a local dependent identity certificate comparing its actual
byte representation with the primitive payload through `List Nat`. Unicode
scalars and their bounds are emitted as ordinary checked constants; expected
bytes use compact natural literals behind ordinary list definitions of at most
sixteen cells each. The certificate refers to the root definition instead of
repeating the full expected list in its dependent type. Every block retains its
body and is checked by the public kernel; changing a block's payload must still
fail the original byte certificate. Character lists keep their original
representation. This is a conservative bridge optimization, not a new primitive
Lean string type or a typing shortcut. Checked open projection equations reuse
verified remainder arithmetic. The certificate uses actual wrapper projections
and no imported equality or string-operation oracle.
Consequently changing an implementation while retaining a familiar helper name
cannot change literal bytes silently. The public kernel checks the certificate;
the result remains an ordinary Lean `String`, so existing primitive-free export
and model contracts are retained. SProp validity evidence remains opaque.

A proved positive conversion shortcut can compare the resulting byte-list
views through native `PrimString.compare`. Its reader observes original WHNF
steps through the existing arithmetic-aware backend, preserves constructor and
universe identities, and collects byte values
only from those observed constructors. Native packing is checked by exact
readback; positive payload equality implies the same observed constructor data
and hence ordinary conversion. Unknown data, mismatches and unsupported shapes
retain the existing comparator. No equality is authorized by a generated name.
The initial scheduling policy attempts this on syntactically observed ASCII
expected blocks only: multibyte payloads retain ordinary conversion because
forcing their logical encoding can be slower. These are optional recognition
bounds, not a termination assumption or a new Lean-string primitive. Original
UTF-8 checks, interface definitions and byte certificates remain mandatory.


`LeanStringPrimitive.decode_correct` and `source_decode_exact` prove scalar
validity and exact byte re-encoding. `LeanStringNorm` derives string-freedom from
successful ordinary canonicalization; `LeanImport.import_ordinary` preserves
the existing ordinary admissible round-trip fragment. General Lean string-literal
read-back is still outside that fragment.

Certified Boolean head execution avoids normalizing closed encoder guards by
unary recursion. Encoder additions through applied `HAdd.hAdd` dictionaries use
cast-aware function inference, followed by the same frozen open addition
equations as other arithmetic registrations. Numerical hints still require
independent typing and equation checks. The default suite covers mixed
three/four-byte UTF-8, scalar boundaries through U+10FFFF, actual imported
constructor and byte equations, malformed encodings and forged helpers. Every
accepted test environment is rechecked through the raw kernel input path.
The mixed constructor equation uses actual `Char.ofNatAux` values with checked
validity proofs. `StringCharacterStress` also checks the original ordinary
character literals through `Char.ofNat`. Its scalar candidates are independently
typed and compared with the actual function using an earlier Boolean-only
executor, which cannot call the character evaluator being certified. Generic
evaluator contracts compose this checker with the existing arithmetic laws.
`CharOfNatBoundaries` covers surrogate rejection, the largest scalar, values
outside Unicode, and a `2^128` invalid input; forged functions are checked
against their actual behavior.

Nightly Lean exports with record-shaped `Decidable` use a separately proposed
frame. It preserves the actual Boolean field and derives only its reflected
proof by cases, without requiring an exported `instDecidableEqBool`. Older
two-constructor declarations retain the existing frame. Declaration shape only
selects syntax: the actual frame type, both branches, worker step and entry
function equations still have to pass the reference validators. This avoids
recursive div/mod fallback when constructing three-byte UTF-8 literals such as
`≤`. `NightlyStringLiteral.ndjson` is the unchanged minimal nightly dependency
closure; no extra helper is injected. The nightly regression also checks real
division/remainder claims, forged but well-typed division and raw replay.

Named byte projections finish structural record reductions before proposing
an open modulo equation, which is independently checked by the reference
checker. Transparent source aliases retain their actual cached string bodies
through the importer's existing symbol map, keeping execution selection visible
without rescanning the growing kernel environment. This requires an empty
universe instance and a closed context, including Lean's empty polymorphic
contexts.

Selected head execution retains argument-only congruence before falling back
to head reduction. `StringRouting` checks a shared function whose body recurses
over `2^128`, including conversion under a binder and ordinary reduction when
its arguments differ. Unequal whole-String equations are default negative
controls. Exposed constructor projections reduce before a typed arithmetic
probe, avoiding needless inference of dependent record proof fields and their
large bounds. Byte-sized bounds retain certified modulo proposals before
projection reduction, so unequal UTF-8 bytes do not expand those computations.
Bound hints only select execution; typing and open equations still validate
the actual expressions. Successors of worker expressions use an independently checked
open equation with actual `Nat.add`, preserving the added one in Boolean
comparison operands. Existing worker-backed Boolean execution remains active.

`LCNFStringClosure.ndjson` is an unmodified Lean 4.34.0 export of
`Lean.Compiler.LCNF.Basic`, selecting `Alt.rec`, `FunDecl.rec`, `Cases.rec` and
`Code.rec` in that namespace. It combines the actual four-family/two-auxiliary
nested mutual block with the parser/name strings that previously blocked import.
Its SHA256 is `ecf4d25d29a3b3a9b5f583f3e53121f525d3c8f79198a8678f8bd16a8a9e0166`.
The isolated production checker accepts it in about 69 seconds; the regression
also checks the resulting raw environment. This does not establish acceptance
of the full CSLib umbrella export.

### Mutual inductive input

The public `--lean` importer accepts supported Lean mutual blocks, including
CSLib's generated `EvalExpr.below` / `below_1` pair. It validates family and
constructor inventories, shared parameters/universes, recursor motives, minors
and rules; then emits a native Template mutual block and simultaneous native
recursor definitions. Member lookup uses the actual family index. Every emitted
declaration passes the same public kernel checker; recursor signatures are never
left as axioms.

The fused reader resolves mutual registries without retaining all parsed records,
and is proved equal to batch import, including syntax/reference error precedence.
Inputs successfully resolved by the ordinary importer select the original
translator, preserving its existing conditional round-trip guarantees. General
source-translation and Lean read-back correctness for mutual blocks remain outside
that proved fragment; `--explain`/`--back` therefore do not claim a mutual Lean
round trip. Unsafe members, incompatible shared layouts and malformed inventories
are rejected or declined. Container-style nesting across mutual families is
supported: auxiliary recursors are validated against the actual container
declarations and closed inside the primary mutual fixpoint, preserving the
kernel’s same-block restriction on recursive arguments.

`test_mutual_import.py` exercises two/three-member and polymorphic blocks,
nonrecursive metadata, nested polymorphic Array/List families, the original
CSLib closure, open recursor equations, malformed inputs and public
raw-environment replay. `pipeline/test_streaming.py`
compares batch and fused verdicts, diagnostics and output on those fixtures and
late parse/reference failures.

The `MutualBelow.ndjson` fixture is the unmodified dependency closure of
`Cslib.Mech.FunCallEval.EvalExpr.below` from CSLib
`990e65a685bed413f43b139db900a36ad5322a10`, Lean 4.34.0 (SHA256
`8236df30bdd7b5c5a9901077323297ce037a08b5a52bde66bf8dc0525544e1eb`).
It passes normal import/checking and raw replay. The resolver also accepts the
four-family nested `Lean.Compiler.LCNF` block with its two container auxiliaries.
Its dependency closure reaches the separate unsupported string-literal case,
so this does not establish full CSLib acceptance. `NestedMutual.lean` supplies
an independently exported example with five motives, three container auxiliaries,
and open computation equations checked by both Lean and the public checker.

Verdicts (stdout) and exit codes:

| exit | verdict | meaning |
|---|---|---|
| 0 | `ACCEPT` | the checker accepts the imported environment |
| 1 | `REJECT` | the checker rejects it, or the translation finds the export ill-formed (`rejected: ...` on stderr) |
| 2 | `DECLINED` | unsupported input (`declined: ...` on stderr: unsupported shared layouts, nested universe telescopes or primitive-string capacity, ...), a file of the other dialect under `--rocq`/`--lean`, an unreadable file, an exhausted stack or memory |
| 2 | `PARSE ERROR` | the file parses in neither dialect |
| 3 | usage | a bad command line |

Only the word `ACCEPT` on stdout means that the file was accepted; scripts
must test for it rather than for exit code 0 alone.  `--reprint` exits 0
without checking anything.

The environment is checked by the nested kernel checker
(`run_template_nested_kernel_environment`), which needs every match to carry its
scrutinee's indices; the translation supplies them.  The guard checkers are
parameters of the checker. The extracted and fast executables both select
`lean_template_guard` on Lean input, including automatically detected exports.
They check structural descent and the usual fixpoint restrictions, and reject
cofixpoints. The Rocq self-check path retains the shape-only guard.
The checker and the translation have no step budget and run until they
finish.  A run that does not terminate gives no verdict; the test drivers wrap every run in a timeout
(`R4A_TIMEOUT` seconds, 300 by default) and count a timeout as a failure.
Natural literals retain binary payloads through translation, inference and
readback. They do not allocate successor chains. `run.sh` and the test drivers
still raise the stack limit for independently deep source expressions.

The arena runner's `ROCQ4ALL_IMPORT=direct` path called the old executable;
point it at `run.sh` (same arguments, same exit codes).

### Incremental Lean checking

`pipeline/checker.exe --incremental --lean INPUT OUTPUT` is an opt-in pipeline
that parses/resolves records, translates completed source declarations, and checks
newly emitted declarations against an in-memory checked prefix. It reuses the
existing per-declaration kernel checker. Temporary translator signatures never
enter the checked prefix. Mutual/nested blocks are translation transactions;
quotient output waits for its complete registrations. Forward dependencies are
buffered and retried as declarations arrive. Registration changes invalidate the
cached checker observation and recheck the accumulated prefix.

The parser retains the global ID tables because later records can reuse them.
Remembered import/check failures do not stop record validation: on completed
runs, later malformed syntax/references still take priority. Acceptance is only
reported at EOF. Expensive checking can delay reaching a later malformed record.
`--bisect`, `--explain`, `--back`, and `--reprint` are excluded in this mode; use
the ordinary path for those diagnostics.

`incremental_kernel_reference` proves the cached environment has an actual
execution of the unchanged environment checker. `incremental_lean_main_checked`
therefore gives the existing well-formed Source-environment guarantee under the
same kernel certificate. The reader preserves the existing resolution result.
This does not yet prove equality of the incremental and batch translation order
or extend Lean source read-back correctness to the new importer; the ordinary
entry point and its existing round-trip theorem remain unchanged.

Run `make -C pipeline incremental-test` for crafted verdict/error-priority cases,
reversed forward references, genuine mutual/nested/string/sparse fixtures, and
ordinary raw replay of accepted outputs. Incremental processing removes the wait
for whole-library parsing/translation before checking begins; it does not by
itself accelerate individual proofs or eliminate the retained ID tables.

## What is constructed

* Definitions and axioms retain their exported types; definitions retain their
  bodies, with binder relevance reconstructed from their types.
* Names preserve component boundaries and distinguish numeric components from
  strings. Sparse DAG identifiers are supported. The declaration of a Lean
  name `n` at the sort mask `m` (bit `i` set when the `i`-th universe
  parameter is specialized to SProp, see below) is named, in the output, with the label
  `render_name n @ m` (`render_name n` is the compact JSON array of the
  components, e.g. `["Nat","succ"]@0`) in the module `LeanDirect`, recursors
  in the module `LeanDirect.Rec` (`LeanQuotient.kn`, `kn_rec`), so that a
  recursor is recognisable by its name.
* Lean `Prop` maps to SProp. Universe-polymorphic declarations are checked at
  abstract positive universes; referenced SProp specializations are generated
  and checked separately. This is specialization of the imported environment,
  not a representation of Lean's sort polymorphism inside Rocq4All. Universe
  parameter lists have no fixed size cap. Specialization masks use arbitrary-
  precision integers, and only referenced masks are generated. The same policy
  applies to ordinary/mutual translation, normalization and read-back; duplicate
  parameters, unbound levels and instance-arity mismatches remain invalid.
  `pipeline/test_universe_parameters.py` covers 13/65/128-parameter declarations,
  masks above 64 bits, raw replay, read-back fixpoints and malformed instances,
  plus the genuine `ManyUniverses.lean` mutual recursor closure.
* A single inductive's parameters, indices, constructor fields, sorts,
  elimination permissions, and record projections are reconstructed. Constructor
  parameters take the shared parameter context's names and types; where Lean's
  types differ (convertibly, e.g. `id Type` for `Type`), a certificate in
  `LeanDirectCtorParams` makes the checker verify the conversion. Record
  projection types follow Rocq's convention: they live under the parameters
  and the record, with earlier fields as its projections.
* Recursors become Template eliminations, with a fixpoint for recursive
  families. Their exported computation rules supply branch bodies. The complete
  constructed definition must check at the exported recursor type. Recursors
  are definitions, never imported as axioms. Every match the importer builds
  (for recursors, projection fallbacks and quotients) carries its scrutinee's
  indices.
* Eta records use projections when interpreting their recursors; empty records
  need no projection. Indexed singleton propositions whose constructor indices
  permute their data fields can instantiate a branch directly from the indices.
  The checker verifies this definition at the original recursor type.
* Projections from ordinary proof structures become eliminations when primitive
  projections are unavailable. Lean's restriction on proof projections after a
  dependent data field is checked before that translation.
* Quotients are the kernel's quotient declarations (TO_REVIEW 1.10). Lean's
  `quotInfo` declarations `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`, at
  the sort mask 0 (every universe parameter a `Type`), become constants
  without a body (`ConstantDecl`, `cst_body = None`) with `cst_quot = Some
  QuotType | QuotMk | QuotLift | QuotInd`, the universe parameters Lean
  declares (one, two for `Quot.lift`) without constraints, and the type
  `LeanQuotient.quot_prim_type`, the Template rendering of the kernel's
  schema `quot_type` (the checker compares the declared type syntactically
  with `trans (quot_type ...)`; `TemplateExportPipelineTests` checks that
  the rendering is that translation). Lean's `Prop` is `sSProp` in the
  schema, as everywhere in this importer (`--sprop`). The relevance is that
  of the schema's sort (`Relevant`, `Irrelevant` for `Quot.ind`). The
  environment's retroknowledge names them: `retro_quot := Some Quot`,
  `retro_quot_mk := Some Quot.mk` and `retro_eq := Some Eq` (the kernel
  names `LeanDirect.Quot@0`, `LeanDirect.Quot.mk@0`, `LeanDirect.Eq@0`),
  when these declarations are present; `Eq` at mask 0 is translated without
  the usual `type1 <= u` constraint, since the kernel's `quot_eq_shape`
  wants `Eq` at one level with no constraint. Each primitive's exported
  type is still checked against the canonical one through a certificate
  constant (`LeanDirectQuotSignatures`) whose type is the exported type and
  whose body is the primitive; the checker verifies it by conversion. The
  reductions of `Quot.lift` and `Quot.ind` on `Quot.mk` are the kernel's
  `conv_quot_lift` and `conv_quot_ind`.
* The specialisations of the primitives at a sort mask with the quotiented
  type in `SProp` (`Quot@1`, `Quot.mk@1`, `Quot.lift@1`, `Quot.lift@3`,
  `Quot.ind@1`) are definitions (`LeanQuotient.quot_sprop_def`): the
  quotient of a proposition is the proposition itself (`Quot α r := α`,
  `Quot.mk α r a := a`, `Quot.lift ... f h q := f q`, `Quot.ind ... mk q :=
  mk q`), which the kernel's proof irrelevance makes definitionally the
  quotient. `Quot.lift@2` (`α : Type`, `β : SProp`) is `Quot.ind@0` at the
  constant motive. Each specialisation also has its certificate.
* `Quot.sound` is an ordinary axiom: the quotients are the kernel's
  primitives, which have no representative projection, and the set model
  admits it (`setmodel/theories/ConsistencySpec.v`, `quot_sound_type`).

Only the environment checker can produce acceptance. Translation and relevance
discovery are unverified (Rocq code ported from the old OCaml importer, with no
theorem) and can refuse inputs; this is not a proved translation from Lean
typing. The kernel's ban on unfolding fixpoints over proofs is unchanged.

## What is proven

The format theorems (`export/theories`) are closed up to the axioms of Rocq's
primitive integers, floats and strings. The pipeline theorems rely on
exactly the axioms of the checker's `run_template_nested_kernel_environment_sound`:
these and `proof_irrelevance`. Like it, they take the guard checkers as
parameters and the checker's certificate as a hypothesis (checker flags
with the given `sprop`, the correctness of the PCUIC guard, the coincidence
of the Template guard with it (`TemplateGuardCoincide`, for fixpoints and cofixpoints), its fixpoint
obligation soundness (`TemplateGuardObligations`), and `direct_kernel_assumptions`: `DeepTypeCtorInjStatement`,
`DeepNormalizationIn` and `DeclarativeComparisonInjectivity` of every
well-formed environment). `export/FORMAT.md` (section 13) lists the format
theorems in full.

* JSON (`ExportJson`): `parse_print_json j rest`,
  `parse_json (print_json j rest) = Some (j, rest)` when `rest` is empty or
  starts with whitespace, and `parse_print_lines js`,
  `parse_lines (print_lines js) = Some js`.
* Terms (`ExportJsonTerm`): `parse_print_term_file t`,
  `exportable t = true -> parse_term_file (print_term_file t) = Some t`.
* Environments of the `rocq4all` dialect (`ExportJsonEnv`):
  `parse_print_env_canon Σ`,
  `exportable_env Σ = true -> parse_env (print_env Σ) = Some (canon_env Σ)`,
  where `canon_env` rebuilds the universe sets from their elements; hence
  `parse_print_env Σ`, the same up to `env_equiv` (equal declarations and
  retroknowledge, universe sets and constraint sets equal as sets). Conversely
  `parse_env_exportable s Σ`, `parse_env s = Some Σ -> exportable_env Σ = true`.
* Lean exports (`LeanFormat`): `parse_print_lean f`,
  `lean_wf f = true -> parse_lean (print_lean f) = Some f`, and
  `parse_lean_wf s f`, `parse_lean s = Some f -> lean_wf f = true`.
* The unified entry (`ImportUnified`): `import_env s` detects the dialect from
  the meta line and no file parses in both (`dialects_disjoint`).
  `import_env_rocq`: `parse_env s = Some Σ -> import_env s ↦ ImportOk Σ`;
  `import_env_lean`: `parse_lean s = Some f -> import_env s ≈ import_lean f`;
  `import_env_parse_error` and its converse `import_env_parse_error_inv`: a
  file imports to `ImportParseError` exactly when neither parser accepts it;
  `import_env_print`:
  `exportable_env Σ = true -> import_env (print_env Σ) ↦ ImportOk (canon_env Σ)`.
* Dialect specifications (`export/theories/DialectSpec.v`): a dialect states
  what its normal form identifies (`equiv_d`, with `norm_kernel_d`:
  `norm_d f = norm_d f' <-> equiv_d f f'`) and what its read-back does not
  tell apart (`back_equiv_d`, with `back_inj_d`). `back_agrees_d`, the
  comparison the tests compute on fixtures, decides (R2) (`back_agrees_d_spec`);
  two environments that agree with one input are `back_equiv_d`
  (`back_agrees_d_inj`). For
  `rocq4all` both relations are `TemplateErase.env_erased` (below); for Lean,
  `back_equiv_d` is `lean_back_equiv` (`lean_back_inj` and `lean_back_cover`,
  below) and `equiv_d` is `LeanEquiv.lean_equiv`, proved to be the kernel of
  `norm_lean` (below). The laws make these relations
  the place to read what acceptance means; they do not by themselves exclude
  a trivial instance, the stated relations do.
* The partial pipeline (`safechecker/theories/pipeline/TemplateNestedExportPipeline.v`):
  `run_unified_main_sound`, under the kernel certificate: if
  `run_unified_main sprop s ↦ CheckAccepted out`, then
  `import_env s ↦ ImportOk raw`, the checker returns an environment `Σt`
  (`run_template_nested_kernel_environment sprop raw ↦ Some Σt`), and
  `exported_check s Σt out` holds: there are checker flags `cf` and a PCUIC
  environment `Σ` with `wf Σ` and `trans_global_env Σ = Some Σt` (the
  conclusion of the checker's `run_template_nested_kernel_environment_sound`);
  `Σt` is exportable; `out = print_env Σt`, and `out` is of the `rocq4all`
  dialect, imports back to `canon_env Σt`, which is `env_equiv` to `Σt`, and
  reprints to itself. Acceptance depends on the checker alone
  (`run_unified_main_accepted`). The checker's soundness theorem does not
  relate `Σt` to `raw`; `run_template_nested_kernel_environment_view`
  (`safechecker/theories/environment-checker/TemplateNestedKernel.v`, section `TemplateNestedKernelView`) does, for either dialect:
  `Σt = kernel_env_view raw`, a function of the input computed without
  checking. It keeps the universes, the retroknowledge and the names and
  order of the declarations, copies what the checker does not elaborate
  (universes, relevances, sorts, `ind_kelim`, `ind_projs`, names and
  counts), and replaces every term by the checker's view of it: casts
  removed, bare and under-applied inductive types and constructors
  eta-expanded; arities rebuilt from the viewed parameters and indices
  (the checker requires the input's arity to be their products);
  constructor fields viewed with the references to their own block named
  and abstracted back. `run_unified_roundtrip` states the round trip for both
  dialects in one shape; its clauses (R1) to (R4), the admissibility
  hypotheses `rocq_admissible` and `lean_admissible`, and the fixtures of
  `pipeline/fixtures/lean/crafted` that witness the exclusions are in
  `export/FORMAT.md` section 15. An accepted input that is not admissible
  has (R1) only.

  `rocq_admissible f` is `ctors_plain f`: the view leaves every
  constructor unchanged. `types_plain f` (the view leaves every type
  unchanged, that is, no cast and no bare or under-applied inductive or
  constructor in the types of constants, parameters, indices, arities and
  constructors, and constructors refer to their block by its variable)
  implies it, and then every declaration of `f` is in `Σt` with the same
  type, universes and relevance (a constant) or as the same block, whole
  (an inductive) (`rocq_decls_verbatim`): names and types are verbatim,
  and only the bodies of constants are viewed. On every input, `f` and
  `Σt` are `env_erased` once every constructor names its own block
  (`kernel_name_env`, `rocq_named_erased`). Both properties are computed
  from `f` alone, and the executable reports them on acceptance (stderr,
  not a verdict). An input that is not admissible names its own block in
  a constructor (`pipeline/tests/named_block`). This is the remaining
  artefact of the normal forms: the view abstracts the block to its
  variable and `norm_template` does not name it back, unlike the Lean
  read-back of constructor types.

  The two equivalences of (R4) are the kernels of the normal forms.
  `env_erased` (`export/theories/TemplateErase.v`) is the kernel of
  `norm_template` (`export/theories/TemplateContract.v`), which removes
  casts, erases the `pinvert` annotation of matches, contracts
  eta-expanded inductive and constructor heads (`fun x1 .. xn => I x1 ..
  xn` becomes `I`) and takes the canonical form of the universe sets:
  `norm_template_erased`, `norm_template Σ = norm_template Σ'` exactly
  when `env_erased Σ Σ'`, which compares the universe sets as sets and the
  declarations field by field, with terms up to `erased`, the reflexive,
  transitive and congruence closure of cast removal, application
  flattening and the eta-contraction of inductive and constructor heads
  over a telescope, with `pinvert` not compared. So what a reader cannot
  rely on, in an input that is not plain, is what the erasure drops: the
  type of a cast (checked by the checker, but not in `Σt`) and the binder
  names and types of an eta-expanded head; in constant bodies, also in a
  plain input. `lean_equiv` (`export/theories/LeanEquiv.v`) is the kernel
  of `norm_lean`: `norm_lean_equiv`, `norm_lean f = norm_lean f'` exactly
  when `lean_equiv f f'`, that is, both have no normal form, or their
  declarations match one to one, with names that render alike, universe
  parameters that render alike, levels of equal value (`lev_equiv_eval`),
  and expressions `xequiv`: the least congruent equivalence with `natVal`
  literals as `Nat.succ` chains and eta-expanded inductive and constructor
  heads as the head; constructors in order, their parameter binder names
  not compared; recursors and rules in any order, one rule per
  constructor; the theorem flag not compared.
  `norm_lean`
  (`export/theories/LeanNorm.v`, `export/FORMAT.md` section 15) is the
  declarations as `resolve` reads them in a normal form: names compared by
  their dotted rendering (`a.b` as one component equals `a.b` as two, so a file
  with both has no normal form), levels normalised by an independent semantics
  of Lean levels, `natVal` with canonical decimal spelling, eta-expanded heads
  contracted, constructor parameter binder names from the arity, theorems
  as definitions, recursor rules in constructor order, declarations
  sorted. A file without a normal form (names equal after rendering, a
  string literal, an unbound universe, a normal form that `resolve` would
  not read back (`lean_readable`: an inductive without recursors whose
  reserved recursor name `I.rec` renders as another declaration's name, or a
  recursor not named after its inductive in normal form, as for the
  inductive `[""]`), and the others listed in FORMAT.md section 15;
  `--explain` says which) does not round-trip, for certain
  (`print_no_normal_form`), and neither does a file that declares `Quot`,
  `Quot.mk`, `Quot.lift` or `Quot.ind` other than as the quotient
  primitives.
  Every specialisation of a declaration at a sort mask (a universe
  parameter at `SProp`) is compared with the input's declaration at that
  mask. Not compared: what `resolve` drops (`mdata`, binder infos, `nondep`,
  hints, safety, `all`, `isReflexive`, `k`), the `def`/`thm`/`opaque` tag,
  and data the checker derives (relevances, `ind_kelim`, projections,
  constructor arguments and indices, the predicates of eliminations, ...;
  FORMAT.md section 15). Trusted for Lean beyond the theorems: the first
  reading of the input by `resolve` (that `f` and the declarations it reads
  agree up to ids and `mdata` is not proved; its reading of the normal form
  is, see `LeanNormProps` below) and the agreement of the level semantics
  with Lean's (by the same author as the translation's). The read-back cannot
  read two essentially different checked environments as one file
  (`export/theories/LeanBackInj.v`, FORMAT.md section 13):
  `lean_back_inj f Σ Σ' g` (packaged with `lean_back_cover` as
  `DialectSpec.lean_back_equiv Σ Σ'`), if `back_lean f Σ = Some g` and
  `back_lean f Σ' = Some g`, then any two declarations of `norm_template Σ`
  and `norm_template Σ'` with the same kernel name (after `canon_kn`, which
  identifies Lean names that render alike) are equal up to an erasure of
  derived data (`erase_decl`: relevances, application nesting, projection
  forms, a recursor body as its rule heads, ...), at the same universe
  parameters and sort mask, those the read-back reads both at
  (`decl_env`: the mask of the kernel name and the universe parameters of
  the declaration of its name at mask 0, distinct after `canon_name`);
  `lean_back_cover`, the declarations at mask 0 of `norm_template Σ`
  whose kernel names decode (`decode_kn`), other than the quotient
  primitives, have names in `norm_template Σ'`. `lean_back_cover` leaves
  out the quotient certificates and the `LeanDirectCtorParams`
  certificates (their kernel names do not decode), and the specialisations
  at a sort mask other than 0 (one that no term refers to may be in one
  environment and not the other). Left out of both: the quotient
  primitives and their specialisations, compared with fixed terms
  (`quot_const_ok`), and the
  `LeanDirectCtorParams` certificates, whose information is inlined into
  the constructor types (a residual, FORMAT.md section 15). This rests
  on the checks the read-back makes (kinds of references, every reading
  in normal form, distinct kernel names, a structural comparison with the
  input's normal form); the declaration-level lemmas are in
  `export/theories/LeanErase.v`. `run_unified_roundtrip`
  states the round trip for both dialects at once.
* The kernel of the Lean normal form (`export/theories/LeanEquiv.v`,
  closed): `norm_lean_equiv`, `norm_lean f = norm_lean f' <-> lean_equiv f f'`,
  with no side condition (above; FORMAT.md section 13).
* The Lean normal form (`export/theories/LeanNormProps.v`): `norm_lean` is
  idempotent on files that have a normal form, and `resolve` reads the
  printed normal form back to the compared declarations
  (`norm_lean_idem`, `norm_lean_resolve`, `resolve_lfile_of`,
  `canon_x_idem`; closed under the global context). This removes `resolve`
  from the trust list for the comparison: only its first reading of the
  input remains trusted. `lfile_of` and its printing are injective on
  lists that pass `resolve`'s checks (`lfile_of_inj`,
  `print_lfile_of_inj`).

Nothing is proved about the Lean translation: `LeanTranslate` and
`LeanQuotient` are unverified, so the theorems speak about the environment the
translation produced, and about its comparison with the Lean export it came
from (the round trip above), not about the translation itself. Rejections and
refusals carry no theorem either.

What the executable trusts beyond these theorems is listed in the header of
`pipeline/Driver.v`: the checker's certificate, which the theorems assume
and the executable never builds (checker flags with the given `sprop`, the
correctness of the PCUIC guard, the coincidence of the Template guard with
it (`TemplateGuardCoincide`, for fixpoints and cofixpoints), its fixpoint
obligation soundness (`TemplateGuardObligations`), and `direct_kernel_assumptions`: `DeepTypeCtorInjStatement`, `DeepNormalizationIn` and
`DeclarativeComparisonInjectivity` of every well-formed environment), and
the implementation of the runtime guard. For Lean, `lean_template_guard`
exposes the recursor rule applied to its local arguments for inspection,
leaving the original term available for read-back. Then `list_template_guard`
first checks the structural skeleton and can also follow constructor paths
and recognized list callbacks. The descent proofs for these additional cases
leave a general typing certificate open. The set-model theorems for the core
structural guard require the corresponding typing obligations.

## Current coverage

This first implementation supports single inductives, ordinary and dependent
recursors, nested eliminators, recursive data, records, unit eta, SProp elimination, quotients
with `Quot.sound`, and natural literals with binary payloads and no numeric
cap. Checking a literal validates its completed Nat declaration without
expanding its payload. Constructor conversion exposes one predecessor at a
time; native arithmetic acceleration remains separate. Supported mutual/container-nested blocks and canonical UTF-8 string literals
are handled by the production importer. Legacy text exports are not read.

Kernel restrictions still apply: reduction of recursive `Acc` over proofs is not
changed here, and the Rule K policy differs from Lean's.

## Differences from the old OCaml importer

The port follows the old importer function by function, including OCaml's
evaluation order where it decides which failure is reported first; on every
input of the differential runs below both give the same exit code and,
when both import, the same Template environment, except for:

1. An unknown `quot.kind` is a parse error (2) here, a rejection (1) there.
2. A parse error anywhere in the file is reported (2) before any semantic
   check; the old importer stopped at the first failing line, so a semantic
   rejection (1) on an earlier line won there.
3. The reader checks every field lean4export writes, with its type and its
   known enumeration values (`binderInfo`, `hints`, `safety`, `k`, `isUnsafe`
   as a boolean, ...); the old importer read only the fields it used (so an
   integer `isUnsafe` is a parse error, 2, here and was ignored, 0, there).
   Conversely the old importer also looked for `isUnsafe`/`safety` on records
   that do not have them (`thm`, `safety` on an `axiom`), which is ignored here.
4. `natVal` strings are decimal digits only (OCaml's `int_of_string` also took
   `_`, `0x..` and a sign); numbers beyond OCaml's `int` (ids, `num` name
   components) were errors there and are plain naturals here.
5. No budget: the old importer declined after 10^7 translation steps; here
   the translation runs until it finishes.  A stack overflow is `DECLINED`
   (2) in both.

The translation follows the old importer's last version (commit `acd934f5b`),
including its constructor parameters, projection types, match indices and
applied projections; the differential runs below were made against an earlier
version (`72a514d9e`).
The pipeline checks with the nested kernel checker
(`run_template_nested_kernel_environment`); the direct kernel checker
remains only as the reference the nested one refines.
Its soundness theorem (`run_template_nested_kernel_environment_sound`) relates
the checked environment to a well-formed PCUIC environment, not to the
imported one: the round-trip check relates it to the input. The
translation also gives eta to Type structures whose fields are all proofs
(they have projections), as the old importer does since commit `db3b48736`
(`tests/ProofRecordEta.ndjson`).

## Tests

`tests/DirectImport.lean` is the source of the checked-in NDJSON fixture. It
covers an opaque unit inhabitant, empty unit eta, record eta, recursive data
reduction, proof elimination, and indexed SProp elimination with computation.
The test driver also mutates proof bodies, recursor types/rules, declaration
names, and universe parameters to check rejection.
`tests/QuotImport.lean` covers the four quotient lift specializations, their
computation rules, induction, and two theorems proved by `Quot.sound`; its
export `QuotImport.ndjson` declares `Quot.sound` and is accepted; mutations
declaring it at another type or as a theorem are rejected, and one not
declaring it is declined.
`QuotNoSound.ndjson`, the export of the roots other than the two `Quot.sound`
theorems (the first 447 lines of `QuotImport.ndjson`), is accepted; its
mutations check primitive signatures, metadata, and the source elimination
interface.
The driver also checks a `natVal` of 3000, the dialect options, that the
output is of the `rocq4all` dialect and re-checks, and the byte-identical
`--reprint` of the fixtures.  A crash, an exit code other than 0, 1, 2, or a
timeout is a failure.

```sh
python3 -I tools/lean-template-import/tests/test_import.py [pipeline/checker.exe]
python3 -I tools/lean-template-import/tests/fuzz.py [pipeline/checker.exe] [--count N] [--seed S]
make -C pipeline test
```

`fuzz.py` runs random well-referenced mutations of `DirectImport.ndjson` and
`QuotNoSound.ndjson` (300 each
by default, fixed seed) through the checker and requires exit code 0, 1 or 2
within the timeout. `make -C pipeline test` (`pipeline/run_tests.sh`) runs,
besides the Rocq tests, the Lean fixtures (`pipeline/fixtures/lean`, the three
lean4export files copied from `tests/` and the hand-written `Features.ndjson`)
and the crafted Lean exports of `pipeline/fixtures/lean/crafted` against the
exit codes of their `manifest`, and compares the `--reprint` of the
lean4export files with the files byte for byte (the copies of the fixtures in
`export/theories/LeanTests.v` thus cannot drift).

Add `--tutorial PATH/TO/_build/tests/tutorial` to report the full arena tutorial
comparison, including the unit eta tests `075_typeSingletonRecReduction`,
`108_unitEta1`, and `109_unitEta2`.

With the old OCaml importer, the full run agreed with Lean on **136/141**
tutorial verdicts, with zero disagreements between the two Rocq4All
conversion backends. The differences were the three existing positivity
rejections, the intentional `Acc` reduction rejection, and the existing Rule K
policy difference. All six quotient tests passed; `094_projProp6` was
rejected by the direct importer. (The arena was not available when the port
replaced the old importer; this comparison has not been rerun with
`pipeline/checker.exe`.)

## The old OCaml importer and the differential evidence

The port was compared with the old importer (as of commit `72a514d9e`) run on
the same extracted checker, side by side on every input:

* both fixtures, all mutations of `tests/test_import.py`, and the 30 crafted
  exports now in `pipeline/fixtures/lean/crafted` (natural literals, string
  literals, `mdata`, `imax`/`max`, unbound universes, odd names, `letE`,
  unexported and cyclic references, universe arity, 12/13/65/128 universes and high-bit specialization masks, axioms,
  unsafe/partial declarations, opaque, a theorem of a type, malformed mutual/nested groups,
  constructor metadata, the reserved `rec` name): the same exit codes (the
  manifest records them), and the same environment whenever both imported,
  except difference 1 above;
* random mutations of the two fixtures (`fuzz.py`'s generator): several
  thousand during the port (seeds 2, 3, 5 and 6) and, with
  `pipeline/checker.exe` against the rebuilt old importer, 3600 more (seeds
  2026 and 7, 300 and 1500 per fixture): the same exit codes, except
  two inputs that set `isUnsafe` to an integer (difference 3; kept as
  `pipeline/fixtures/lean/crafted/diff_2_{446,547}.ndjson`, expected
  `PARSE ERROR`).

To rebuild the old importer for another comparison (a scratch directory; the
`yojson` 3.0.0 sources, e.g. from `opam source yojson.3.0.0`, at `$Y`; the
theories built at `$W` in a checkout of commit `1bc2c6250`, the last with the
bounded checker the old importer calls), extract the checker without
`ExtrOcamlChar` (the old importer builds bytes as `Byte` constructors):

```coq
(* OldImporter.v, compiled with the -R options of pipeline/Makefile *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateIndCheck.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.SafeChecker Require Import PCUICUncheckedGuard.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
Set Extraction Output Directory "mc".
Separate Extraction check_template_environment_bounded sprop_checker_flags
  unchecked_guard_checker raw_universes_decl on_udecl_dec check_arities check_block_second
  Ast.lift Ast.mkApps Ast.noccur_between Ast.subst Ast.subst_instance_constr
  Universe.of_level Universe.succ Universe.sup Sort.is_sprop Sort.sort_of_product Sort.sup
  Sort.super AUContext.make UnivConstraint.make UnivConstraintSet.add UnivConstraintSet.empty.
```

then build `yojson`, pack the extraction as `Rocq4all_checker` with a stub
conversion hook, and link the old sources from git:

```sh
export OCAMLPATH=$W/template/:$OCAMLPATH; ulimit -s unlimited
mkdir -p y && cd y
printf 'module Common = Yojson__Common\nmodule Codec = Yojson__Codec\nmodule Lexer_utils = Yojson__Lexer_utils\nmodule Basic = Yojson__Basic\nmodule Safe = Yojson__Safe\n' > yojson__.ml
for m in Common Codec Lexer_utils Basic Safe; do
  l=$(echo $m | tr A-Z a-z); cp $Y/$l.ml yojson__$m.ml; [ -f $Y/$l.mli ] && cp $Y/$l.mli yojson__$m.mli; done
printf 'include Yojson__Common\nmodule Safe = Yojson__Safe\n' > yojson.ml
ocamlfind ocamlopt -w -a -no-alias-deps -c yojson__.ml
for m in Common Codec Lexer_utils Basic Safe; do
  [ -f yojson__$m.mli ] && ocamlfind ocamlopt -w -a -open Yojson__ -c yojson__$m.mli
  ocamlfind ocamlopt -w -a -open Yojson__ -c yojson__$m.ml; done
ocamlfind ocamlopt -w -a -c yojson.ml && cd ..
echo 'let report () = ""' > mc/conversion_hook.ml && cd mc
ocamlfind ocamlopt -w -a -package rocq-runtime.kernel -for-pack Rocq4all_checker -c $(ocamlfind ocamldep -sort *.mli *.ml)
ocamlfind ocamlopt -pack -o ../rocq4all_checker.cmx $(ocamlfind ocamldep -sort *.ml | sed 's/\.ml/.cmx/g')
cd .. && mkdir -p src && cd src
for f in template_util lean_export quotient_template direct_template main; do
  git -C $W show 72a514d9e:tools/lean-template-import/$f.ml > $f.ml; done
ORDER=$(ocamlfind ocamldep -sort *.ml)
ocamlfind ocamlopt -w -a -I ../y -I .. -package rocq-runtime.kernel,unix -c $ORDER
ocamlfind ocamlopt -I ../y -package rocq-runtime.kernel,unix -linkpkg ../y/yojson__.cmx \
  ../y/yojson__Common.cmx ../y/yojson__Codec.cmx ../y/yojson__Lexer_utils.cmx ../y/yojson__Basic.cmx \
  ../y/yojson__Safe.cmx ../y/yojson.cmx ../rocq4all_checker.cmx $(echo $ORDER | sed 's/\.ml/.cmx/g') \
  -o ../old-importer.exe
```

`old-importer.exe [--bisect] INPUT` has the old exit codes (0, 1,
2); compare them with `pipeline/checker.exe INPUT`.  For example
`python3 -I tools/lean-template-import/tests/test_import.py old-importer.exe`
passes the checks that predate the port (the dialect and `--reprint` checks
are new).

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
LEAN_PATH=. lean4export QuotImport -- \
  liftTypeType liftTypeProp liftPropType liftPropProp liftTypeTypeMk liftPropTypeMk \
  indType indProp > QuotNoSound.ndjson
```

### Verified arithmetic

The checker accelerates closed natural additions, truncated subtractions,
multiplications, powers, division, remainder, gcd, both shifts and bitwise
and/or/xor occurring in constant-declaration conversion checks. Boolean
`Nat.beq` and `Nat.ble` calls also use checked binary evaluation with the actual
completed Bool declaration.
It validates generic defining equations of the actual imported implementations
and their dependencies with the reference checker before invoking GMP. A failed
validation keeps ordinary reduction available; matching a familiar name or type
is insufficient. Division and `Nat.modCore` validate the actual dependent
worker, its opaque proof arguments and its public entry equation. Public
`Nat.mod` additionally validates its zero and smaller-input wrapper branches.
Overloaded division and remainder prefixes use the complete inference path,
with the actual instance checked as part of registration. Gcd validates its
actual Nat-measure worker, recursive bound mapper, public entry and eager
initial counter. Bitwise operations validate their actual measure worker,
recursive decrease mapper, both zero cases, positive half-input recursion,
parity decisions, four recomposition-frame boundaries and public entry.
Parity validation covers both possible results of independently certified
remainder by two. SProp bound proofs remain opaque.

Boolean head evaluation also composes these certified worker expressions as
operands of `Nat.beq` and `Nat.ble`. This includes nested division, remainder,
gcd, shifts and bitwise operations. Lean's decidable-equality instance is
supported at the two checked `(0, 1)` and `(1, 1)` points needed for sparse bit
tests; this does not assume a general definitional successor law for that
instance. Failed function/equation validation retains ordinary conversion.
`test_verified_worker_booleans.py` checks the original unmodified sparse-bit
Lean theorem, large worker comparisons and forged-function fallbacks.

Head normalization keeps native arithmetic available after unfolding surrounding
definitions. Relevant numeral aliases are candidates regardless of their names;
the actual constant's Nat type and conversion to the proposed compact value are
independently checked. Exposed pair/record projections are simplified throughout
operands before arithmetic parsing, with a checked conversion back to the
original term. Existing checked getter recipes take precedence; generic getter
unfolding is a fallback for operands that cannot already be parsed.
A successor around a projection therefore remains a successor.
Its conversion uses the actual Nat constructor metadata directly and does not
require an imported addition function. Demanded heads containing compact
naturals or numeral-alias candidates use the certified executor before
independent lazy-delta speculation can unfold recursive arithmetic. `Nat.blt`
remains an ordinary definition: unfolding exposes the existing checked
`Nat.ble` evaluator. Proof constants remain opaque, and failed proposals retain
the reference reduction path. `test_native_arithmetic_unfolding.py` covers
100-million numeral aliases, projection fields, successors and false claims.

Small arithmetic uses a scheduling estimate before native execution or conversion
proposals: operands, intermediate values and recipe size must remain within a
small bound. Qualifying requests stay on the retained reduction path, avoiding
whole-context revalidation for trivial operations. Unknown scalar computations,
large arguments/intermediates and byte/worker recipes retain their existing
checked path. The estimate inspects the head first and only declines proposals;
successful native proposals still undergo all context, typing and equation checks.
No typing or conversion verdict is cached. `TemplateNatArithmeticSchedulingTests`
covers callback-free decline, cost/value boundaries and preserved large work;
`test_computed_scalars.py` also checks false small-operation name hints against
their actual bodies.

Closed computed natural operands also remain available for checked scalar proposals.
The validator checks in an empty context, so open operands keep their ordinary
symbolic comparison path. Candidates alone do not select native arithmetic;
recognized arithmetic or Boolean operations evaluate them as operands.
Candidate availability is checked against the current declarations before
selecting native execution; unsupported operands keep ordinary lazy comparison.
The new fallback applies only to arithmetic operands, preserving the dedicated
division, remainder and bitwise parsers, including nested worker expressions.
Relevant wrapper syntax can identify a literal or argument candidate, and a monomial-code hint proposes
the small value used by Lean's Kronecker certificates before the surrounding
shift becomes enormous. The existing frozen numeral checker independently
checks the original operand's Nat type and conversion to that value. Neither
the function name nor constructor positions authorize conversion.
`test_computed_scalars.py` replays the original Kronecker certificate, custom
and nested identity wrappers, and raw output. Altering either wrapper or
`Mon.code_k` to return zero rejects the old result and accepts the actual
fallback result.

Run `python3 tools/lean-template-import/tests/test_verified_arithmetic.py pipeline/checker.exe`
from the repository root for the actual Lean and forged-body regressions. These checks also run in the standard pipeline suite. The companion
`test_verified_boolean_arithmetic.py` covers actual Lean Boolean functions,
large inputs and forged implementations. `test_verified_division.py` covers
division, both remainder entries, right shift and arithmetic through actual Lean
typeclass instances, including zero divisors, 4097-bit inputs, wrong answers,
forged functions, forged workers and forged instances. Its dependent typing
tests require conversion to the proposed numeric result. `test_verified_gcd.py`
covers gcd on large inputs and forged public functions and recursive functionals,
with genuine ordinary-reduction fallbacks in a separate environment.
`test_verified_bitwise.py` covers all three bitwise operations on 4097-bit
inputs, actual homogeneous/heterogeneous instances, mixed nested calls,
forged public functions, recursive functionals and instances, and genuine
ordinary-reduction fallbacks. Set `R4A_BITWISE_JOBS=1` to run its independent
checks sequentially.

Global declaration lookup uses a derived persistent AVL index. Its Rocq proof
establishes exact agreement with the newest-first declaration list, including
shadowing by temporary inductive and recursor signatures. The list remains the
logical reference used by the checker proofs. Extraction selects the proved
indexed function and shares its computed index for each physically identical,
immutable environment list. The small OCaml sharing layer uses weak keys; it
neither constructs declarations nor identifies environments by rendered names.
Distinct branches and changed declarations therefore get distinct indexes.
Literal metadata lookup also uses that index. A separate Rocq equivalence
proof covers its original list traversal, which compared names in the reverse
order; the extraction specialization retains every metadata and typing check.
Cache buckets hash the complete logical kernel-name bytes, including the
module path, rather than a bounded portion of a name's rope representation.
A weak one-entry front cache avoids rendering the same name on repeated
queries. Neither hash equality nor this front cache replaces physical
environment identity.

Environment preparation also shares derived data for each unchanged checked
prefix. Quotient-name and variance-mask summaries, completed staging lists and
completed views are persistent folds: extending the prefix reuses the older
result. Freshness queries use absence in the same proved declaration index.
Fresh pending signatures reuse the completed tail; a pending name that shadows
older declarations retains the original masking filter. Rocq equality proofs
cover arbitrary duplicate names and temporary branches. Extraction uses typed
weak sharing tables whose callbacks carry equality to the reference functions;
checking each new declaration, registration-change rechecking and EOF acceptance
are unchanged.

Syntax transformations retain the original `Ast.lift`, `Ast.subst` and universe
instantiation as references. Proved implementations reuse unchanged terms,
metadata and list tails, and memoize exact transformations during one declaration
check. Zero lifting and suitable closed subtrees have proved identity shortcuts.
An empty substitution still normalizes application spines: it is not treated as
an unconditional identity on arbitrary raw terms. The bounded typed caches use
exact input identity and transformation parameters, and are released on normal
return and exceptions. No proof terms are retained by a global syntax cache.

`syntax_sharing_tests.exe` compares the optimized and independent reference
operations across all constructors, binders, malformed application spines,
universe instances, DAGs, cache eviction and garbage collection. Physical-sharing
checks supplement semantic equality checks. The test runs in `make -C pipeline
test`. These are syntax/allocation optimizations; they do not replace reduction
of reflected arithmetic certificates with an assumed result.

`environment_preparation_tests.exe` compares these results with independent
reference folds, including quotient and variance metadata, old prefixes, sibling
branches, pending-signature masking and garbage collection. It also checks that
unchanged prefixes and fresh pending signatures physically reuse their results.
It is included in `make -C pipeline test`.

`declaration_index_tests.exe` compares the extracted index with the independent
list lookup over persistent prefixes, shadowing, sibling environments, misses,
module-qualified names, long shared-prefix rope names, hash distribution and
garbage collection. It is included in `make -C
pipeline test`.

### Nightly fixpoint proofs

The pinned downstream nightly proves `WellFounded.fixF_eq` using a
choice-based fixpoint graph. Ordinary and incremental checking validate its
original proof body; neither mode replaces it with an axiom. The former
`--assume-fixF-eq` compatibility option and its axiom-import path have been
removed. `test_fixpoint_proofs.py` checks the genuine nightly dependency
closure, retains the theorem body, replays both checked outputs and rejects a
corrupted proof. Older exports that require inaccessible proof reduction must
be regenerated with the pinned downstream toolchain.

Selected arithmetic head execution also reuses successful original WHNF
observations inside one fixed request-body execution. The source sharing hook
requires equality to the original computational fixed point. Native keys include
the exact raw term and every local-context field; the immutable request body
fixes the environment, universes and proposal strategy. Other request kinds,
failures and exceptions are not cached. Each root force has its own table of at
most 32,768 entries, discarded on return or exception. Capacity eviction continues
ordinary execution: it is not reduction fuel. This stores head observations,
not inferred types or conversion verdicts, and remains part of the trusted
native realization, like existing exact syntax and context sharing.

Every reference WHNF request is also replayed within one declaration. The
source hook `TemplatePartial.whnf_share` is the identity on the reference
request body; `TemplateConversionWhnfReplay.v` proves that a WHNF request has at
most one answer in the reference request graph and that a body returning such
an answer directly has the same graph as the reference body. The native table
`Whnf_memo` is keyed by the physical identity of the declarations and of the
universe comparison, by the whole local context (names by value, every type
and body by physical identity) and by the physical identity of the term. The
staged request body, whose inductive signatures differ from the reference
ones, announces its staged declarations through `TemplateStaged.staged_whnf_graph`
and they are a further key component, so two request graphs never share an
answer (`staged_whnf_answer_unique` is the uniqueness statement there). The
table holds at most 1,048,576 answers before it is emptied, and is discarded
at the end of each declaration together with the syntax tables. No answer is
assumed for a term in another context.

The lemmas of `TemplateConversionWhnfReplay.v` are about one fixed body. What
is trusted is larger, and has three parts.

1. A key match means equal Rocq inputs.
2. An invariant of the execution: whoever resumes the continuation of a
   request passes it an answer that the graph of the body in force gives to
   that request. The table writes an entry when the continuation placed after
   the reference tree of a request is resumed, with the value that tree
   returned; under the invariant this value is the answer of the reference
   graph for the key. The interpreters and tree transformers of the extracted
   checker keep it: `PFix.orec_inst` (the fixpoint of `computational_pfix`)
   and the interpreter of `whnf_evidence.ml` answer a request with a run of
   the same body on it; `template_split_import` and `untyped_split_import`
   rename requests and pass answers unchanged; `Untyped.step` answers an
   imported request with a run of the template body of its backend;
   `RequestGuard.lift` resumes a continuation only with the value of a guarded
   run that succeeded, an answer of the unguarded graph by
   `RequestGuard.run_replays`, and otherwise drops it, which stores nothing. A
   new interpreter must give the same guarantee: it may resume a continuation
   any number of times or never, but only with an answer of the graph of the
   body in force. One that feeds default, approximated or foreign answers must
   run outside a declaration scope, or announce its body as the staged one
   does.
3. Every body in force inside a declaration scope has the reference graph,
   apart from the announced staged one. For the bodies of the natural number
   backends (`TemplateNatContextStage.v`, `TemplateNatBooleanBackend.v`,
   `TemplateNatWorkerBackend.v`, `TemplateNatArithmeticBackend.v`,
   `TemplateNatBooleanCheckedNumeral.v`), which answer selected requests by a
   certified proposal, this is `CertifiedShortcut.shortcut_run_reference`,
   under the soundness and totality of the proposal; these are proved for a
   well formed environment under the open assumptions. The identity of the
   proposal and the `valid_sort` and `valid_instance` parameters it reads are
   deliberately not key components: a sound proposal returns reference answers
   whatever they are, so an answer computed while a proposal answered a nested
   request is a reference answer and is replayed to the reference runs of the
   same declaration. This widens the blast radius of an unsound proposal:
   without the table its wrong answer reaches only the runs that select it;
   with the table, every WHNF answer computed above it in that declaration is
   stored and reaches every later request with the same key, also in runs
   that never consult the proposal.

One difference with the Rocq function is known and left in place. A replayed answer
is a tree that returns at once, with none of the requests of the reference
tree, so the statement about bodies above does not extend to a guarded tree:
`RequestGuard.lift` declines when it meets a forbidden request, and the Rocq
guarded run of a WHNF request declines if its execution meets one, where the
extracted run succeeds with the reference answer when the table already holds
it. The outcome of an opaque probe
(`UntypedOpaqueConversion.opaque_positive_probe`) therefore depends on what
the table holds. Verdicts do not: only the answer `true` of a probe is used, a
guarded run that succeeds returns the answer of the unguarded graph with or
without the table, and the retained unguarded comparison decides every other
case. Bypassing the table while a guarded tree is built restores the Rocq
behaviour; it was measured and not adopted, because nearly all WHNF requests
of the heavy declarations are issued below a probe (the bypass multiplies
their checking time by 2 to 6.5). `pipeline/whnf_memo_tests.ml` pins this
behaviour with the extracted guard.

`ROCQ4ALL_WHNF_MEMO_CHECK=1` puts the table in check mode: a hit is not
replayed, the reference tree runs again, and its answer is compared with the
stored one by `eqb_template_term`; a difference is reported on stderr and ends
the checker with exit code 4. A run in check mode costs what a run without the
table costs. `make -C pipeline test-whnf-memo-check` runs the pipeline test
script in this mode.

The three argument comparers of the untyped checker
(`UntypedOpaqueConversion.opaque_frontend_probe`, `opaque_structural_probe`,
`opaque_argument_probe`) share their positive answers within one declaration.
This is a table of conversion answers, the one exception to the policy that
no typing or conversion decision is cached; it was accepted by the user's
ruling of 2026-11-25 and restricted to positive answers after an independent
review. An entry says that a completed run of the comparer on the keyed
inputs returned `Some true`. A decline (`Some false` or `None`) is never
stored and is computed again each time. The source hook
`UntypedOpaqueConversion.argument_share` is the identity on the comparer it
wraps. The native table `Argument_memo` is keyed by every
argument of the comparer: its level (which of the three), the declarations and
the universe comparison by physical identity, the backend record by physical
identity (it carries the selection function, the conversion proposal, the
request body, the executor and whatever guards and staged declarations these
close over), the whole local context as for `Whnf_memo`, and the two terms by
physical identity, in order. The staging tag of `Whnf_memo` in force is a
further component, although under the invariant of that table no comparison
runs inside its extent. A comparer has one context, no fuel and no guard
argument: the guarded runs are its own, with a guard that is a function of the
declarations, and a guard around its caller does not reach inside it. The
table lives in the declaration scope of `Whnf_memo`, holds at most 1,048,576
entries before it is emptied, and stores an answer only when the comparison
returns.

Justification and trust. A `Some true` from a comparer is sound whenever a
run returns it, whatever the native tables held
(`opaque_frontend_lazy_sound`, `opaque_structural_lazy_sound`,
`opaque_argument_lazy_sound` in `UntypedOpaqueCorrectness.v`, through
`RequestGuard.run_replays`): it is a fact about the keyed inputs, so
replaying it is sound, and consumers treat any other answer as a decline that
their retained comparison decides. Trusted: a key match means equal Rocq
inputs. Also trusted, and not a Rocq theorem: the consumer theorems
(`untyped_complete_with`, `recursive_request_sound_with`,
`recursive_defined_with`) are stated for a fixed oracle function, sound on
`Some true` and defined, whereas the shipped oracle depends on the state of
the native tables (the guarded-probe difference above, the evaluator table,
and this table). It differs from the Rocq function only in when it answers
`Some true` rather than a decline. The lemmas of `UntypedOpaqueReplay.v` (a
comparer has at most one answer, and a value returning it has the same
answers) are sanity lemmas about the source hook; they hold of every Rocq
function and are not this justification. Since declines are not stored, the
table cannot replay a decline where a new run would succeed. The blast radius
is that of the weak-head table: an unsound `Some true` from a comparer would
reach every later comparison with the same key in the declaration, where
without the table it reaches only its own caller.

`ROCQ4ALL_WHNF_MEMO_CHECK=1` covers this table too: a hit runs the comparison
again, and an answer other than `Some true` ends the checker with
exit code 4 (`ARGUMENT MEMO MISMATCH`). `ROCQ4ALL_ARGUMENT_MEMO_STATS=1` prints
its counters on stderr; the pipeline test script uses them to check that the
table is reached. `pipeline/argument_memo_tests.ml` holds the unit tests, and
`docs/argument-comparison-sharing.md` the measurements and the design.

Syntactic term equality likewise
answers `true` at once on physically equal terms
(`TemplateSyntaxEquality.template_physical_shortcut`, justified by
`eqb_template_term_physical`); the trusted part is that physical equality of
extracted terms implies their Rocq equality. Advisory term hashes are never
used to answer `false`.
