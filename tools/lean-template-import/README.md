# Direct Lean export to Template import

This executable reads Lean 4's NDJSON export (format 3.1.0), builds a Template
environment, and runs the extracted Rocq4All environment checker. Proof bodies
reach the checker as exported; an `rfl` proof using unit eta is checked as is.

```text
Lean NDJSON → Template environment → extracted Rocq4All environment checker
```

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
METALEAN_BISECT=1 bash tools/lean-template-import/run.sh export.ndjson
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
An input is accepted only if the checked environment, read back in the
dialect of the input, is the input up to the normal form of that dialect
(the round-trip check, "What is proven"); `--explain` reports, after
`UNVALIDATED`, the first declaration that differs (for a Lean export, also
a declaration that does not read back, or an input without a normal form),
and after `ACCEPT` that the input was validated.  `--back FILE` writes, after
`ACCEPT`, the back-translation that was compared to FILE, in the dialect of
the input: for a Lean export a lean4export 3.1 file (lean4export's own
reader parses it), which the checker accepts again and whose own `--back`
is the same file.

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
with the original partial importer for every input; `Driver.streamed_main_equiv`
proves equality of the complete checker outcome. Kernel checking and
round-trip validation are unchanged.

Resolved expression DAGs, declaration environments and reference-ID sets still
consume memory. Read-back validation, `--reprint`, and diagnostics can still
construct parsed files; the change does not bound the memory needed by those
phases. `make -C pipeline test` includes compact-runtime tests and differential
checks against the retained original entry point, including errors after a
refusal, multiline JSON, and exact output/diagnostic equality.

CSLib memory regression (2026-10-27): the arena export of CSLib
`990e65a685bed413f43b139db900a36ad5322a10`, Lean 4.34.0, contains
2,422,584,798 bytes and 42,689,984 lines. Under the same 24 GiB address-space
limit, the original `468296f5c` executable aborted after 48 seconds with
23.2 GiB peak RSS. The compact incremental reader completed the scan in
6 minutes 41 seconds with 3.65 GiB peak RSS, returning `DECLINED` for nested
inductives. `Lean.Syntax` is the first unsupported nested inductive in the
export. This fixes ingestion memory; CSLib still needs nested-inductive
support. The scan continues after that refusal to preserve later parse-error
precedence. Reproduce the resource limit with:

```sh
(ulimit -s unlimited; ulimit -v 25165824
 /usr/bin/time -v pipeline/checker.exe --lean cslib.ndjson)
```

Verdicts (stdout) and exit codes:

| exit | verdict | meaning |
|---|---|---|
| 0 | `ACCEPT` | the checker accepts the translated environment and the round-trip check passes |
| 1 | `REJECT` | the checker rejects it, or the translation finds the export ill-formed (`rejected: ...` on stderr) |
| 2 | `DECLINED` | unsupported input (`declined: ...` on stderr: mutual or nested inductives, string literals, ...), a file of the other dialect under `--rocq`/`--lean`, an unreadable file, an exhausted stack or memory |
| 2 | `PARSE ERROR` | the file parses in neither dialect |
| 2 | `UNVALIDATED` | the checker accepted, but the checked environment is not the input up to the normal form (section "What is proven"; `unvalidated: ...` on stderr, `--explain` names the first differing declaration); `OUTPUT` is not written |
| 3 | usage | a bad command line |

Only the word `ACCEPT` on stdout means that the file was accepted; scripts
must test for it rather than for exit code 0 alone.  `--reprint` exits 0
without checking anything.

The environment is checked by the direct kernel checker
(`check_template_kernel_environment`), which needs every match to carry its
scrutinee's indices; the translation supplies them.  The guard checkers are
parameters of the checker. The executable uses `accept_all_guard` and
`direct_unguarded_template_guard`: it checks `wf_fixpoint`/`wf_cofixpoint`
restrictions but not termination or productivity (`pipeline/Driver.v`).
The checker and the translation have no step budget and run until they
finish.  A run that does not terminate gives no verdict; the test drivers wrap every run in a timeout
(`R4A_TIMEOUT` seconds, 300 by default) and count a timeout as a failure.
The translation recurses deeply (a `natVal` of 100000 is a chain of 100000
successors): `run.sh` and the test drivers raise the stack limit
(`ulimit -s unlimited`); at the default 8 MB such an input is `DECLINED`
("recursion stack exhausted").

The arena runner's `METALEAN_IMPORT=direct` path called the old executable;
point it at `run.sh` (same arguments, same exit codes).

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
  not a representation of Lean's sort polymorphism inside Rocq4All.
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
  `cumul_quot_lift` and `cumul_quot_ind`.
* The specialisations of the primitives at a sort mask with the quotiented
  type in `SProp` (`Quot@1`, `Quot.mk@1`, `Quot.lift@1`, `Quot.lift@3`,
  `Quot.ind@1`) are definitions (`LeanQuotient.quot_sprop_def`): the
  quotient of a proposition is the proposition itself (`Quot α r := α`,
  `Quot.mk α r a := a`, `Quot.lift ... f h q := f q`, `Quot.ind ... mk q :=
  mk q`), which the kernel's proof irrelevance makes definitionally the
  quotient. `Quot.lift@2` (`α : Type`, `β : SProp`) is `Quot.ind@0` at the
  constant motive. Each specialisation also has its certificate.
* `Quot.sound` is declined: an export that declares it (as an axiom or
  otherwise) is `DECLINED` as a whole, and an export that uses it without
  declaring it is declined as an unexported dependency. The kernel's
  quotient declarations would support it as an axiom (Lean's `Quot.sound`
  is one), but the read-back does not know it yet. Lean's `funext`, proved
  from `Quot.sound`, is therefore not importable either. Only the name
  `Quot.sound` is refused: an axiom of another name with its statement is
  translated as is.

Only the environment checker can produce acceptance. Translation and relevance
discovery are unverified (Rocq code ported from the old OCaml importer, with no
theorem) and can refuse inputs; this is not a proved translation from Lean
typing. The kernel's ban on unfolding fixpoints over proofs is unchanged.

## What is proven

The format theorems (`export/theories`) are closed up to the axioms of Rocq's
primitive integers, floats and strings. The pipeline theorems rely on
exactly the axioms of the checker's `check_template_kernel_environment_sound`:
these and `proof_irrelevance`. Like it, they take the guard checkers as
parameters and the checker's certificate as a hypothesis (checker flags
with the given `sprop`, the correctness of the PCUIC guard, the coincidence
of the Template guard with it (`TemplateGuardCoincide`, for fixpoints and cofixpoints), its fixpoint
obligation soundness (`TemplateGuardObligations`), and `direct_kernel_assumptions`: `Property1`,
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
* The pipeline (`safechecker/theories/TemplateExportPipeline.v`):
  `unified_main_sound`, about the extracted program: if
  `unified_main sprop certificate s h = CheckAccepted out`, then
  `import_env s ↦ ImportOk raw`, the checker returns an environment `Σt`
  (`check_template_kernel_environment sprop raw certificate = Some Σt`), and
  `exported_check s Σt out` holds: there are checker flags `cf` and a PCUIC
  environment `Σ` with `wf Σ` and `trans_global_env Σ = Some Σt` (the
  conclusion of the checker's `check_template_kernel_environment_sound`);
  `Σt` is exportable; `out = print_env Σt`, and `out` is of the `rocq4all`
  dialect, imports back to `canon_env Σt`, which is `env_equiv` to `Σt`, and
  reprints to itself; and the input passes the round-trip check against
  `Σt`. The checker's theorem does not relate `Σt` to `raw`; the round trip,
  checked at run time (`UNVALIDATED` otherwise), does. For a `rocq4all`
  input `s`, `unified_roundtrip_rocq` states that `s` parses to `raw`, and
  `print_env (norm_template Σt) = print_env (norm_template raw)`, which parses
  back to `norm_template raw`.  `norm_template`
  (`export/theories/TemplateContract.v`) removes casts, erases the `pinvert`
  annotation of matches (it is not compared), contracts eta-expanded
  inductive and constructor heads (`fun x1 .. xn => I x1 .. xn` becomes `I`,
  on both sides: the checker eta-expands bare and under-applied heads) and
  takes the canonical form of the universe sets. So the round trip is exact up
  to these; in particular the types of an inductive block, of its
  constructors and of its projections are compared as well. A cast's type is not checked against
  anything, and neither are the binder types of a contracted chain nor the
  values and types of the `let`s in it; the `let` values are not used by the
  body, which mentions only the chain's variables (`I x1 .. xn`).
  For a Lean export `s`, the round trip is `unified_roundtrip_lean`: `s`
  parses to `f`, the translation of `f` is `raw`, and the Lean file
  `back_lean f Σt` read back from `Σt` (`export/theories/LeanBack.v`) prints
  as `norm_lean f` and parses back to it. `norm_lean`
  (`export/theories/LeanNorm.v`, `export/FORMAT.md` section 15) is the
  declarations as `resolve` reads them in a normal form: names compared by
  their dotted rendering (`a.b` as one component equals `a.b` as two, so a file
  with both is `UNVALIDATED`), levels normalised by an independent semantics
  of Lean levels, `natVal` as successor chains, eta-expanded heads
  contracted, constructor parameter binder names from the arity, theorems
  as definitions, recursor rules in constructor order, declarations
  sorted. A file without a normal form (names equal after rendering, a
  string literal, an unbound universe, a normal form that `resolve` would
  not read back (`lean_readable`: an inductive without recursors whose
  reserved recursor name `I.rec` renders as another declaration's name, or a
  recursor not named after its inductive in normal form, as for the
  inductive `[""]`, or a declaration named `Quot.sound` in normal form,
  which `resolve` declines), and the others listed in FORMAT.md section 15;
  `--explain` says which) is
  `UNVALIDATED` for certain (`lean_validated_normal_form`), and so is a
  file that declares `Quot`, `Quot.mk`, `Quot.lift` or `Quot.ind` other
  than as the quotient primitives (or their specialisations at a sort mask),
  or a file with quotients that declares `Eq` other than as an inductive. Every specialisation of a declaration at a sort mask (a universe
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
  `lean_back_inj f Σ Σ' g`, if `back_lean f Σ = Some g` and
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
  on run-time checks of the read-back (kinds of references, every reading
  in normal form, distinct kernel names, a structural comparison with the
  input's normal form); the declaration-level lemmas are in
  `export/theories/LeanErase.v`. `unified_roundtrip`
  states the round trip for both dialects at once.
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
obligation soundness (`TemplateGuardObligations`), and `direct_kernel_assumptions`: `Property1`, `DeepNormalizationIn` and
`DeclarativeComparisonInjectivity` of every well-formed environment), and
the guard parameters: the executable uses `accept_all_guard` with
`direct_unguarded_template_guard`. The latter checks the syntactic recursive-block
restrictions, with typed soundness `direct_unguarded_guard_spec`, but does not
check termination or productivity. The separate certificate premises are still
assumed; no closed normalization certificate for this unguarded kernel is
claimed. The consistency results in `setmodel/` instead concern
`structural_guard_checker`, and do not cover these executable verdicts.

## Current coverage

This first implementation supports single inductives, ordinary and dependent
recursors, recursive data, records, unit eta, SProp elimination, quotients
without `Quot.sound`, and natural literals up to 100000 (the direct kernel
checker's time and memory grow quadratically with the successor chain: a
literal of 10000 takes about 25 s and 2.4 GB, one of 100000 does not finish
within the tests' timeout). Mutually defined
inductives, nested inductive encodings, string literals and `Quot.sound` (with
everything that uses it, such as `funext`) are explicitly declined. Legacy text
exports are not read.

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
6. A declaration of `Quot.sound` is declined (2) here (added after the port,
   see "What is constructed"); the old importer kept it as an axiom.

The translation follows the old importer's last version (commit `acd934f5b`),
including its constructor parameters, projection types, match indices and
applied projections; the differential runs below were made against an earlier
version (`72a514d9e`).
Like the old importer's last version, the pipeline checks with the direct
kernel checker (`check_template_kernel_environment`), now the only checker.
Its soundness theorem (`check_template_kernel_environment_sound`) relates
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
export `QuotImport.ndjson` declares `Quot.sound` and is `DECLINED`, as are
mutations declaring it at another type, as a theorem, or not at all.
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
  unexported and cyclic references, universe arity, 12/13 universes, axioms,
  unsafe/partial declarations, opaque, a theorem of a type, mutual, nested,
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
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateEnvWalk
  TemplateEnvUniverses PCUICUncheckedGuard.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
Set Extraction Output Directory "mc".
Separate Extraction check_template_environment_bounded sprop_checker_flags
  unchecked_guard_checker raw_universes_decl on_udecl_dec check_arities check_block_second
  Ast.lift Ast.mkApps Ast.noccur_between Ast.subst Ast.subst_instance_constr
  Universe.of_level Universe.succ Universe.sup Sort.is_sprop Sort.sort_of_product Sort.sup
  Sort.super AUContext.make UnivConstraint.make UnivConstraintSet.add UnivConstraintSet.empty.
```

then build `yojson`, pack the extraction as `Metalean_checker` with a stub
conversion hook, and link the old sources from git:

```sh
export OCAMLPATH=$W/template-rocq/:$OCAMLPATH; ulimit -s unlimited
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
ocamlfind ocamlopt -w -a -package rocq-runtime.kernel -for-pack Metalean_checker -c $(ocamlfind ocamldep -sort *.mli *.ml)
ocamlfind ocamlopt -pack -o ../metalean_checker.cmx $(ocamlfind ocamldep -sort *.ml | sed 's/\.ml/.cmx/g')
cd .. && mkdir -p src && cd src
for f in template_util lean_export quotient_template direct_template main; do
  git -C $W show 72a514d9e:tools/lean-template-import/$f.ml > $f.ml; done
ORDER=$(ocamlfind ocamldep -sort *.ml)
ocamlfind ocamlopt -w -a -I ../y -I .. -package rocq-runtime.kernel,unix -c $ORDER
ocamlfind ocamlopt -I ../y -package rocq-runtime.kernel,unix -linkpkg ../y/yojson__.cmx \
  ../y/yojson__Common.cmx ../y/yojson__Codec.cmx ../y/yojson__Lexer_utils.cmx ../y/yojson__Basic.cmx \
  ../y/yojson__Safe.cmx ../y/yojson.cmx ../metalean_checker.cmx $(echo $ORDER | sed 's/\.ml/.cmx/g') \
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
