# Rocq4All

Rocq4All is a verified checker for the type theory of Lean, developed in Rocq
on top of a fork of [MetaRocq](https://github.com/MetaRocq/metarocq). Its
syntax is fully annotated: each node carries the data its typing rule needs,
so conversion is typed and syntax-directed. The extracted environment checker
reads Lean exports directly through the
[Lean-to-Template importer](tools/lean-template-import/README.md).

The extracted pipeline `pipeline/checker.exe` reads both Lean exports
(lean4export 3.1) and the `rocq4all` dialect of the same format
([export/FORMAT.md](export/FORMAT.md)), detected from the meta line, checks the
environment with the direct kernel checker (`check_template_kernel_environment`),
and prints the checked environment in the `rocq4all` dialect, after checking that
it reads back as the input up to a normal form. The Lean reader and the
translation are Rocq code (`export/theories/Lean*.v`, the translation
unverified); the pipeline's soundness theorem is `unified_main_sound` in
`safechecker/theories/TemplateExportPipeline.v`.
Exit codes: 0 accept, 1 reject, 2 declined, parse error or unvalidated, 3 usage.

## Layout

| Directory | Content |
|---|---|
| `utils`, `common` | Shared libraries, universes and environments |
| `template-rocq` | Unannotated Template syntax and the quoting plugin; see its [README](template-rocq/README.md) |
| `pcuic` | Annotated syntax, typing, typed conversion and the normal-form developments |
| `template-pcuic` | Translation between Template and PCUIC |
| `safechecker` | Executable conversion and type checking with soundness and completeness proofs; see its [README](safechecker/theories/README.md) |
| `setmodel` | A set model of the kernel: consistency for the structural guard; see its [README](setmodel/README.md) and [NOTICE](setmodel/NOTICE) for the vendored ZF library (CC-BY-4.0) |
| `export` | The NDJSON export format: verified JSON layer, `rocq4all` dialect, Lean reader and translation; see [FORMAT.md](export/FORMAT.md) |
| `pipeline` | The extracted import, check, print executable and its tests |
| `tools` | The Lean importer and build helpers |

## Building

The development needs:

- Rocq from the `master` branch, with OCaml 4.14;
- [Equations](https://github.com/mattam82/Coq-Equations) from its `main` branch;
- [rocq-partial](https://rocq-prover.org/opam/released), which constrains
  Equations to a release, so install it with
  `--ignore-constraints-on=rocq-equations`.

```sh
opam pin add -n rocq-equations git+https://github.com/mattam82/Coq-Equations.git#main
opam repo add rocq-released https://rocq-prover.org/opam/released
opam install rocq-equations
opam install rocq-partial --ignore-constraints-on=rocq-equations

./configure.sh local
make -j 4
```

`make checktodos` fails on any admitted proof. `make checkclosure` reports
statements that are proved somewhere and still assumed elsewhere.

## Documentation

- [DEVELOPMENT-NOTES.md](DEVELOPMENT-NOTES.md): an index of the development notes.
- [PLAN.md](PLAN.md): proved results and the open assumptions.
- [TO_REVIEW.md](TO_REVIEW.md): specification choices awaiting review.
- [SQUASH_PLAN.md](SQUASH_PLAN.md): the route to squashed certificates.

## Credits

Rocq4All is derived from MetaRocq, whose authors hold the copyright of the
code it inherits:

```
Copyright (c) 2014-2023 Gregory Malecha
Copyright (c) 2015-2025 Abhishek Anand, Matthieu Sozeau
Copyright (c) 2017-2023 Simon Boulier, Cyril Cohen
Copyright (c) 2017-2025 Nicolas Tabareau, Yannick Forster, Théo Winterhalter
Copyright (c) 2018-2023 Danil Annenkov
Copyright (c) 2020-2023 Jakob Botsch Nielsen, Meven Lennon-Bertrand
Copyright (c) 2022-2025 Kenji Maillard
Copyright (c) 2023      Jason Gross
```


This software is distributed under the terms of the MIT license.
See [LICENSE](LICENSE) for details.
