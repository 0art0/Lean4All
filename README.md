# Rocq4All

Rocq4All is a verified type checker for the type theories of
[Lean](https://lean-lang.org/) and [Rocq](https://rocq-prover.org/),
developed in Rocq on top of a fork of
[MetaRocq](https://github.com/MetaRocq/metarocq) [[POPL 2020](#ref-popl-2020)].

## Scientific contributors

[Thiago Felicissimo](https://felicissimo.fr/),
[Yannick Forster](https://yforster.de/),
[Thomas Lamiaux](https://thomas-lamiaux.github.io/),
[Meven Lennon-Bertrand](https://www.meven.ac/),
[Yann Leray](https://yann-leray.github.io/),
[Kenji Maillard](https://kenji.maillard.blue/),
[Matthieu Sozeau](https://sozeau.gitlabpages.inria.fr/www/),
[Nicolas Tabareau](https://tabareau.fr/),
[Éric Tanter](https://pleiad.cl/people/etanter),
[Théo Winterhalter](https://theowinterhalter.github.io/)

## Sponsorship

This work was supported by [Galilei Labs](https://galilei.com).

Rocq4All builds on many years of academic research on the metatheory of proof
assistants, notably in the MetaRocq project and in the Gallinette team at
Inria. Galilei Labs' support made it possible to turn these results into a
certified, modular kernel that checks real-world libraries such as Mathlib and
CSLib, and to make it available to both the Rocq and Lean communities.

## Overview

Proof assistants such as Rocq and Lean ultimately trust a small kernel: the
type checker that validates every proof. Recent soundness bugs have shown that
these kernels, and the theories they implement, deserve more scrutiny
[[Stérin 2026](#ref-sterin-2026); [de Moura 2026a](#ref-moura-2026a);
[de Moura 2026b](#ref-moura-2026b)]. Rocq4All answers the question *who checks
the checker?* with a type checker whose specification, implementation and
correctness proofs are all developed in Rocq.

The development follows four steps:

1. Start from a fully annotated, "paranoid" presentation of the type theory
   [[POPL 2023](#ref-popl-2023); [ESOP 2024](#ref-esop-2024);
   [LICS 2026](#ref-lics-2026); [POPL 2027](#ref-popl-2027)], in which typed
   conversion is syntax-directed and the metatheory is straightforward to
   establish ([`pcuic`](pcuic)).
2. Prove consistency with a model in set theory ([`setmodel`](setmodel)).
3. Show that declarative conversion is equivalent to comparing typed, eta-long
   normal forms ([`pcuic/theories/Conversion`](pcuic/theories/Conversion)),
   then move to a much less annotated syntax checked by bidirectional typing
   ([`safechecker/theories/template-typechecker`](safechecker/theories/template-typechecker)).
4. Derive an efficient checker, with optimisations justified by invariants
   proved on the annotated syntax ([`safechecker`](safechecker)).

The resulting checker is proved both **sound** (it never accepts an ill-typed
term) and **complete** (it never rejects a well-typed one), so every
optimisation is guaranteed to accept exactly the same terms as before. It is
modular enough to cover the variants of the theory used by Rocq and Lean.
Extracted to OCaml, it reads Lean exports directly and checks all of
[Mathlib](https://github.com/leanprover-community/mathlib4) and
[CSLib](https://github.com/leanprover/cslib). On the Rocq side, it checks its
own proofs of soundness and completeness.

## The type theory

### Universes

Universe levels are fully [algebraic](common/theories/Universes.v#L405):
successor and `max` may appear anywhere. They are compared with the algorithm
of Bezem and Coquand [[TCS 2022](#ref-tcs-2022)],
[fully formalised](common/theories/LoopChecking) by Matthieu Sozeau. This
presentation subsumes both Lean's and Rocq's universe hierarchies.

### Typed conversion

Unlike in MetaRocq, [conversion](pcuic/theories/PCUICCumulativitySpec.v#L1176)
is typed. [Typing](pcuic/theories/PCUICTyping.v#L366) and conversion are then
mutually defined, which is usually a major bottleneck when formalising the
metatheory. Specifying them together as a nested inductive type avoids much of
this extra work.

### Typing

The typing rules follow our recent paper [[POPL 2027](#ref-popl-2027)], on top
of MetaRocq's original specification. The main additions are:

- `SProp`, the universe of definitionally proof-irrelevant propositions
  ([`conv_PI`](pcuic/theories/PCUICCumulativitySpec.v#L1697));
- an equality type in `SProp` that can be eliminated into any motive
  ([`check_sprop_elimination`](common/theories/EnvironmentTyping.v#L2243),
  [`conv_iota_irrel`](pcuic/theories/PCUICCumulativitySpec.v#L1549));
- an accessibility predicate in `SProp` whose fixpoints do not compute, as
  advocated in [[LICS 2026](#ref-lics-2026)]
  ([`conv_fix`](pcuic/theories/PCUICCumulativitySpec.v#L1594) unfolds a
  fixpoint only when its structural argument is relevant).

### Extensionality

Conversion includes eta rules for
[functions](pcuic/theories/PCUICCumulativitySpec.v#L1704) and for
[records](pcuic/theories/PCUICCumulativitySpec.v#L1721), including empty
records.

### Inductive types

Inductive types can be mutual and nested. Positivity is an
[abstract criterion](common/theories/EnvironmentTyping.v#L1292) checked on
whole mutual blocks, and nested inductive types are justified in the set model
through an [encoding into mutual ones](setmodel/README.md#layer-3-nested-nested-inductive-types).
Inductive types are eliminated by pattern matching and fixpoints, whose
termination is ensured by a structural
[guard condition](pcuic/theories/PCUICGuard.v#L12). Lean's
[recursors](export/theories/LeanTranslate.v#L2091), including the
[eliminators of nested inductive types](export/theories/LeanTranslate.v#L2505),
are translated to such fixpoints.

### Universe polymorphism and cumulativity

Constants and inductive types can be
[universe-polymorphic](common/theories/Universes.v#L1121). Cumulativity is
explicit, following Ali Assaf's work [[Assaf 2015](#ref-assaf-2015)]: instead
of an implicit subtyping rule, moving a type to a larger universe is marked by
an [explicit lift](pcuic/theories/PCUICAst.v#L278) in the term, with its own
[typing rules](pcuic/theories/PCUICTyping.v#L554). Cumulative inductive types,
as in Rocq [[FSCD 2018](#ref-fscd-2018)], are not supported yet.

### Records and projections

Records come with [primitive projections](pcuic/theories/PCUICAst.v#L309),
which Lean's structure projections are translated to. Together with eta for
records, this gives the usual definitional behaviour of structures in both
systems.

### Quotients

Lean's [quotient types](common/theories/Environment.v#L236) are supported, with
their two computation rules
([`Quot.lift`](pcuic/theories/PCUICCumulativitySpec.v#L1667) and
[`Quot.ind`](pcuic/theories/PCUICCumulativitySpec.v#L1682) applied to
`Quot.mk`).

### Features beyond CIC

Rocq4All supports Lean's native
[natural numbers](pcuic/theories/PCUICTyping.v#L598) and
[strings](pcuic/theories/PCUICTyping.v#L611), as well as Rocq's
[primitive types](pcuic/theories/PCUICTyping.v#L533).

## Metatheory

### Basic properties

The basic properties of the type theory, such as
[uniqueness of typing](pcuic/theories/PCUICAnnotatedTypingUnique.v#L133) (up
to conversion and explicit lifts) and the boundary lemmas (if `Γ ⊢ t : A` then
[`A` is a well-formed type](pcuic/theories/PCUICAnnotatedTypingBoundary.v#L109),
and [both sides of a conversion](pcuic/theories/PCUICAnnotatedCumulTyping.v#L195)
`Γ ⊢ t ≡ u : A` have type `A`), are direct to prove on the fully annotated
syntax.

### Normalisation

[Normalisation](pcuic/theories/Conversion/PCUICNormalCertificate.v#L1114) is
stated, for now, as the fact that every well-typed term can be put in
[deep normal form](pcuic/theories/Conversion/PCUICNormalCertificate.v#L965), as
in [[POPL 2027](#ref-popl-2027)].

### Injectivity

The conversion checker relies on two injectivity properties: injectivity of
[type constructors](pcuic/theories/Conversion/PCUICNormalInjectivity.v#L117)
(if `Π A B ≡ Π A' B'`, then `A ≡ A'` and `B ≡ B'`) and of
[neutral terms](pcuic/theories/Conversion/PCUICNormalInjectivity.v#L128) (two
convertible neutral terms have the same head and convertible arguments). We
follow [[FSCD 2025](#ref-fscd-2025)] in separating these injectivity
properties from normalisation: injectivity is what makes the checker correct,
while normalisation is only needed for termination.

### Conversion as comparison of normal forms

From normalisation and injectivity, we prove that conversion is equivalent to
the [comparison](pcuic/theories/Conversion/PCUICNormalForms.v#L326) of deep normal forms
([`certified_normal_comparison_iff_from_injectivity`](pcuic/theories/Conversion/PCUICNormalComparisonEquivalence.v#L122)):
two terms of type `A` are convertible if and only if their deep normal forms are
equal. These normal forms are eta-long: functions are eta-expanded at their
product type ([`dn_normal_fun`](pcuic/theories/Conversion/PCUICNormalCertificate.v#L419)) and
records at their record type
([`dn_normal_record`](pcuic/theories/Conversion/PCUICNormalCertificate.v#L522)), while a proof of a
proposition in `SProp` normalises to a form that depends only on its type
([`dn_normal_proof`](pcuic/theories/Conversion/PCUICNormalCertificate.v#L401)). Eta and proof
irrelevance thus reduce to a syntactic comparison.

### Logical relations

Normalisation and injectivity are currently assumed: they are hypotheses of
the theorems that use them. We plan to prove them using logical relations,
building on their mechanisations for Martin-Löf type theory
[[CPP 2024](#ref-cpp-2024); [FSCD 2026](#ref-fscd-2026)].

## Safe checkers

The checkers live in [`safechecker/theories`](safechecker/theories/README.md),
one directory per checker, each with its implementation, proofs and regression
tests. They run on Template syntax, the raw, unannotated terms exported by Rocq
and Lean, while their specifications are stated on the annotated PCUIC syntax:
a checker is *sound* when every term or environment it accepts is the erasure
of a well-typed annotated one, and *complete* when it accepts every such
erasure. All of them rely on the normalisation and injectivity assumptions
above, and take the guard checker as a parameter.

### Typed comparison

[`pcuic-typechecker`](safechecker/theories/pcuic-typechecker) compares two
well-typed PCUIC terms by weak-head reduction. Its main theorem
([`isconv_term_view_iff`](safechecker/theories/pcuic-typechecker/PCUICSafeConversionComplete.v#L54))
states that the comparison answers `true` exactly when the two terms are
convertible.

### Template conversion and cumulativity

[`template-cumulativity-checker`](safechecker/theories/template-cumulativity-checker)
compares Template terms
([`isconv_template_split`](safechecker/theories/template-cumulativity-checker/TemplateConversionRun.v#L33)),
using a lazy loop that exposes heads with constants kept opaque and unfolds
them only on demand. It also elaborates the explicit universe lifts that
cumulativity requires, with a soundness proof
([`template_cumul_sound`](safechecker/theories/template-cumulativity-checker/TemplateConversionCumulSound.v#L250)).

### Term and declaration checking

[`template-typechecker`](safechecker/theories/template-typechecker) infers and
checks the types of Template terms
([`infer_template_direct`](safechecker/theories/template-typechecker/TemplateDirectCheck.v#L1441)),
and checks inductive declarations. Type inference is proved sound
([`infer_template_direct_sound`](safechecker/theories/template-typechecker/TemplateDirectCheck.v#L1447))
and complete
([`infer_template_direct_guarded_complete`](safechecker/theories/template-typechecker/TemplateDirectCheckCompleteness.v#L1812)).
This directory also holds the comparison interface shared by the other
checkers ([`PCUICSafeConversion.v`](safechecker/theories/template-typechecker/PCUICSafeConversion.v)),
and a structural guard condition proved correct
([`structural_guard_checker_correct`](safechecker/theories/template-typechecker/GuardChecker/PCUICStructuralGuardCorrect.v#L88)).

### Nested positivity

[`nested-checker`](safechecker/theories/nested-checker) decides positivity for
blocks of nested inductive types
([`TemplateNestedPositivityChecker.v`](safechecker/theories/nested-checker/TemplateNestedPositivityChecker.v)),
with proofs of
[soundness](safechecker/theories/nested-checker/TemplateNestedPositivitySoundness.v#L658),
[completeness](safechecker/theories/nested-checker/TemplateNestedPositivityCompleteness.v)
and [termination](safechecker/theories/nested-checker/TemplateNestedPositivityTermination.v).

### Almost-untyped conversion

[`almost-untyped-template-checker`](safechecker/theories/almost-untyped-template-checker)
is the conversion used in production
([`untyped_conversion`](safechecker/theories/almost-untyped-template-checker/UntypedConversion.v#L489)).
It compares terms in a single context and carries almost no type information.
It is proved
[sound](safechecker/theories/almost-untyped-template-checker/UntypedConversionSoundness.v#L262)
and [complete](safechecker/theories/almost-untyped-template-checker/UntypedCompleteness.v#L214):
on two terms of the same type, it terminates and answers `true` exactly when
they are convertible.

### Environment checking

[`environment-checker`](safechecker/theories/environment-checker) checks whole
environments
([`check_template_kernel_environment`](safechecker/theories/environment-checker/TemplateDirectKernelEnvironment.v#L271)):
constants, mutual and nested inductive blocks, positivity, uniform parameters,
universe constraints and projections. It is proved
[sound](safechecker/theories/environment-checker/TemplateDirectKernelEnvironment.v#L292),
every accepted environment being the erasure of a well-formed one, and
[complete](safechecker/theories/environment-checker/TemplateDirectKernelCompleteness.v#L400).

### Pipeline

[`pipeline`](safechecker/theories/pipeline) connects the checker to the
exported files. The extracted entry point is proved sound
([`run_unified_main_sound`](safechecker/theories/pipeline/TemplateNestedExportPipeline.v#L72)),
and round-trip theorems show that a checked environment translates back to the
original (normalised) [Rocq](safechecker/theories/pipeline/TemplateRocqRoundtrip.v#L103) or
[Lean](safechecker/theories/pipeline/TemplateLeanRoundtrip.v#L639) declarations.

## Set-theoretic model

The type theory is proved consistent by interpreting it in set theory
([`setmodel`](setmodel/README.md)). Well-formed environments and typed terms
are interpreted in every model of an intuitionistic set theory with universes
([`IZFU`](setmodel/theories/Core/SetTheory.v#L22)), and variants of the
results hold with excluded middle and with choice. In a well-formed
environment, no closed term has type `forall P : SProp, P` or
`forall P : Prop, P`, and no closed term inhabits an inductive type without
constructors ([`ConsistencySig`](setmodel/theories/ConsistencySpec.v#L27)).
The same holds for the declarations of an environment a checker accepts
([`CheckerConsistencySig`](setmodel/theories/CheckerConsistencySpec.v#L20)).

The model is built in three layers, each depending only on the previous ones.

### Core model

The [core model](setmodel/README.md#layer-1-core-cic-without-inductive-types)
interprets terms and contexts, and proves that typing is sound for this
interpretation
([`model_sound_rec`](setmodel/theories/Core/ModelSound.v#L4587)). It is
parametrised by the positivity criterion and by the guard condition: it never
looks at a concrete one, and only requires an interpretation of every
inductive type, constructor, match and accepted block of fixpoints. Without
inductive types, these requirements are trivial, which gives consistency at
any guard ([`consistency_no_inductives`](setmodel/theories/Core/ModelNoInductives.v#L610)).

### Mutual inductive types

The [mutual layer](setmodel/README.md#layer-2-mutual-mutual-inductive-types-and-fixpoints)
interprets blocks of mutual inductive types and fixpoints, and discharges the
requirements of the core model. It remains generic in the positivity
criterion, asking only that it accepts positive constructors
([`PositivityShape`](setmodel/theories/Mutual/PositivityShape.v#L13)). It is
not generic in the guard: it only interprets structural fixpoints, so the guard
must be one that reduces to structural recursion and rejects cofixpoints
([`GuardShape`](setmodel/theories/Mutual/GuardShape.v#L12)). Under these
conditions, every well-formed environment of supported mutual blocks has a model
([`env_model_wf`](setmodel/theories/Mutual/ModelBlocks.v#L959)). The kernel's
structural guard
([`structural_guard_shape`](setmodel/theories/Mutual/Instance/GuardInst.v#L14))
and positivity criterion
([`pcuic_positivity_shape`](setmodel/theories/Mutual/Instance/PositivityInst.v#L10))
are then proved to be instances.

### Nested inductive types

The [nested layer](setmodel/README.md#layer-3-nested-nested-inductive-types)
reduces nested inductive types to mutual ones. Each nested block is compiled to
a mutual block, with one copy of the container's bodies for each nested
occurrence ([`mvp_compile`](setmodel/theories/Nested/NestedMvpCompile.v#L4334)),
which the mutual layer interprets. This gives a model of every environment
whose nested blocks the compiler accepts
([`nested_env_model`](setmodel/theories/Nested/ModelNestedEnv.v#L1282)), and
consistency for these environments
([`checked_consistency_gen`](setmodel/theories/Nested/NestedEnvConsistency.v#L47)).

### Current limits

The [supported fragment](setmodel/README.md#known-limits) excludes, among
others, cofixpoints, primitive values, and axioms other than a list of safe
ones. Acceptance of real environments with nested blocks is still incomplete,
and the theorems are stated at the structural guard, whereas the extracted
checker currently runs without a guard condition.

## Verified import and export

A checker is only as trustworthy as the way it reads its input. We follow the
guideline of verified checkers built with CakeML
[[TACAS 2021](#ref-tacas-2021)]: the correctness theorem is stated on the input
file itself, not on an abstract syntax tree, so the parser is part of the
verified code, and the meaning of a file is fixed by a verified printer that
the parser inverts.

### The file format

Rocq and Lean environments are exchanged in the `rocq4all` dialect of
lean4export's NDJSON format. The format is defined by the printer and the
parser written in Rocq, about which the round-trip theorems below are proved;
[`export/FORMAT.md`](export/FORMAT.md) describes it in prose for writers of
other tools.

### Round trips

Printing an environment and parsing the result gives the environment back, up
to the representation of its universe sets
([`parse_print_env_canon`](export/theories/ExportJsonEnv.v#L883)). Hence
printing is injective
([`print_env_injective`](export/theories/ExportJsonEnv.v#L997)), and anything
the parser accepts reads back the same once printed again
([`parse_print_parse`](export/theories/ExportJsonEnv.v#L1317)). The same holds
for files containing a single term
([`parse_print_term_file`](export/theories/ExportJsonTerm.v#L1878)), and down
to the JSON layer ([`parse_print_json`](export/theories/ExportJson.v#L842)).

### One entry point for both systems

The [unified import](export/theories/ImportUnified.v#L125) detects the dialect
of a file: a Rocq file is parsed directly
([`import_env_rocq`](export/theories/ImportUnified.v#L131)), and a Lean export
is parsed and then translated
([`import_env_lean`](export/theories/ImportUnified.v#L142)). No file is
accepted by both parsers
([`dialects_disjoint`](export/theories/ImportUnified.v#L102)).

### Back-translation

After checking, the environment is translated back to the system it came from.
This translation is injective: up to erasure for Rocq
([`rocq_back_inj`](export/theories/DialectSpec.v#L158)), and declaration by
declaration for Lean ([`lean_back_inj`](export/theories/LeanBackInj.v#L1405)), and the round-trip
theorems of the [pipeline](#pipeline) show that it gives back the normalised
input. Together with the soundness of the extracted entry point
([`run_unified_main_sound`](safechecker/theories/pipeline/TemplateNestedExportPipeline.v#L72)),
acceptance of a file means that the declarations it contains are those of a
well-formed environment.

## Layout

| Directory | Content |
|---|---|
| `utils`, `common` | Shared libraries, universes and environments |
| `template` | Template syntax, quoting plugin, and PCUIC translations; see its [README](template/README.md) |
| `pcuic` | Annotated syntax, typing, typed conversion and the normal-form developments |
| `safechecker` | Executable conversion and type checking with soundness and completeness proofs; see its [README](safechecker/theories/README.md) |
| `setmodel` | A set model of the kernel: consistency for the structural guard; see its [README](setmodel/README.md) and [NOTICE](setmodel/NOTICE) for the vendored ZF library (CC-BY-4.0) |
| `export` | The NDJSON export format: verified JSON layer, `rocq4all` dialect, Lean reader and translation; see [FORMAT.md](export/FORMAT.md) |
| `pipeline` | The extracted import, check, print executable and its tests |
| `tools` | The Lean importer and build helpers |

Inside `safechecker/theories`, implementations and their proofs are grouped into
`pcuic-typechecker`, `template-cumulativity-checker`, `template-typechecker`, `nested-checker`,
`almost-untyped-template-checker` and `environment-checker`, with checker-facing
`pipeline` proofs. Shared PCUIC helpers live in `pcuic/theories`, Template bridge
helpers in `template/translation`, and `PartialFixpoint` in `utils/theories`. The
[checker directory guide](safechecker/theories/README.md#checker-directories)
describes the entry points and dependencies. Checker modules retain their logical
namespaces; shared helpers use the namespaces of their owning projects.

## Building

The development needs:

- Rocq from the `master` branch, with OCaml 4.14;
- [Equations](https://github.com/mattam82/Coq-Equations) from its `main` branch.

The build includes the [Rocq4All adaptation of rocq-partial](utils/partial).

```sh
opam pin add -n rocq-equations git+https://github.com/mattam82/Coq-Equations.git#main
opam install rocq-equations

./configure.sh local
make -j 4
```

`make checktodos` fails on any admitted proof. `make checkclosure` reports
statements that are proved somewhere and still assumed elsewhere.

`make all` compiles every registered theory, including the quoting-plugin
tests, both checkers, and the set model. It also runs `make check-build-coverage`,
which rejects unregistered Rocq sources, duplicate or missing manifest entries,
and projects omitted from the root build.

`make -j 4 all-local` additionally builds the extracted pipeline executables
and the optional conversion proof benchmarks. This needs `ocamlfind` and
`rocq-runtime.kernel`. Afterward, `python3 tools/check-build-coverage.py --built --local`
checks that every selected source has a successful build artifact matching its
current contents. Omit `--local` to check just the default theory build.
Runtime pipeline tests are separate: `make -C pipeline test`.
`make ci` builds `all-local` and verifies its source coverage and build artifacts.

The two Rocq adapters under `tools/lean-arena-pipeline` require the external
arena/extraction-plugin setup described in its [README](tools/lean-arena-pipeline/README.md).
They are explicitly accounted for by the coverage check and are outside both
local build targets.

`./configure.sh` records the Rocq it finds on `PATH` (`ROCQBIN` in
`Makefile.conf`), and `make` then builds with that Rocq whatever the shell's
`PATH` says: the generated makefiles, the compiled libraries and the quoting
plugin all depend on one Rocq version (rocq-dev, 9.4+alpha), and `make all`
fails fast with a message if another one is selected. To change the Rocq,
put it on `PATH` and rerun `./configure.sh local`.

After pulling changes that add subprojects, rerun `./configure.sh local` before
building. In particular, `export/_RocqProject` must contain the binding
`-R ../utils/theories MetaRocq.Utils`. Configuring without `local` selects the
global mode, which expects dependency libraries to be installed; it does not
use the sibling source directories.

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

## References

- <a id="ref-assaf-2015"></a>[Assaf 2015] Ali Assaf. [A framework for defining computational higher-order logics](https://pastel.hal.science/tel-01235303). PhD thesis, École polytechnique, 2015.
- <a id="ref-fscd-2018"></a>[FSCD 2018] Amin Timany and Matthieu Sozeau. [Cumulative Inductive Types in Coq](https://inria.hal.science/hal-01952037v1). *FSCD 2018*.
- <a id="ref-popl-2020"></a>[POPL 2020] Matthieu Sozeau, Simon Boulier, Yannick Forster, Nicolas Tabareau and Théo Winterhalter. [Coq Coq Correct! Verification of Type Checking and Erasure for Coq, in Coq](https://doi.org/10.1145/3371076). *POPL 2020*.
- <a id="ref-tacas-2021"></a>[TACAS 2021] Yong Kiam Tan, Marijn J. H. Heule and Magnus O. Myreen. [cake_lpr: Verified Propagation Redundancy Checking in CakeML](https://doi.org/10.1007/978-3-030-72013-1_12). *TACAS 2021*.
- <a id="ref-tcs-2022"></a>[TCS 2022] Marc Bezem and Thierry Coquand. [Loop-checking and the uniform word problem for join-semilattices with an inflationary endomorphism](https://doi.org/10.1016/j.tcs.2022.01.017). *Theoretical Computer Science* 913, 2022.
- <a id="ref-popl-2023"></a>[POPL 2023] Loïc Pujet and Nicolas Tabareau. [Impredicative Observational Equality](https://hal.science/hal-03857705). *POPL 2023*.
- <a id="ref-cpp-2024"></a>[CPP 2024] Arthur Adjedj, Meven Lennon-Bertrand, Kenji Maillard, Pierre-Marie Pédrot and Loïc Pujet. [Martin-Löf à la Coq](https://doi.org/10.1145/3636501.3636951). *CPP 2024*.
- <a id="ref-esop-2024"></a>[ESOP 2024] Loïc Pujet and Nicolas Tabareau. [Observational Equality Meets CIC](https://hal.science/hal-04535982). *ESOP 2024*.
- <a id="ref-fscd-2025"></a>[FSCD 2025] Meven Lennon-Bertrand. [What Does It Take to Certify a Conversion Checker?](https://doi.org/10.4230/LIPIcs.FSCD.2025.27) *FSCD 2025*.
- <a id="ref-fscd-2026"></a>[FSCD 2026] Josselin Poiret, Kenji Maillard and Nicolas Tabareau. [Divide and Check: Logical Relations, No Algorithms Attached](https://doi.org/10.4230/LIPIcs.FSCD.2026.26). *FSCD 2026*.
- <a id="ref-lics-2026"></a>[LICS 2026] Thiago Felicissimo, Yann Leray, Loïc Pujet, Nicolas Tabareau, Éric Tanter and Théo Winterhalter. [Definitional Proof Irrelevance Made Accessible](https://hal.science/hal-05474391). *LICS 2026*.
- <a id="ref-popl-2027"></a>[POPL 2027] Thiago Felicissimo, Rafael Bocquet, Kenji Maillard, Nicolas Tabareau, Éric Tanter and Théo Winterhalter. [Consolidating Equality in a Proof Irrelevant Universe](https://inria.hal.science/hal-05688985). *POPL 2027*, to appear.
- <a id="ref-sterin-2026"></a>[Stérin 2026] Tristan Stérin. [In search of falsehood](https://tristan.st/blog/in_search_of_falsehood). Blog post, March 2026.
- <a id="ref-moura-2026a"></a>[de Moura 2026a] Leonardo de Moura. [Postmortem for Kernel Soundness Bug #14576](https://leodemoura.github.io/blog/2026-8-1-postmortem-for-kernel-soundness-bug-14576/). Blog post, August 2026.
- <a id="ref-moura-2026b"></a>[de Moura 2026b] Leonardo de Moura. [Postmortem for the Kernel Soundness Bug Hunt](https://leodemoura.github.io/blog/2026-8-24-postmortem-for-the-kernel-soundness-bug-hunt/). Blog post, August 2026.
