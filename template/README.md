# Template syntax, quotation and PCUIC translation

The `translation` directory contains the PCUIC translation, occurrence and
variance proofs, and their regression tests. Both parts build with `make template`;
the logical namespaces remain `MetaRocq.Template` and `MetaRocq.TemplatePCUIC`.

The unannotated syntax is recovered from
[MetaRocq commit c8cd46054518193103c3bb33aa6e15c7f489e72c](https://github.com/MetaRocq/metarocq/tree/c8cd46054518193103c3bb33aa6e15c7f489e72c),
on its `9.1` branch, under the MIT license:

- `template/theories/Ast.v`: terms, predicates, branches, `mkApps`,
  lifting, substitution, closedness and universe substitution.
- `common/theories/BasicAst.v`: unannotated fixpoint and context records.
- `common/theories/Environment.v`: declaration and environment records.
- `template/theories/AstUtils.v`: application helpers.

The local files are `theories/TemplateBasicAst.v`, `theories/Ast.v` and
`theories/AstUtils.v`. Names, relevance, sorts, universe declarations and
retroknowledge use the shared definitions of this repository. The environment
records are concrete syntax and do not use the annotated PCUIC `Term` functor.

## Inversion indices

A Template predicate has one field upstream does not: `pinvert : option (list
term)`, the indices of the scrutinee's type, as Rocq stores them in a
`CaseInvert` match, the matches it reduces by definitional UIP. They live where
the parameters do, outside the predicate's binders, and every structural
operation on terms treats them like the parameters. The quoter fills the field
exactly when Rocq's match is a `CaseInvert` one, and the translation from PCUIC
always fills it with the predicate's `pindices`. The direct conversion checker
instantiates a singleton guard's motive at these indices, so it never infers
the type of the proof it eliminates; elaboration ignores the field and
recomputes the indices.

## Universe representation

Upstream universe instances are lists of levels and its array constructor takes
one level. This fork's instances are lists of algebraic universes; its primitive
arrays also carry an algebraic universe. The recovered AST retains that shared
representation, including `tArray : Universe.t -> ...`. Universe substitution
and closedness use the corresponding algebraic universe operations.

## The quoting plugin

The kernel quotation plugin is included again, in `src/`, recovered from this
repository's own history (it was removed with the extraction machinery in
commit `05f8f87c`). It gives the commands the checker's input comes from:

```rocq
From MetaRocq.Template Require Import Loader.
MetaRocq Quote Definition quoted_zero := 0.
MetaRocq Quote Recursively Definition quoted_nat := nat.
```

`Quote Recursively` returns an `Ast.Env.program`, whose first component is the
`Ast.Env.global_env` that `check_template_environment` takes, so the plugin and
the checker meet with nothing in between. `theories/QuoteTests.v` is what
checks the OCaml side: it quotes terms, inductives with parameters and indices,
a record with primitive projections, and a match reduced by definitional UIP
together with an ordinary one, and typechecks the results against this tree's
AST.

What had to be ported, beyond restoring the files:

- the plugin targets the UNANNOTATED records, `TemplateBasicAst.context_decl`
  and `TemplateBasicAst.def`, not the sort-carrying ones of
  `common/theories/BasicAst.v`. Those are the annotated syntax, which is what
  the elaborator produces, not what it reads;
- a universe CONTEXT binds levels, so it is quoted with a `LevelInstance.t`,
  a list of levels, while a term's universe instance stays an `Instance.t`, a
  list of algebraic universes, as described above;
- `allowed_eliminations` is this fork's: `IntoSProp`, `IntoProp`
  and `IntoAny`, so a squashed inductive in `Prop` maps to `IntoProp` and a
  `Set` sorted one to `IntoAny`;
- `PropLevel` is gone, the sorts having taken over `Prop` and `SProp`; the
  quoter never built a prop level, Rocq's own levels having none either;
- unquoting a template polymorphic inductive is refused: Rocq's entry now
  carries a universe context and a default instance that a quoted entry does
  not record. Quoting one is unaffected;
- `mind_body_to_entry`, which rebuilt an inductive ENTRY from a quoted
  inductive body, is gone with the trimmed `AstUtils`, so `tmMkInductive'` and
  `tmInductive'` are gone with it. `tmMkInductive` on an entry still works.

The rest of the port is Rocq API drift: `Univ.Constraints` is
`Univ.UnivConstraints`, a universe context's names are a `bound_names` record,
its constraints are a `PConstraints.t` pair, and the opaque accessor comes from
`Library.indirect_accessor`.

## Build

From the repository root, after `./configure.sh local`:

```sh
make template
```

That builds the syntax library and then the plugin. The plugin is found
through findlib, so building `template` or `safechecker` by hand needs
`OCAMLPATH` to contain this directory, which the root `Makefile` sets.

Import the syntax with:

```rocq
From MetaRocq.Template Require Import Ast AstUtils.
```

and the commands with:

```rocq
From MetaRocq.Template Require Import Loader.
```
