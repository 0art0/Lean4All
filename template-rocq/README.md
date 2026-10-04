# Template Rocq syntax

The unannotated syntax is recovered from
[MetaRocq commit c8cd46054518193103c3bb33aa6e15c7f489e72c](https://github.com/MetaRocq/metarocq/tree/c8cd46054518193103c3bb33aa6e15c7f489e72c),
on its `9.1` branch, under the MIT license:

- `template-rocq/theories/Ast.v`: terms, predicates, branches, `mkApps`,
  lifting, substitution, closedness and universe substitution.
- `common/theories/BasicAst.v`: unannotated fixpoint and context records.
- `common/theories/Environment.v`: declaration and environment records.
- `template-rocq/theories/AstUtils.v`: application helpers.

The local files are `theories/TemplateBasicAst.v`, `theories/Ast.v` and
`theories/AstUtils.v`. Names, relevance, sorts, universe declarations and
retroknowledge use the shared definitions of this repository. The environment
records are concrete syntax and do not use the annotated PCUIC `Term` functor.

## Universe representation

Upstream universe instances are lists of levels and its array constructor takes
one level. This fork's instances are lists of algebraic universes; its primitive
arrays also carry an algebraic universe. The recovered AST retains that shared
representation, including `tArray : Universe.t -> ...`. Universe substitution
and closedness use the corresponding algebraic universe operations.

This is the syntax library. Kernel quotation and unquotation plugins are not
included.

## Build

From the repository root, after `./configure.sh local`:

```sh
make template-rocq
```

Import it with:

```rocq
From MetaRocq.Template Require Import Ast AstUtils.
```
