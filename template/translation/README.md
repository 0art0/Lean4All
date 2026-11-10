# PCUIC to Template Rocq

[`PCUICToTemplate.v`](PCUICToTemplate.v) translates the fully annotated PCUIC syntax to the
unannotated Template syntax. The term translation is `PCUICToTemplate.trans`.
It follows the structure of
[upstream PCUICToTemplate.v](https://github.com/MetaRocq/metarocq/blob/c8cd46054518193103c3bb33aa6e15c7f489e72c/template-pcuic/translationToTemplate.v).

[TemplateSyntaxEquality](TemplateSyntaxEquality.v) provides Template syntax
comparisons, and [TemplateEnvWalk](TemplateEnvWalk.v) connects Template inputs
with PCUIC environments. Both share this project's `MetaRocq.TemplatePCUIC`
namespace and build after the quotation plugin.

## What the translation retains and removes

| PCUIC data | Template representation |
| --- | --- |
| Products | Binder, domain and codomain; stored sorts removed |
| Lambdas | Binder, domain and body; codomain annotation and stored sorts removed |
| Lets | Binder, value, declared type and body; result type and stored sort removed |
| Binary applications | `mkApps` with one translated argument; adjacent applications flatten |
| Applied inductives and constructors | Bare head applied with `mkApps` to all translated arguments |
| Cases | Universe instance, parameters, return term and branch bodies retained; contexts become binder-name lists; stored indices and return sort removed |
| Projections | Projection and scrutinee retained; instance, parameters and stored sort removed |
| Fixpoints and cofixpoints | Names, types, bodies, recursive argument and selected component retained; stored sorts removed |
| Primitives | Native values retained; array contents, default and element type translated |
| Context declarations | Name, optional body and type retained; stored sort removed |
| Global declarations | All term fields translated; extra projection and inductive-type sorts removed |

Binder relevance and both propositional sort nodes are retained. This translation
erases typing annotations and preserves proof terms.

The targets retain the fork's algebraic universe representation, as described in
[`../README.md`](../README.md).

## Environments and mutual inductives

The public entry points also include `trans_local`, `trans_global_env`,
`trans_global` for extended environments, and `trans_program` for quoted
programs. Environment and program translations return an option: completed
inductive permissions are exported, while temporary arity declarations with
absent metadata are rejected. Successful translations preserve declaration
order, global universe constraints, declaration universe metadata and
retroknowledge. Term and local-context translation remain total.

Constructor declarations need an additional change: this PCUIC syntax names
inductives in the current mutual block; Template binds their arities. The
translator inserts those arities below the local binders and replaces references
to the current block by de Bruijn indices in reverse block order. It adjusts
constructor argument contexts and indices at their parameter and argument
depths. `trans_constructor_body` takes the block name, block size and parameter
context length; `trans_global_decls` obtains these from the declaration.

`trans_mkApps` proves that every annotated PCUIC application spine becomes a
Template application spine. The translation is syntactic; no typing or reduction
preservation theorem is provided here.

## Build and use

From the repository root, after `./configure.sh local`:

```sh
make template
```

The root `make` also builds the syntax, translation and regression examples.

```rocq
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Check trans.
Check trans_program.
```

`PCUICToTemplateTests.v` checks application flattening, constructors, inductives,
binders, cases, projections, fixpoints, arrays, constants, local contexts, case
lifting and mutual-block binding offsets.
