# Rocq4All

Rocq4All is a verified type checker for the type theories of
[Lean](https://lean-lang.org/) and [Rocq](https://rocq-prover.org/),
developed in Rocq on top of a fork of
[MetaRocq](https://github.com/MetaRocq/metarocq) [[Sozeau et al. 2020](#ref-popl-2020); [Sozeau et al. 2025](#ref-jacm-2025)].

## Team

### Coordination

[Nicolas Tabareau](https://tabareau.fr/)

### Scientific contributors

[Arthur Adjedj](https://arthur-adjedj.github.io/),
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

## Overview

Proof assistants such as Rocq and Lean ultimately trust a small kernel: the
type checker that validates every proof. Recent soundness bugs have shown that
these kernels, and the theories they implement, deserve more scrutiny
[[Stérin 2026](#ref-sterin-2026); [de Moura 2026a](#ref-moura-2026a);
[de Moura 2026b](#ref-moura-2026b)]. Rocq4All answers the question *who checks
the checker?* with a type checker whose specification, implementation and
correctness proofs are all developed in Rocq.

Lean now ships with several independent kernels that can recheck a library,
among them [con-leche](https://github.com/leanprover/con-leche), a checker
written in Lean and proven consistent: every environment it accepts has a
model in set theory [[de Moura 2026c](#ref-moura-2026c)]. A proof of this kind
is about what the checker accepts. It says nothing about what the checker
rejects: a consistent checker may refuse a perfectly valid proof, and the
theorem cannot detect it.

This is not a theoretical concern. Lean's definitional equality was not
transitive [[Carneiro 2019](#ref-carneiro-2019)], and neither was the conversion
check of the Lean kernel nor that of con-leche: two terms could each be
convertible to a third without being recognised as convertible to each other,
so valid proofs could be rejected. Making conversion decidable and transitive
is a goal of the
[Lean kernel logic renovation](https://github.com/leanprover/lean4/issues/14977)
led by [Arthur Adjedj](#scientific-contributors), whose changes to η, proof
irrelevance and level comparison were merged in December 2026 for Lean 4.38
and ported to con-leche shortly after. Yet con-leche was already proven consistent, and nothing in
that theorem could reveal the problem. The situation is the same as in program
verification: proving that a program is memory safe guarantees that it never
corrupts memory, not that it computes what it is supposed to compute.
Consistency is the memory safety of a checker; only a specification, together
with soundness and completeness, says that it checks the right thing.

The only way to avoid this pitfall is to have a reference specification of the
type theory, independent of any implementation, and a proof that the checker
is **sound**, never accepting an invalid proof, and **complete**, never
rejecting a valid one, with respect to it. This is what Rocq4All
provides, and the consistency of its specification is itself proven in a set
model. The same development covers the variants of the theory used by Lean
and by Rocq.

Completeness also changes what an optimisation costs. Without it, every
optimisation added to a checker is a risk that has to be managed by testing
against the reference kernel, so optimisations tend to stay conservative.
Since every pass of Rocq4All must preserve the completeness theorem, we can
apply aggressive optimisations, such as lazy unfolding, sharing of
intermediate results, comparison at native operations or shortcuts validated
by a certified conversion, and still be sure that nothing is lost. The
optimised checker accepts exactly the proofs the specification accepts.

Finally, a clear specification is what makes it possible to extend the kernel
without fear. Features such as η rules, proof irrelevance or new forms of
inductive types interact in subtle ways, and without a specification, each
addition can only be judged by how the implementation happens to behave. With
one, an extension is first stated as new typing rules, its consistency is
checked by extending the set model, and the checker is then proven sound and
complete for the extended theory. Interactions with existing features show up
as failing proofs rather than as soundness bugs found after release.

## Technical overview

The development follows four steps:

1. Start from a fully annotated, "paranoid" presentation of the type theory
   [[Pujet and Tabareau 2023](#ref-popl-2023); [Pujet and Tabareau 2024](#ref-esop-2024);
   [Felicissimo et al. 2026](#ref-lics-2026); [Felicissimo et al. 2027](#ref-popl-2027)], in which typed
   conversion is syntax-directed and the metatheory is straightforward to
   establish ([`pcuic`](pcuic)).
2. Prove consistency with a model in set theory ([`setmodel`](setmodel)).
3. Show that declarative conversion is equivalent to comparing typed, η-long
   normal forms ([`pcuic/theories/Conversion`](pcuic/theories/Conversion)),
   then move to a much less annotated syntax checked by bidirectional typing
   ([`safechecker/theories/template-typechecker`](safechecker/theories/template-typechecker)).
4. Derive an efficient checker, with optimisations justified by invariants
   proven on the annotated syntax ([`safechecker`](safechecker)).

The resulting checker is proven both **sound** (it never accepts an ill-typed
term) and **complete** (it never rejects a well-typed one), so every
optimisation is guaranteed to accept exactly the same terms as before. It is
modular enough to cover the variants of the theory used by Rocq and Lean.
The checker is extracted to OCaml, and the same extracted program checks
developments from both systems, which it reads from the files they export (see
[Verified import and export](#verified-import-and-export)). On the Lean side,
it reads the export files produced by lean4export and checks all of
[Mathlib](https://github.com/leanprover-community/mathlib4) and
[CSLib](https://github.com/leanprover/cslib). On the Rocq side, it reads the
files produced by Rocq4All's own export plugin, in the same format, and checks
Rocq4All's own proofs of soundness and completeness, except for the guard
condition: the development uses the [Equations](https://rocq-prover.github.io/equations/) plugin, whose generated fixpoints
need more than the structural guard, so this self-check currently runs with an
unsafe guard. Justifying Rocq's full guard condition is still ongoing research
[[Lamiaux et al. 2027](#ref-cpp-2027)]; see
[Fixpoints and the guard condition](#fixpoints-and-the-guard-condition). Larger Rocq libraries are
out of reach for now, because the checker does not yet support two features of
Rocq that they rely on:
[template polymorphism](https://rocq-prover.org/doc/master/refman/addendum/universe-polymorphism.html#template-polymorphism)
and the [cumulativity](https://rocq-prover.org/doc/master/refman/language/cic.html#subtyping-rules)
of `Prop` into `Type` (`Prop ≤ Type`). The verified erasure and extraction of
MetaRocq [[Sozeau et al. 2020](#ref-popl-2020); [Sozeau et al. 2025](#ref-jacm-2025)] have not been ported to Rocq4All yet
either.

Rocq4All is the only checker with an extra translation step.
This is because its kernel uses its own syntax, which is more general than Lean's (*e.g.,* Lean's eliminators become `fix`/`match`).
A checker written just for Lean would avoid this overhead, but we prefer to pay for the translation and keep a single unified checker.

In the table below, Rocq4All (safe) is the checker obtained by direct extraction to OCaml, which is significantly slower for now. Rocq4All (fast) further improves the extracted code with aggressive caching and optimised data structures; proving these optimisations correct is work in progress. Both executables check structural recursion on Lean input by default. The [set model](#set-theoretic-model) justifies the core [structural guard](#fixpoints-and-the-guard-condition) under its typing obligations. The additional nested cases still need a general typing certificate.

<figure class="checker-performance" aria-labelledby="checker-performance-title">
<figcaption id="checker-performance-title">Performance of kernel checkers</figcaption>
<div class="checker-performance-scroll" role="region" aria-label="Kernel checker performance comparison" tabindex="0">
<table>
<thead><tr><th scope="col">Library</th><th scope="col">Checker</th><th scope="col">Total time</th><th scope="col">Parsing</th><th scope="col">Translation</th><th scope="col">Checking</th></tr></thead>
<tbody>
<tr><th scope="row">CSLib</th><td>Lean kernel</td><td>8m42s</td><td>1m22s</td><td>—</td><td>7m20s</td></tr>
<tr><th scope="row"><span class="checker-library-repeat">CSLib</span></th><td>con-leche</td><td>4m39s</td><td>14s</td><td>—</td><td>4m25s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">CSLib</span></th><td>Rocq4All (fast)</td><td>20m4s</td><td>1m13s</td><td>6m46s</td><td>12m4s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">CSLib</span></th><td>Rocq4All (safe)</td><td>2h35m14s</td><td>2m15s</td><td>8m47s</td><td>2h24m12s</td></tr>
<tr class="checker-performance-group"><th scope="row">Mathlib</th><td>Lean kernel</td><td>45m14s</td><td>3m42s</td><td>—</td><td>41m29s</td></tr>
<tr><th scope="row"><span class="checker-library-repeat">Mathlib</span></th><td>con-leche</td><td>15m9s</td><td>34s</td><td>—</td><td>14m34s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">Mathlib</span></th><td>Rocq4All (fast)</td><td>49m59s</td><td>2m36s</td><td>17m13s</td><td>30m9s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">Mathlib</span></th><td>Rocq4All (safe)</td><td colspan="4" class="checker-pending">benchmark in progress</td></tr>
<tr class="checker-performance-group"><th scope="row"><abbr class="explained-term" title="Generalized Riemann Hypothesis" tabindex="0">GRH</abbr></th><td>Lean kernel</td><td>46m33s</td><td>2m36s</td><td>—</td><td>42m47s</td></tr>
<tr><th scope="row"><span class="checker-library-repeat">GRH</span></th><td>con-leche</td><td>13m6s</td><td>25s</td><td>—</td><td>12m42s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">GRH</span></th><td>Rocq4All (fast)</td><td>36m24s</td><td>1m26s</td><td>11m34s</td><td>23m24s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">GRH</span></th><td>Rocq4All (safe)</td><td colspan="4" class="checker-pending">benchmark in progress</td></tr>
</tbody>
</table>
</div>
<p class="checker-performance-note"><strong>Setup:</strong> One worker, full unfiltered export of each library. The <a href="tools/benchmarks/unified-fast-20261217/README.md">17 Dec 2026 fast runs</a> used one executable with the default Lean structural guard.</p>
<div class="checker-performance-note"><strong>Library versions:</strong>
<ul>
<li><strong>CSLib and Mathlib:</strong> Rocq4All (fast) used Lean 4.37.0-nightly-2026-11-17 exports from downstream-lean4 <code>b0acc7a5e</code>. The other measurements used the tools available on 10 Dec 2026.</li>
<li><strong>GRH:</strong> Lean 4.35.0, con-leche at commit <a href="https://github.com/leanprover/con-leche/commit/ac26ce1b1888592fb5677145bd033836deb19835"><code>ac26ce1b</code></a> (30 Nov 2026), Rocq4All in its fast LN configuration.</li>
</ul>
</div>
</figure>

## Related work: verified kernels

<figure class="checker-guarantees" aria-labelledby="checker-guarantees-title">
<figcaption id="checker-guarantees-title">Lean and Rocq kernels and their guarantees</figcaption>
<div class="checker-guarantees-scroll" role="region" aria-label="Lean and Rocq kernels and their guarantees comparison" tabindex="0">
<table>
<thead><tr><th scope="col">Checker</th><th scope="col">Language</th><th scope="col">Specification</th><th scope="col">Consistency</th><th scope="col">Soundness</th><th scope="col">Completeness</th></tr></thead>
<tbody>
<tr><th scope="row">Lean kernel</th><td>Lean</td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td></tr>
<tr><th scope="row">Rocq kernel</th><td>Rocq</td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td></tr>
<tr><th scope="row"><a href="https://github.com/digama0/lean4lean">Lean4Lean</a></th><td>Lean</td><td>partial¹</td><td><span class="checker-status" aria-label="No">✕</span></td><td>partial¹</td><td><span class="checker-status" aria-label="No">✕</span></td></tr>
<tr><th scope="row">con-leche</th><td>Lean</td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td></tr>
<tr><th scope="row"><a href="https://github.com/intgrah/metalean">MetaLean</a></th><td>Lean</td><td>partial²</td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="No">✕</span></td></tr>
<tr><th scope="row"><a href="https://github.com/MetaRocq/metarocq">MetaRocq</a></th><td>Rocq</td><td>partial³</td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="Yes">✓</span>³</td></tr>
<tr><th scope="row"><strong>Rocq4All</strong></th><td>Lean and Rocq</td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="Yes">✓</span>⁴</td><td><span class="checker-status" aria-label="Yes">✓</span>⁴</td></tr>
</tbody>
</table>
</div>
<p class="checker-guarantees-note">¹ Lean4Lean does not yet specify inductive types, and its soundness proof is work in progress.</p>
<p class="checker-guarantees-note">² MetaLean does not specify nested inductive types.</p>
<p class="checker-guarantees-note">³ MetaRocq does not specify extensional rules, such as η for functions, because its conversion is untyped. Its completeness assumes strong normalisation.</p>
<p class="checker-guarantees-note">⁴ Rocq4All's soundness and completeness rely on normalisation and on the injectivity of type constructors, which are currently assumed (see <a href="#metatheory">Metatheory</a>).</p>
</figure>

### MetaRocq

[MetaRocq](https://github.com/MetaRocq/metarocq) started in 2017 at Inria, led
by Matthieu Sozeau with several colleagues. Its goal is ambitious: a type
checker for Rocq that is certified correct in Rocq itself. The project reached
a first milestone at POPL'20 [[Sozeau et al. 2020](#ref-popl-2020)]. However, some of
its early design decisions turned out to be limiting, and the codebase had
grown large enough that revisiting them by hand was a daunting prospect.
Rocq4All builds directly on MetaRocq and revisits those decisions in light of
recent advances in the metatheory of proof assistants.

### Lean4Lean

[Lean4Lean](https://github.com/digama0/lean4lean) is MetaRocq's younger
sibling, started by Mario Carneiro in 2023. Its goal is mostly the same: a type
checker for Lean, written and verified in Lean itself. Progress has been
slower, however, largely because Lean's metatheory was less well understood
than Rocq's at the time. For instance, Carneiro [[2019](#ref-carneiro-2019)] showed in his thesis that
Lean's definitional equality was undecidable.
As a result, although Lean4Lean already provides a working type checker, which
now ships with Lean [[de Moura 2026c](#ref-moura-2026c)], its full
certification is still ongoing: for instance, its specification does not yet
cover inductive types. Likewise, the consistency of Lean's type theory is
proven in Carneiro's thesis using a set-theoretic model, but only on paper:
this model has not been mechanised in Lean4Lean.

### con-leche

[con-leche](https://github.com/leanprover/con-leche), which also ships with
Lean [[de Moura 2026c](#ref-moura-2026c)], is a reimplementation of Lean's
type checker that is proven consistent: every term it accepts has a valid
interpretation in a set-theoretic model, so it can never accept a proof of
`False`. Consistency is weaker than soundness. Soundness would mean that every
accepted term is well-typed according to a specification of Lean's type
theory, and con-leche has no such specification. The model-theoretic guarantee
still constrains AI-assisted and manual performance optimisations, but
compatibility with Lean's reference implementation is validated empirically
against libraries like Mathlib and CSLib rather than proven. Optimisations
therefore preserve consistency, but they cannot formally guarantee soundness
or completeness, nor rule out regressions on previously accepted proofs.

### MetaLean

[MetaLean](https://github.com/intgrah/metalean) is a more recent initiative by
Jeremy Chen. It combines Carneiro's work on the type theory of Lean with a new
theoretical result, *Definitional Inversion, without Normalisation*
[[Carneiro et al. 2027](#ref-carneiro-et-al-2027)], to be presented at
POPL'27. The project targets an idealised version of Lean's type theory, which in particular
leaves out nested inductive types. Its type checker is proven
sound, but not complete: it never accepts an ill-typed term, but it may reject
some well-typed ones. MetaLean cannot be used in its current version
(v4.36.0-rc2) to check full CSLib or Mathlib.

## The type theory

### Universes

Universe levels are fully [algebraic](common/theories/Universes.v#L405):
successor and `max` may appear anywhere and cumulativity is supported. Universe checking relies on a refinement of
the algorithm of Bezem and Coquand [[2022](#ref-tcs-2022)],
[fully formalised](common/theories/LoopChecking) by Matthieu Sozeau. This
presentation subsumes both Lean's and Rocq's universe hierarchies.

### Typed conversion

Unlike in MetaRocq, [conversion](pcuic/theories/PCUICCumulativitySpec.v#L1176)
is typed. [Typing](pcuic/theories/PCUICTyping.v#L366) and conversion are then
mutually defined, which is usually a major bottleneck when formalising the
metatheory. Specifying them together as a nested inductive type avoids much of
this extra work.

Typed conversion is needed to support extensionality rules such as η for
records: the untyped presentation of MetaRocq blocked their formalisation for
several years.

### Typing

The typing rules follow our recent paper [[Felicissimo et al. 2027](#ref-popl-2027)], on top
of MetaRocq's original specification. The main additions are:

- `SProp`, the universe of definitionally proof-irrelevant propositions
  ([`conv_PI`](pcuic/theories/PCUICCumulativitySpec.v#L1697));
- an equality type in `SProp` that can be eliminated into any motive
  ([`check_sprop_elimination`](common/theories/EnvironmentTyping.v#L2243),
  [`conv_iota_irrel`](pcuic/theories/PCUICCumulativitySpec.v#L1549));
- an accessibility predicate in `SProp` whose fixpoints do not compute, as
  advocated by Felicissimo et al. [[2026](#ref-lics-2026)]
  ([`conv_fix`](pcuic/theories/PCUICCumulativitySpec.v#L1594) unfolds a
  fixpoint only when its structural argument is relevant).

### Extensionality

Conversion includes η rules for
[functions](pcuic/theories/PCUICCumulativitySpec.v#L1704) and for
[records](pcuic/theories/PCUICCumulativitySpec.v#L1721), including empty
records.

### Inductive types

Inductive types can be mutual and nested. Positivity is an
[abstract criterion](common/theories/EnvironmentTyping.v#L1292) checked on
whole mutual blocks, and nested inductive types are justified in the set model
through an [encoding into mutual ones](setmodel/README.md#layer-3-nested-nested-inductive-types)
[[Lamiaux et al. 2026](#ref-pldi-2026)].

### Fixpoints and the guard condition

Inductive types are eliminated by pattern matching and fixpoints, whose
termination is ensured by a
[guard condition](pcuic/theories/PCUICGuard.v#L12)
[[Lamiaux et al. 2027](#ref-cpp-2027)]. Lean's
[recursors](export/theories/LeanTranslate.v#L2091), including the
[eliminators of nested inductive types](export/theories/LeanTranslate.v#L2505),
are translated to such fixpoints.

The metatheory of PCUIC treats the guard condition abstractly: it only
assumes that the condition is stable under renaming, substitution and
universe instantiation
([`PCUICGuardSpecification.v`](pcuic/theories/PCUICGuardSpecification.v#L77)). Guard conditions of different strengths can therefore be plugged
in without redoing the metatheory. In the set model, consistency is proven for
a minimal structural guard condition, essentially what is needed to justify
eliminators. Work is ongoing to justify more expressive guard conditions.

### Universe polymorphism and cumulativity

Constants and inductive types can be
[universe-polymorphic](common/theories/Universes.v#L1121). Cumulativity is
explicit, following Assaf [[2015](#ref-assaf-2015)] and more
recent work on coercive subtyping
[[Laurent et al. 2024](#ref-laurent-et-al-2024)]: instead of an implicit
subtyping rule, moving a type to a larger universe is marked by an
[explicit lift](pcuic/theories/PCUICAst.v#L278) in the term, with its own
[typing rules](pcuic/theories/PCUICTyping.v#L554). Such explicit, Tarski-style
presentations of cumulative universes are equivalent to the implicit,
Russell-style ones used in practical proof systems
[[Coquand and Sterbac 2026](#ref-coquand-sterbac-2026);
[Sterbac and Sterling 2027](#ref-sterbac-sterling-2027)]. Cumulative inductive types,
as in Rocq [[Timany and Sozeau 2018](#ref-fscd-2018)], are not supported yet.

### Records and projections

Records come with [primitive projections](pcuic/theories/PCUICAst.v#L309),
which Lean's structure projections are translated to. Together with η for
records, this gives the usual definitional behaviour of structures in both
systems.

### Quotients

Lean's [quotient types](common/theories/Environment.v#L236) are supported, with
their two computation rules
([`Quot.lift`](pcuic/theories/PCUICCumulativitySpec.v#L1667) and
[`Quot.ind`](pcuic/theories/PCUICCumulativitySpec.v#L1682) applied to
`Quot.mk`).

### Support for primitive types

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
in Felicissimo et al. [[2027](#ref-popl-2027)].

### Injectivity

The conversion checker relies on two injectivity properties: injectivity of
[type constructors](pcuic/theories/Conversion/PCUICNormalInjectivity.v#L117)
(if `Π A B ≡ Π A' B'`, then `A ≡ A'` and `B ≡ B'`) and of
[neutral terms](pcuic/theories/Conversion/PCUICNormalInjectivity.v#L128) (two
convertible neutral terms have the same head and convertible arguments). We
follow Lennon-Bertrand [[2025](#ref-fscd-2025)] in separating these injectivity
properties from normalisation: injectivity is sufficient to prove the checker is sound,
while normalisation is only needed for completeness and termination.

### Conversion as comparison of normal forms

From normalisation and injectivity, we prove that conversion is equivalent to
the [comparison](pcuic/theories/Conversion/PCUICNormalForms.v#L326) of deep normal forms
([`certified_normal_comparison_iff_from_injectivity`](pcuic/theories/Conversion/PCUICNormalComparisonEquivalence.v#L122)):
two terms of type `A` are convertible if and only if their deep normal forms are
equal. These normal forms are η-long: functions are η-expanded at their
product type ([`dn_normal_fun`](pcuic/theories/Conversion/PCUICNormalCertificate.v#L419)) and
records at their record type
([`dn_normal_record`](pcuic/theories/Conversion/PCUICNormalCertificate.v#L522)), while a proof of a
proposition in `SProp` normalises to a form that depends only on its type
([`dn_normal_proof`](pcuic/theories/Conversion/PCUICNormalCertificate.v#L401)). η and proof
irrelevance thus reduce to a syntactic comparison.

### Logical relations

Normalisation and injectivity are currently assumed: they are hypotheses of
the theorems that use them. We plan to prove them using logical relations,
building on their mechanisations for Martin-Löf type theory. This line of work
was pioneered by Abel et al. [[2018](#ref-popl-2018)] in Agda, ported to
Rocq and extended by Adjedj et al. [[2024](#ref-cpp-2024)], and recently
restructured by Poiret et al. [[2026](#ref-fscd-2026)] to get a clearer
understanding.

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
and checks inductive declarations. Type inference is proven sound
([`infer_template_direct_sound`](safechecker/theories/template-typechecker/TemplateDirectCheck.v#L1447))
and complete
([`infer_template_direct_guarded_complete`](safechecker/theories/template-typechecker/TemplateDirectCheckCompleteness.v#L1812)).
This directory also holds the comparison interface shared by the other
checkers ([`PCUICSafeConversion.v`](safechecker/theories/template-typechecker/PCUICSafeConversion.v)),
and a structural guard condition proven correct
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
It is proven
[sound](safechecker/theories/almost-untyped-template-checker/UntypedConversionSoundness.v#L262)
and [complete](safechecker/theories/almost-untyped-template-checker/UntypedCompleteness.v#L214):
on two terms of the same type, it terminates and answers `true` exactly when
they are convertible.

### Environment checking

[`environment-checker`](safechecker/theories/environment-checker) checks whole
environments
([`check_template_kernel_environment`](safechecker/theories/environment-checker/TemplateDirectKernelEnvironment.v#L271)):
constants, mutual and nested inductive blocks, positivity, uniform parameters,
universe constraints and projections. It is proven
[sound](safechecker/theories/environment-checker/TemplateDirectKernelEnvironment.v#L292),
every accepted environment being the erasure of a well-formed one, and
[complete](safechecker/theories/environment-checker/TemplateDirectKernelCompleteness.v#L400).

### Pipeline

[`pipeline`](safechecker/theories/pipeline) connects the checker to the
exported files. The extracted entry point is proven sound
([`run_unified_main_sound`](safechecker/theories/pipeline/TemplateNestedExportPipeline.v#L72)),
and round-trip theorems show that a checked environment translates back to the
original (normalised) [Rocq](safechecker/theories/pipeline/TemplateRocqRoundtrip.v#L103) or
[Lean](safechecker/theories/pipeline/TemplateLeanRoundtrip.v#L639) declarations.

## Set-theoretic model

The type theory is proven consistent by interpreting it in set theory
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
are then proven to be instances.

The model does not yet justify every mutual inductive type that Rocq accepts,
and work is underway to close this gap.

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

Work is also underway on a direct interpretation of nested inductive types,
based on a fixpoint construction as in con-leche, which would avoid compiling
them to mutual blocks.

### Current limits

The [supported fragment](setmodel/README.md#known-limits) excludes, among
others, cofixpoints, primitive values, mutual blocks that mix inductive types
in `Prop` and in `Type`, and axioms other than a list of safe ones. Acceptance of real environments with nested blocks is still incomplete,
and the executable Lean guard also recognizes descent through constructor
cases and list eliminators. The model still needs the typing obligations for
these extra cases. Rocq exports retain the shape-only guard for self-checking.

## Verified import and export

A checker is only as trustworthy as the way it reads its input. We follow the
guideline of verified checkers built with CakeML
[[Tan et al. 2021](#ref-tacas-2021)]: the correctness theorem is stated on the input
file itself, not on an abstract syntax tree, so the parser is part of the
verified code, and the meaning of a file is fixed by a verified printer that
the parser inverts.

### The file format

Rocq and Lean environments are exchanged in the `rocq4all` dialect of
lean4export's NDJSON format. The format is defined by the printer and the
parser written in Rocq, about which the round-trip theorems below are proven;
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
statements that are proven somewhere and still assumed elsewhere.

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

To build the experimental native checker for large Lean exports, run
`make -j 4 fast-checker`. The resulting executable runs with
`pipeline/fast_checker.exe --lean --template-first INPUT.ndjson`.
The [fast checker guide](prototype/fast-checker/README.md#build-and-run)
describes the included tests and the limits of the correctness proofs.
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

## Current Status and Next Steps

The fully proven checker, Rocq4All (safe), is still significantly slower than
Rocq4All (fast) (see the [performance table](#checker-performance-title)).
Closing this gap is a matter of proof effort: the remaining optimisations of
the fast checker have to be proven correct.

The checker is currently extracted to OCaml with Rocq's standard extraction,
which is not verified and is therefore part of the trusted code base. The next
step is to integrate the certified erasure of MetaRocq
[[Sozeau et al. 2020](#ref-popl-2020); [Sozeau et al. 2025](#ref-jacm-2025)]
and the verified extraction to OCaml built on top of it
[[Forster et al. 2024](#ref-pldi-2024)], so that the executable checker is
itself obtained by a certified pipeline. Other verified back ends open more
options: [CertiRocq](https://zoep.github.io/blog/2026/12/04/certirocq-verified-compiler/),
now verified end to end, compiles Rocq programs to C and, through CompCert,
to assembly. We can thus even try to run Rocq4All on different target
languages, each with its own correctness guarantee.

On the theory side, Rocq's coinductive types and cofixpoints
[[Giménez 1995](#ref-gimenez-1995)] are not yet justified in the set-theoretic
model, and sort polymorphism [[Poiret et al. 2025](#ref-popl-2025)] remains
to be integrated into Rocq4All.

Besides its reduction machine, Rocq can decide conversion by compiling terms to
bytecode, as `vm_compute` does
[[Grégoire and Leroy 2002](#ref-gregoire-leroy-2002)], or to native code
[[Boespflug et al. 2011](#ref-boespflug-et-al-2011)]. Rocq4All does not support
these mechanisms yet.

Finally, two features of Rocq are not supported: template polymorphism and
`Prop ≤ Type`. Template polymorphism only needs better integration. We do not
plan to support `Prop ≤ Type`: it is superseded by sort polymorphism, and we
would rather remove its uses from Rocq.

## Credits

Rocq4All is derived from MetaRocq, whose authors hold the copyright of the
code it inherits:

```
Copyright (c) 2014-2023 Gregory Malecha
Copyright (c) 2015-2025 Abhishek Anand
Copyright (c) 2015-2026 Matthieu Sozeau
Copyright (c) 2017-2023 Simon Boulier, Cyril Cohen
Copyright (c) 2017-2026 Nicolas Tabareau, Yannick Forster, Théo Winterhalter
Copyright (c) 2018-2023 Danil Annenkov
Copyright (c) 2020-2023 Jakob Botsch Nielsen
Copyright (c) 2020-2026 Meven Lennon-Bertrand
Copyright (c) 2022-2026 Kenji Maillard
Copyright (c) 2023      Jason Gross
Copyright (c) 2026      Félix Sassus-Bourda, Johann Rosain
```

This software is distributed under the terms of the MIT license.
See [LICENSE](LICENSE) for details.

## Sponsorship

This work was supported by [Galilei Labs](https://galilei.com) and by the
AI for Math Fund of [Renaissance Philanthropy](https://www.renaissancephilanthropy.org/),
through the project [*Leaning and Rocq'ing*](https://www.renaissancephilanthropy.org/leaning-and-rocqing).

The Galilei Labs blog post
[*Who Specs the Provers?*](https://galilei.com/research/who-specs-the-provers/)
puts the project in a broader perspective: why the specification should come
first, how the kernels of Lean and Rocq differ, and why verifying a kernel
inside its own proof assistant does not run against Gödel's incompleteness
theorems.

Rocq4All builds on many years of academic research on the metatheory of proof
assistants, notably in the MetaRocq project and in the [Gallinette](https://gallinette.gitlabpages.inria.fr/website/)
team at Inria. 

Galilei Labs' support made it possible to turn these results into a
certified, modular kernel that checks real-world libraries such as Mathlib and
CSLib, and to make it available to both the Rocq and Lean communities.

## Use of AI

The project's developers are specialists in specifying type theories and in proving metatheoretical results about them. They wrote and own the specification of Rocq4All. Generative AI helped them carry the proof effort to a system of real-world scale. Every proof is checked by Rocq and Rocq4All, so trusting the results does not require trusting the AI.

## References

- <a id="ref-gimenez-1995"></a>[Giménez 1995] Eduardo Giménez. [Codifying Guarded Definitions with Recursive Schemes](https://doi.org/10.1007/3-540-60579-7_3). *TYPES 1994*, LNCS 996, 1995.
- <a id="ref-gregoire-leroy-2002"></a>[Grégoire and Leroy 2002] Benjamin Grégoire and Xavier Leroy. [A Compiled Implementation of Strong Reduction](https://doi.org/10.1145/581478.581501). *ICFP 2002*.
- <a id="ref-boespflug-et-al-2011"></a>[Boespflug et al. 2011] Mathieu Boespflug, Maxime Dénès and Benjamin Grégoire. [Full Reduction at Full Throttle](https://doi.org/10.1007/978-3-642-25379-9_26). *CPP 2011*.
- <a id="ref-assaf-2015"></a>[Assaf 2015] Ali Assaf. [A framework for defining computational higher-order logics](https://pastel.hal.science/tel-01235303). PhD thesis, École polytechnique, 2015.
- <a id="ref-fscd-2018"></a>[Timany and Sozeau 2018] Amin Timany and Matthieu Sozeau. [Cumulative Inductive Types in Coq](https://inria.hal.science/hal-01952037v1). *FSCD 2018*.
- <a id="ref-popl-2018"></a>[Abel et al. 2018] Andreas Abel, Joakim Öhman and Andrea Vezzosi. [Decidability of Conversion for Type Theory in Type Theory](https://doi.org/10.1145/3158111). *POPL 2018*.
- <a id="ref-carneiro-2019"></a>[Carneiro 2019] Mario Carneiro. [The Type Theory of Lean](https://github.com/digama0/lean-type-theory/releases/tag/v1.0). Master's thesis, Carnegie Mellon University, 2019.
- <a id="ref-popl-2020"></a>[Sozeau et al. 2020] Matthieu Sozeau, Simon Boulier, Yannick Forster, Nicolas Tabareau and Théo Winterhalter. [Coq Coq Correct! Verification of Type Checking and Erasure for Coq, in Coq](https://doi.org/10.1145/3371076). *POPL 2020*.
- <a id="ref-tacas-2021"></a>[Tan et al. 2021] Yong Kiam Tan, Marijn J. H. Heule and Magnus O. Myreen. [cake_lpr: Verified Propagation Redundancy Checking in CakeML](https://doi.org/10.1007/978-3-030-72013-1_12). *TACAS 2021*.
- <a id="ref-tcs-2022"></a>[Bezem and Coquand 2022] Marc Bezem and Thierry Coquand. [Loop-checking and the uniform word problem for join-semilattices with an inflationary endomorphism](https://doi.org/10.1016/j.tcs.2022.01.017). *Theoretical Computer Science* 913, 2022.
- <a id="ref-popl-2023"></a>[Pujet and Tabareau 2023] Loïc Pujet and Nicolas Tabareau. [Impredicative Observational Equality](https://hal.science/hal-03857705). *POPL 2023*.
- <a id="ref-cpp-2024"></a>[Adjedj et al. 2024] Arthur Adjedj, Meven Lennon-Bertrand, Kenji Maillard, Pierre-Marie Pédrot and Loïc Pujet. [Martin-Löf à la Coq](https://doi.org/10.1145/3636501.3636951). *CPP 2024*.
- <a id="ref-esop-2024"></a>[Pujet and Tabareau 2024] Loïc Pujet and Nicolas Tabareau. [Observational Equality Meets CIC](https://hal.science/hal-04535982). *ESOP 2024*.
- <a id="ref-laurent-et-al-2024"></a>[Laurent et al. 2024] Théo Laurent, Meven Lennon-Bertrand and Kenji Maillard. [Definitional Functoriality for Dependent (Sub)Types](https://doi.org/10.1007/978-3-031-57262-3_13). *ESOP 2024*.
- <a id="ref-pldi-2024"></a>[Forster et al. 2024] Yannick Forster, Matthieu Sozeau and Nicolas Tabareau. [Verified Extraction from Coq to OCaml](https://doi.org/10.1145/3656379). *PLDI 2024*.
- <a id="ref-jacm-2025"></a>[Sozeau et al. 2025] Matthieu Sozeau, Yannick Forster, Meven Lennon-Bertrand, Jakob Botsch Nielsen, Nicolas Tabareau and Théo Winterhalter. [Correct and Complete Type Checking and Certified Erasure for Coq, in Coq](https://hal.science/hal-04077552). *Journal of the ACM* 72(1), 2025.
- <a id="ref-fscd-2025"></a>[Lennon-Bertrand 2025] Meven Lennon-Bertrand. [What Does It Take to Certify a Conversion Checker?](https://doi.org/10.4230/LIPIcs.FSCD.2025.27) *FSCD 2025*.
- <a id="ref-popl-2025"></a>[Poiret et al. 2025] Josselin Poiret, Gaëtan Gilbert, Kenji Maillard, Pierre-Marie Pédrot, Matthieu Sozeau, Nicolas Tabareau and Éric Tanter. [All Your Base Are Belong to Us: Sort Polymorphism for Proof Assistants](https://doi.org/10.1145/3704912). *POPL 2025*.
- <a id="ref-fscd-2026"></a>[Poiret et al. 2026] Josselin Poiret, Kenji Maillard and Nicolas Tabareau. [Divide and Check: Logical Relations, No Algorithms Attached](https://doi.org/10.4230/LIPIcs.FSCD.2026.26). *FSCD 2026*.
- <a id="ref-lics-2026"></a>[Felicissimo et al. 2026] Thiago Felicissimo, Yann Leray, Loïc Pujet, Nicolas Tabareau, Éric Tanter and Théo Winterhalter. [Definitional Proof Irrelevance Made Accessible](https://hal.science/hal-05474391). *LICS 2026*.
- <a id="ref-pldi-2026"></a>[Lamiaux et al. 2026] Thomas Lamiaux, Yannick Forster, Matthieu Sozeau and Nicolas Tabareau. [Nested Inductive Types: Justified and Usable Nested Inductive Types in Lean and Rocq](https://hal.science/hal-05366368). *PLDI 2026*.
- <a id="ref-coquand-sterbac-2026"></a>[Coquand and Sterbac 2026] Thierry Coquand and Raphaël Sterbac. [From Tarski to Russell: Bridging Explicit and Implicit Presentations of Type Theory](https://arxiv.org/abs/2611.37388). Preprint, 2026.
- <a id="ref-popl-2027"></a>[Felicissimo et al. 2027] Thiago Felicissimo, Rafael Bocquet, Kenji Maillard, Nicolas Tabareau, Éric Tanter and Théo Winterhalter. [Consolidating Equality in a Proof Irrelevant Universe](https://inria.hal.science/hal-05688985). *POPL 2027*, to appear.
- <a id="ref-cpp-2027"></a>[Lamiaux et al. 2027] Thomas Lamiaux, Yann Leray, Yee Jian Tan, Yannick Forster, Matthieu Sozeau and Nicolas Tabareau. 40 years of Termination Checking in Rocq. *CPP 2027*, to appear.
- <a id="ref-carneiro-et-al-2027"></a>[Carneiro et al. 2027] Mario Carneiro, Thierry Coquand, Adrien Frabetti Mathieu, Meven Lennon-Bertrand, Paul-André Melliès and Stephanie Weirich. [Definitional Inversion, without Normalisation](https://arxiv.org/abs/2607.13662v2). *POPL 2027*, to appear.
- <a id="ref-sterbac-sterling-2027"></a>[Sterbac and Sterling 2027] Raphaël Sterbac and Jonathan Sterling. [Fuss-free Cumulative Universes: Theory and Practice](https://doi.org/10.1145/3871782). *POPL 2027*, to appear.
- <a id="ref-sterin-2026"></a>[Stérin 2026] Tristan Stérin. [In search of falsehood](https://tristan.st/blog/in_search_of_falsehood). Blog post, March 2026.
- <a id="ref-moura-2026a"></a>[de Moura 2026a] Leonardo de Moura. [Postmortem for Kernel Soundness Bug #14576](https://leodemoura.github.io/blog/2026-8-1-postmortem-for-kernel-soundness-bug-14576/). Blog post, August 2026.
- <a id="ref-moura-2026b"></a>[de Moura 2026b] Leonardo de Moura. [Postmortem for the Kernel Soundness Bug Hunt](https://leodemoura.github.io/blog/2026-8-24-postmortem-for-the-kernel-soundness-bug-hunt/). Blog post, August 2026.
- <a id="ref-moura-2026c"></a>[de Moura 2026c] Leonardo de Moura. [Lean Now Ships with Verified Kernels](https://leodemoura.github.io/blog/2026-10-15-lean-now-ships-with-verified-kernels/). Blog post, October 2026.
