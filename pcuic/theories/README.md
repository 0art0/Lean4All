# PCUIC

The PCUIC development of MetaLean: the syntax, typing and typed conversion of
the calculus, their stability properties, and the deep normalization theory
used to decide conversion. The list of compiled files is
[`../_RocqProject.in`](../_RocqProject.in); every file below is in it.

Global declaration well-formedness is parameterized by `PositivityCriterion`,
like the guard by `GuardChecker`; the production instance is opt-in through
[PCUICPositivityDefault](PCUICPositivityDefault.v), as are the `PositivityStable`
instances and the production `PositivityReduction`.
The default conversion-aware criterion and the ordinary nested alternative
implement `PositivityStable`; see [the interface and its logical boundary](../../docs/abstract-positivity.md).

Shared checking helpers also live here: [PCUICEnvUniverses](PCUICEnvUniverses.v)
(formerly SafeChecker's `TemplateEnvUniverses`) prepares universe decisions,
[PCUICTelescopeType](PCUICTelescopeType.v) and
[PCUICConstructorType](PCUICConstructorType.v) handle declaration telescopes,
[PCUICIndProjCheck](PCUICIndProjCheck.v) checks inductive/projection data, and
[PCUICAbstractUniverseIdentity](PCUICAbstractUniverseIdentity.v) provides universe
abstraction identities. These modules have no Template or SafeChecker dependencies.

## Conventions

- **Fully annotated syntax.** Every variable that occurs in a node's type
  occurs in the node itself: binders and applications store their domain,
  codomain and sorts (`tApp na sA sB A B f a` has type `B {0 := a}`), so the
  type of a term is a function of the term. An application spine is a list of
  annotations (`app_annot`), built with `mkApp`. `tInd` and `tConstruct` are
  fully applied and carry their arguments as plain terms. See
  [PCUICAst](PCUICAst.v).
- **Typed conversion.** `convSpec0 typing Σ Γ t u A`, written
  `Σ ;;; Γ ⊢ t =s u : A`, compares terms at a type. It is defined mutually
  with typing (`type_Conv` stores a conversion derivation); `convSpec`
  is its retained convenience alias. Constructors and stability lemmas
  use the `conv_` prefix. Conversion has no comparison-mode parameter.
  Most stability results are proved simultaneously for typing and conversion.
- **Syntactic equality.** `eq_term`, `eq_decl`, and `eq_context` provide
  syntactic comparison up to universe equality and binder names. They also
  have no comparison-mode parameter.
- **Universe raising.** Explicit lifts and `Raise` use `leq_sort`; their
  inequality remains distinct from the equality used by conversion.
  `PCUICConversionChain.Chain` is the shared chain of conversions and lifts.
- **Conv/Typ split.** Files named `*Conv.v` (in `Conversion/`) hold the
  syntactic lemmas of an operation (renaming, instantiation, weakening,
  universe substitution, closedness); the matching `*Typ.v` file (in
  `Typing/`) transports typing and typed conversion along it.
- **Stage 0 ports.** Some files say "Stage 0 port of upstream ...": they are
  MetaRocq files carried over with the parts that need the dropped reduction
  theory removed. Their header lists what was dropped.
- **Open assumptions** (normalization, injectivity) are stated as named
  hypotheses or as axioms in one place, never re-assumed where a proof
  exists. The guard condition is a parameter of the development, like
  `checker_flags`: the checker is a class argument `{gc : GuardChecker}` and
  its correctness a class hypothesis `{gcc : GuardCheckerCorrect}`. Open design questions are recorded in
  [`TO_REVIEW.md`](../../TO_REVIEW.md).

## How the pieces fit

1. `utils/` and `Syntax/` define terms and their untyped operations
   (lifting, substitution, renaming, instantiation, universe substitution,
   free variables, positions, views).
2. [PCUICEquality](PCUICEquality.v) and
   [PCUICCumulativitySpec](PCUICCumulativitySpec.v) give syntactic equality up
   to universes and the declarative typed conversion `convSpec0`;
   [PCUICTyping](PCUICTyping.v) defines typing and well-formed environments
   on top of them.
3. The stability layer (`Conversion/*Conv.v`, `Typing/*Typ.v`,
   [PCUICSubstitution](PCUICSubstitution.v)) proves weakening, renaming,
   instantiation, substitution, universe substitution and context conversion.
4. The annotated metatheory at the top level proves the typing and conversion
   boundaries, uniqueness of typing, and admissibility of alpha conversion,
   using only the annotations and declaration checking, without normalization.
5. `Conversion/PCUICNormal*.v` and `Conversion/PCUICDeepNormal*.v` define deep
   normal forms and their comparison, and prove that comparing normal forms
   is sound and complete for declarative conversion, under the normalization
   and injectivity assumptions. See
   [deep normalization](../../deep-normalization.md) for the rules, the
   proved lemmas, their assumptions, and the remaining metatheory.

## `utils/`

| File | Description
|------|------------
| [PCUICUtils](utils/PCUICUtils.v) | Generally useful definitions, including dependent lexicographic orders
| [PCUICOnOne](utils/PCUICOnOne.v) | The `OnOne` relations on lists and context declarations
| [PCUICPrimitive](utils/PCUICPrimitive.v) | Primitive datatypes (integers, floats, strings, arrays) and their models
| [PCUICAstUtils](utils/PCUICAstUtils.v) | General utilities on the AST, including decomposition of annotated spines
| [PCUICSize](utils/PCUICSize.v) | Size of terms, annotations, contexts and fixpoint blocks
| [PCUICPretty](utils/PCUICPretty.v) | Pretty printing

## `Syntax/`

| File | Description
|------|------------
| [PCUICCases](Syntax/PCUICCases.v) | Functions on the compact case representation; the scrutinee's type is a fully applied `tInd`
| [PCUICInduction](Syntax/PCUICInduction.v) | Induction principles on syntax and the well-founded subterm relation
| [PCUICPosition](Syntax/PCUICPosition.v) | Positions and stacks in terms, including positions into annotated spines
| [PCUICReflect](Syntax/PCUICReflect.v) | Decidable equality of terms
| [PCUICLiftSubst](Syntax/PCUICLiftSubst.v) | Commutation lemmas for lifting and substitution, and the `closedn` predicate
| [PCUICUnivSubst](Syntax/PCUICUnivSubst.v) | Substitution of universe variables (universe polymorphism)
| [PCUICClosed](Syntax/PCUICClosed.v) | Properties of the `closedn` predicate on terms and spines
| [PCUICOnFreeVars](Syntax/PCUICOnFreeVars.v) | Predicates on free variables, generalizing closedness
| [PCUICRenameDef](Syntax/PCUICRenameDef.v) | Well-behaved renamings, without typing information
| [PCUICInstDef](Syntax/PCUICInstDef.v) | Well-behaved instantiations (untyped substitution)
| [PCUICNamelessDef](Syntax/PCUICNamelessDef.v) | Name-erasing translation: typing and conversion do not depend on binder names
| [PCUICTactics](Syntax/PCUICTactics.v) | The `pcuic` and `len` tactics used throughout the library
| [PCUICViews](Syntax/PCUICViews.v) | Views on terms, indexed by application annotations
| [PCUICAnnotationSkeleton](Syntax/PCUICAnnotationSkeleton.v) | Annotation views shared by the guard specification and annotation recovery, depending on syntax only

## Top level

### AST, equality, conversion and typing

| File | Description
|------|------------
| [PCUICAst](PCUICAst.v) | The fully annotated AST, lifting, substitution, universe substitution and declarations
| [PCUICEquality](PCUICEquality.v) | Equality up to universes (`eq_term`), with variance-aware universe-instance comparison
| [PCUICSigmaCalculus](PCUICSigmaCalculus.v) | Theory of the sigma-calculus operations (renamings and instantiations)
| [PCUICContextSubst](PCUICContextSubst.v) | Linking a context with let-ins, an instance for its assumptions, and a substitution for it
| [PCUICCumulativitySpec](PCUICCumulativitySpec.v) | Declarative typed conversion `convSpec0`, with the two-sided telescope and spine walks
| [PCUICPositivityReduction](PCUICPositivityReduction.v) | The deterministic weak-head reduction used by positivity checking, reading no cached annotation
| [PCUICIndexedSingleton](PCUICIndexedSingleton.v) | Recovery of constructor arguments occurring directly as result indices (singleton elimination)
| [PCUICIndexedSingletonTests](PCUICIndexedSingletonTests.v) | Tests of index recovery and of the boundary of singleton elimination
| [PCUICTyping](PCUICTyping.v) | Typing derivations, well-formed environments (`wf`), `typing_size` and `env_prop`
| [PCUICConversionChain](PCUICConversionChain.v) | Heterogeneous chains of typed conversion steps
| [PCUICCumulSize](PCUICCumulSize.v) | A size counting the conversion premise of `type_Conv`, for simultaneous induction on typing and conversion

### Global environment

| File | Description
|------|------------
| [PCUICWeakeningEnv](PCUICWeakeningEnv.v) | Weakening of the global environment (Stage 0 port)
| [PCUICGuardSpecification](PCUICGuardSpecification.v) | The correctness and stability contract of the guard condition, a class hypothesis of the theorems that use it
| [PCUICGlobalEnv](PCUICGlobalEnv.v) | Injectivity of `declared_*`, inversion of declared references, universe consistency
| [PCUICUnfinishedInductives](PCUICUnfinishedInductives.v) | Unfinished inductives expose their types but no eliminators
| [PCUICWfUniverses](PCUICWfUniverses.v) | The universe levels of a term are declared in the environment

### Substitution and telescopes

| File | Description
|------|------------
| [PCUICSubslet](PCUICSubslet.v) | Typed substitution lists and their bridge to `well_subst`
| [PCUICSubstitution](PCUICSubstitution.v) | Substitution for typing and typed conversion, derived from instantiation
| [PCUICFixTyping](PCUICFixTyping.v) | Unfolding a fixpoint or cofixpoint preserves its type
| [PCUICTelescopeWf](PCUICTelescopeWf.v) | Telescopes of typed annotated products and lets are well-formed contexts
| [PCUICCtxInst](PCUICCtxInst.v) | Substitutions obtained by walking an annotated telescope, including lets
| [PCUICProofSubstitution](PCUICProofSubstitution.v) | Substitutions agree on a context of proofs, including local definitions
| [PCUICCaseInstantiation](PCUICCaseInstantiation.v) | Instantiating the annotated case predicate context
| [PCUICBranchInstantiation](PCUICBranchInstantiation.v) | Instantiating a branch with the arguments of its constructor

### Annotated metatheory

| File | Description
|------|------------
| [PCUICConversionBoundary](PCUICConversionBoundary.v) | Conversion boundary for the rules of `convSpec0`, without normalization or injectivity
| [PCUICAnnotatedSpine](PCUICAnnotatedSpine.v) | Typing the annotated abstractions and applications used by eliminators
| [PCUICAnnotatedBeta](PCUICAnnotatedBeta.v) | Conversion of annotated telescope applications to substitution
| [PCUICAnnotatedSmash](PCUICAnnotatedSmash.v) | Eliminating local definitions from annotated telescopes
| [PCUICAnnotatedProjection](PCUICAnnotatedProjection.v) | Typing the dependent fields of primitive projections, and record eta expansion
| [PCUICProjectionConversion](PCUICProjectionConversion.v) | Dependent projection types under related record observations
| [PCUICIrrelevantFields](PCUICIrrelevantFields.v) | Sort annotations of the fields used by singleton elimination
| [PCUICIrrelevantIota](PCUICIrrelevantIota.v) | Typing the matches generated by irrelevant iota
| [PCUICAnnotatedTypingBoundary](PCUICAnnotatedTypingBoundary.v) | Typing boundary from the annotations and declaration checking
| [PCUICAnnotatedCumulTyping](PCUICAnnotatedCumulTyping.v) | Conversion boundary for the fully annotated conversion relation
| [PCUICAnnotatedTypingUnique](PCUICAnnotatedTypingUnique.v) | Uniqueness of typing
| [PCUICAlphaAdmissible](PCUICAlphaAdmissible.v) | Alpha equal well-typed terms are convertible (the former rule `conv_Alpha`), except the match case

## `Conversion/`

### Syntactic stability lemmas

| File | Description
|------|------------
| [PCUICWeakeningEnvConv](Conversion/PCUICWeakeningEnvConv.v) | Global environment weakening, for the parts not needing reduction (Stage 0 port)
| [PCUICClosedConv](Conversion/PCUICClosedConv.v) | Closedness is weakenable in the environment (Stage 0 port)
| [PCUICOnFreeVarsConv](Conversion/PCUICOnFreeVarsConv.v) | Renamings and free variables (Stage 0 port)
| [PCUICOnFreeVarsSpec](Conversion/PCUICOnFreeVarsSpec.v) | Free variables of `iota_red`, generated projections and other operations used by `convSpec0`
| [PCUICRenameConv](Conversion/PCUICRenameConv.v) | Syntactic renaming lemmas for contexts, case data and generated projections
| [PCUICInstConv](Conversion/PCUICInstConv.v) | Syntactic instantiation lemmas for contexts, telescopes and expanded lets
| [PCUICWeakeningConv](Conversion/PCUICWeakeningConv.v) | Syntactic context weakening as a renaming
| [PCUICUnivSubstitutionConv](Conversion/PCUICUnivSubstitutionConv.v) | Universe substitution for syntax and constraints

### Normal forms and normalization

| File | Description
|------|------------
| [PCUICNormalForms](Conversion/PCUICNormalForms.v) | Deep comparison syntax (`normal_form`) and its comparator `normal_form_eqb`
| [PCUICNormalSyntax](Conversion/PCUICNormalSyntax.v) | Syntax shared by the computational and certified relations
| [PCUICNormalFormEquality](Conversion/PCUICNormalFormEquality.v) | The comparator is an equivalence modulo universe constraints
| [PCUICNormalRenaming](Conversion/PCUICNormalRenaming.v) | Injective renaming of normal forms preserves their comparison
| [PCUICDeepNormal](Conversion/PCUICDeepNormal.v) | Computational deep normalization `normal_derivation`, without typing premises
| [PCUICDeepNormalDeterminism](Conversion/PCUICDeepNormalDeterminism.v) | Determinism of the computational weak-head step and reduction
| [PCUICNormalDerivationTests](Conversion/PCUICNormalDerivationTests.v) | Regression examples for computational normalization
| [PCUICNormalCertificate](Conversion/PCUICNormalCertificate.v) | Certified deep normalization, with typing evidence (`TypingCertificates`)
| [PCUICNormalCertificateRename](Conversion/PCUICNormalCertificateRename.v) | Renaming a normalization certificate
| [PCUICNormalInjectivity](Conversion/PCUICNormalInjectivity.v) | Injectivity interfaces: `DeepTypeCtorInjStatement`, `NeutralAppInjStatement`, `DeclarativeNeutralInjectivity`, `CertifiedNeutralAppComparison`
| [PCUICProductSortAgreement](Conversion/PCUICProductSortAgreement.v) | Regression test: products with compared, not shared, sorts
| [PCUICNormalValueInjectivity](Conversion/PCUICNormalValueInjectivity.v) | Information about canonical values obtained from declarative conversion
| [PCUICContextSelfInstantiation](Conversion/PCUICContextSelfInstantiation.v) | Instantiating a telescope by its own variables, unfolding its definitions
| [PCUICConstructorObserver](Conversion/PCUICConstructorObserver.v) | Constructor observers, their declared contexts, and field computation
| [PCUICProjectionRetyping](Conversion/PCUICProjectionRetyping.v) | A neutral projection typed at the type read off its scrutinee's own type

### Soundness

| File | Description
|------|------------
| [PCUICNormalSound](Conversion/PCUICNormalSound.v) | Comparison soundness cases and transport lemmas for the certified relation
| [PCUICComputationalNormalSound](Conversion/PCUICComputationalNormalSound.v) | Comparison soundness for computational normalization
| [PCUICComputationalReductionTyping](Conversion/PCUICComputationalReductionTyping.v) | Typing of computational eliminator reducts, recovered from input typing
| [PCUICComputationalNormalComparison](Conversion/PCUICComputationalNormalComparison.v) | Equal computational normal forms at a common type imply declarative conversion
| [PCUICComputationalNormalCertification](Conversion/PCUICComputationalNormalCertification.v) | Certifying computational normalizations from source typing

### Completeness

| File | Description
|------|------------
| [PCUICNormalStructuralComplete](Conversion/PCUICNormalStructuralComplete.v) | Sorts, products and argument-free inductives, from declarative injectivity
| [PCUICNormalAppInjectivity](Conversion/PCUICNormalAppInjectivity.v) | Declarative neutral injectivity and certified comparison of neutrals
| [PCUICNormalReductionComplete](Conversion/PCUICNormalReductionComplete.v) | Comparison for joinable weak-head reductions
| [PCUICNormalContextComplete](Conversion/PCUICNormalContextComplete.v) | Contexts differing in binder names
| [PCUICNormalCongruenceComplete](Conversion/PCUICNormalCongruenceComplete.v) | Comparison beneath neutral applications, projections, relevant cases and fixpoint spines
| [PCUICNormalFixCongruenceComplete](Conversion/PCUICNormalFixCongruenceComplete.v) | Recursive blocks and application spines
| [PCUICNormalCaseComplete](Conversion/PCUICNormalCaseComplete.v) | Case comparison, including empty SProp eliminations
| [PCUICNormalComparisonSteps](Conversion/PCUICNormalComparisonSteps.v) | One comparison step per node kind, for the joint induction
| [PCUICNormalComparisonInduction](Conversion/PCUICNormalComparisonInduction.v) | The joint completeness induction and type comparison steps
| [PCUICNormalComplete](Conversion/PCUICNormalComplete.v) | `deep_normal_comparison_complete`: convertible terms have equal certified normal forms
| [PCUICNormalComparisonEquivalence](Conversion/PCUICNormalComparisonEquivalence.v) | Normal-form comparison is equivalent to declarative conversion
| [PCUICAlphaCase](Conversion/PCUICAlphaCase.v) | The match case of the alpha theorem of [PCUICAlphaAdmissible](PCUICAlphaAdmissible.v)

## `Typing/`

| File | Description
|------|------------
| [PCUICClosedTyp](Typing/PCUICClosedTyp.v) | Well-typed terms are closed (Stage 0 port)
| [PCUICWeakeningEnvTyp](Typing/PCUICWeakeningEnvTyp.v) | Global environment weakening for typing and typed conversion
| [PCUICCompletion](Typing/PCUICCompletion.v) | Replacing the temporary, non-eliminable arity view by its completed block
| [PCUICRenameTyp](Typing/PCUICRenameTyp.v) | Renaming of typing and typed conversion
| [PCUICWeakeningTyp](Typing/PCUICWeakeningTyp.v) | Context weakening, derived from renaming
| [PCUICInstTyp](Typing/PCUICInstTyp.v) | Instantiation of typing and typed conversion along `well_subst`
| [PCUICContextConversionTyp](Typing/PCUICContextConversionTyp.v) | Context conversion for typing and typed conversion
| [PCUICSubstCongr](Typing/PCUICSubstCongr.v) | Substitution congruence for typed conversion
| [PCUICUnivSubstitutionTyp](Typing/PCUICUnivSubstitutionTyp.v) | Universe substitution for typing and typed conversion
| [PCUICUnivInstanceCongr](Typing/PCUICUnivInstanceCongr.v) | One typed term at two equal universe instances is convertible

## Nested inductive positivity

[PCUICNestedPositivity](PCUICNestedPositivity.v) exports
`nested_positive_cstr_arg` and `nested_positive_constructor`, a declarative
extension of ordinary constructor positivity. Both ordinary positivity
judgments embed in the new condition.

Nesting uses Rocq's constructor-inspection approach, restricted to container
style inductives: inspect a previously declared single-body container, verify a uniform recursive parameter prefix in its
original constructors, abstract its recursive head with a fresh marker, and
then substitute the actual parameters. The instantiated constructor fields
must be positive; non-uniform parameters must contain no occurrence
of the block being defined. This accepts `list I`, `list (list I)`, and unused
phantom parameters without treating arbitrary type constructors as covariant.
Parameter lets are eliminated before checking uniformity and index domains.
After actual parameters are substituted, every index type and local index definition must
be free of the recursive block. This permits indexed proof containers such as
`All`, whose list index is independent of its recursive predicate, but rejects
`eq I x y`, whose index has type `I`. Actual index values must still be free
of the recursive block. These restrictions apply only to the nesting
container: ordinary inductive definitions, including indexed and mutually
recursive types, keep their original positivity rules.

The judgment is intended under a well-formed prefix environment and separate
constructor typing checks. It covers inductive containers; primitive positive
containers such as arrays are outside its scope. The constructor
well-formedness field `on_ctype_positive` uses this condition. Its definition
lives in the shared environment-typing layer to avoid a typing import cycle.
Fresh markers are quantified universally so positivity transports to larger
well-formed environments. The executable checker still implements ordinary
`positive_cstr`; its soundness uses the embedding, and its completeness
theorems explicitly require the ordinary-positivity fragment. No equivalence
theorem with the entire Rocq kernel is claimed. [PCUICNestedPositivityTests](PCUICNestedPositivityTests.v) supplies
checked nested-constructor witnesses, rejection properties, and native Rocq
acceptance/rejection examples.

[PCUICNestedPositivityIndexedTests](PCUICNestedPositivityIndexedTests.v) proves
an `All`-shaped indexed container witness and checks index domains, local
index definitions, and parameter lets. The Template bridge's
`PCUICNestedTypingTests.v` quotes the actual indexed helpers of native PCUIC
`typing` and checks their parameter-independent index schemas, alongside
rejection of equality's recursive carrier. This compatibility audit is not a
full reified positivity certificate or a quotation-correctness theorem.

The SafeChecker regression module `PCUICNativeTypingPositivityTests.v` goes
beyond that index-schema audit: `native_typing_all_constructors_positive`
collects a `nested_positive_constructor` witness for every constructor in the
quoted native `typing` declaration. Its individual proofs inspect uniform
recursive parameters and all instantiated nested constructor fields, including
`convSpec0`. Native kernel readback checks identify all fourteen reified
constructor types with the actual types of `PCUICTyping.type_*`, and separately
check reconstructed container telescopes. The representatives supply synthetic
typing caches; this is a syntactic positivity certificate, not a certificate
that those caches or the quoted environment satisfy PCUIC typing.
