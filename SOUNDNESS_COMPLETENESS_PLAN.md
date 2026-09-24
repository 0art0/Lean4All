# Soundness and completeness from Property 1

The intended dependency order is:

```text
well-formed environment + Property 1
    -> soundness of algorithmic conversion

well-formed environment + Property 1 + unary normalization
    -> completeness of algorithmic conversion
```

The existing `ind_telescope_let_free` and `ctor_args_let_free` restrictions
remain in the current interfaces. Removing them is separate work. Property 1
means the unchanged `DeepTypeCtorInjStatement`; neither theorem may assume
comparison completeness, and soundness must not obtain normalization through
another helper.

## 1. Finish normalization-free soundness

The mutual induction in
[`PCUICAlgoConvSound.v`](pcuic/theories/Conversion/PCUICAlgoConvSound.v)
already turns algorithmic judgments into `cumulSpec0` once it receives raw
reduction soundness, the record-telescope facts, and conversion retyping.
Establish those inputs before changing the public `sound_closed` signature.

1. Prove endpoint typing (`CumulTypingStatement`) without normalization. The
   size induction in
   [`PCUICCumulTyping.v`](pcuic/theories/Conversion/PCUICCumulTyping.v)
   is available, but its parameter-spine, relevant-iota, projection, and
   cofix-projection producers still use normalization. Replace each use by
   inversion of the supplied typing derivation and the declared telescope,
   retaining the bound for recursive conversion premises.
2. Prove the product-path and type-agreement facts needed by beta and match
   retyping. [`PCUICTypeJoin.v`](pcuic/theories/PCUICTypeJoin.v) derives them
   from `SortCoherence` and Property 1, but the current coherence producer
   normalizes. Derive the needed sort comparisons directly from the supplied
   typing and conversion paths, or prove sort coherence independently of
   normalization and type agreement. The reverse implication already proved
   in that file means assuming coherence would merely rename the gap.
3. Prove raw weak-head-step soundness in
   [`PCUICAlgoConvReduction.v`](pcuic/theories/Conversion/PCUICAlgoConvReduction.v).
   Beta uses product-path injectivity; irrelevant iota needs its index
   transport. For the deep irrelevant-case test, prove soundness by induction
   on the **given finite normalization derivations**, without invoking
   normalization existence.
4. Supply the record parameter/projection telescopes and conversion retyping
   to `impl_spec_all_of_red_sound`. Audit the transitive assumptions of
   `head_sound_closed` and `sound_closed` in
   [`PCUICAlgoConvInversion.v`](pcuic/theories/Conversion/PCUICAlgoConvInversion.v).

The first checkpoint is a kernel-checked product-path and type-agreement
interface with no `DeepNormalizationIn`. The second is a `sound_closed`
signature with Property 1 and the standing declaration restrictions, but no
normalization or completeness premise. If the first checkpoint fails, record
the precise missing lemma rather than exporting `SortCoherence` as an
unexplained hypothesis.

## 2. Prove completeness using unary normalization

`DeepNormalizationIn` supplies one finite derivation for each well-typed
term; it does not say that convertible terms normalize to equal results.
That equality is the theorem to prove.

1. Discharge the simulation and presentation fields of
   `ClosureObligations` in
   [`PCUICNormalDeep.v`](pcuic/theories/Conversion/PCUICNormalDeep.v).
   Prove stability of the irrelevant-case test when substitution changes its
   outcome, and handle stuck cases and fixpoints under eliminator spines.
2. Discharge `KOpenObligation` and finish the closure lemma: related closures
   have equal normal forms. Use induction on the supplied normalization
   derivation, including the neutral-type inference and context-transport
   cases. Do not use `DeepTypeComparisonComplete` or a theorem derived from it.
3. Induct on `cumulSpec0` with endpoint typing from step 1. Computation
   rules use normalization determinism; congruences use the closure lemma;
   irrelevant iota uses the induction hypothesis for its guard comparison.
   Obtain `DeepTypeComparisonComplete`, then apply the existing term and
   inversion bridges to remove that hypothesis from `complete_closed`.

The detailed case analysis and checked partial closure development are in
[`COMPLETENESS_PLAN.md`](COMPLETENESS_PLAN.md). Completion means both public
theorems have the dependency signatures above, no added axiom or admitted
proof, and the full Rocq build and safe-checker regressions pass. Check the
compiled signatures as well as `Print Assumptions`: a Section hypothesis can
become an ordinary theorem parameter.
