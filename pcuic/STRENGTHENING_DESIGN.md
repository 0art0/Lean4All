# Strengthening for `typing` / `convSpec0` (design)

Status: layer 1 built in `theories/Typing/PCUICStrengthening.v` (no axiom,
no new hypothesis). Layers 2 and 3 are design only.

Notation: `big := Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ`, `small := Γ ,,, Ξ`.
Δ is the block being removed. A term in `big` "does not mention Δ" when it
is `lift #|Δ| #|Ξ| t`.

## 1. Statements

### 1a. Context strengthening, general form (layer 2, conditional)

    typing_strengthening :
      Σ ;;; big |- lift #|Δ| #|Ξ| t : T ->
      ∑ A, Σ ;;; small |- t : A  ×  Chain Σ big (lift #|Δ| #|Ξ| A) T

The type is existential: `T` may mention Δ, for example after a `type_Conv`
step to a convertible type that uses a Δ variable. `A` is the head type
(`PCUICAnnotatedTypingUnique.head_type`). Because the syntax is fully
annotated, this type is a function of `t`, apart from the Rel/Const/Ind
lookups, so it does not mention Δ. The link back to `T` is the `Chain` given
by `typing_head_chain`.

Lifted form: when `T = lift #|Δ| #|Ξ| T0`, the result is
`Σ ;;; small |- t : T0`. To get it, the chain between two Δ-free types has to
be strengthened, then `type_Conv` is applied in `small`.

### 1b. The convSpec0 counterpart

    convSpec0 big (lift a) (lift b) (lift A) -> convSpec0 small a b A

This is `conversion_strengthening` in
`safechecker/theories/almost-untyped-template-checker/UntypedNeutralCompleteness.v`.
That lemma also assumes the typings of `a`, `b` and `A` in `small`, and
together with 1a those assumptions can be discharged. The two lemmas are
proved by mutual induction: 1a uses 1b at `type_Conv`, and 1b uses 1a for
the typing premises of each rule.

### 1c. Replacement form (layer 1, unconditional; BUILT)

Δ is replaced by a context Θ that comes with a typed instance:

    typing_replace_context :
      wf_local Σ (Γ ,,, Θ) ->
      subslet Σ (Γ ,,, Θ) s (lift_context #|Θ| 0 Δ) ->
      Σ ;;; big |- lift #|Δ| #|Ξ| t : T ->
      Σ ;;; Γ ,,, Θ ,,, lift_context #|Θ| 0 Ξ |- lift #|Θ| #|Ξ| t
            : subst s #|Ξ| (lift #|Θ| (#|Ξ| + #|Δ|) T)

Strengthening is the case `Θ = []`:

    typing_strengthening_subst : subslet Σ Γ s Δ -> big |- lift t : T -> small |- t : subst s #|Ξ| T

It is the composition of weakening by Θ and substitution of `s` for Δ. The
substituted copy of `lift t` is `t` again, so the instance never shows in
the subject: it is only used to remove Δ from the middle terms and the
types. Every equation is purely syntactic.

### 1d. Global environment form

    Σ' ⊆ Σ, t and T only use names in Σ':  Σ ;;; Γ |- t : T  ->  Σ' ;;; Γ |- t : T

This form is needed by V2 for S2(b) (finding 2 of the run 75 block in
`setmodel/NESTED_MODEL_HANDOFF.md`): a derivation of a source block can go
through constructors of the replaced container kn. It is the global
analogue of 1a and has the same obstruction (section 2). Its replacement
analogue (1c) is an interpretation of each removed declaration by
well-typed data in Σ'. For kn this is R1, "iso-first": every use of kn is
interpreted through `from_kn`, and the computation rules of kn must hold up
to convSpec0 in Σ'. That is a model or translation lemma, not a generic
strengthening lemma. Layer 1 covers only its local part: replacing a field
variable `x : kn args` by `from_kn y` with `y : tg args` is 1c with
`Θ := [y : tg args]` and `s := [from_kn y]`.

## 2. What the general form requires

The induction on 1a gets stuck at two rules:

- `type_Conv`: `t : A`, `A ≡ B`, where A is arbitrary and may mention Δ.
- `conv_Trans`: `t ≡ u`, `u ≡ v`, where the middle term u is arbitrary and
  may mention Δ.

The same goes for `conv_Conv` and for the type indices of `conv_PI`,
`conv_Construct_irr` and the η rules.

Recursing on these needs: *if two Δ-free terms are convertible in `big`,
then they are convertible in `small`*. That is 1b without the small-context
typing premises, and with an arbitrary middle term it is a
confluence/normalisation statement. Every term is reduced to a normal form
that does not mention Δ, and the derivation is rebuilt from the normal
forms. This is how `conversion_strengthening` works: it relies on `hNorm`
(deep normalisation), `hInj` (type-constructor injectivity) and
`hComparison` (declarative comparison injectivity).

- Upstream MetaCoq (`Bidirectional/BDStrengthening.v`) proves strengthening
  for bidirectional typing over untyped conversion. There it is easy:
  untyped reduction preserves `on_free_vars` and confluence lets the middle
  term be chosen. It relies on `PCUICConfluence`,
  `PCUICParallelReductionConfluence`, `PCUICSR` and `PCUICPrincipality`,
  none of which exist in this fork.
- These lemmas also would not transfer directly. Here `convSpec0` is typed
  and contains type-directed rules (`conv_PI`, `conv_η_fun`,
  `conv_η_record`, `conv_Construct_irr`, the up rules), so untyped
  confluence does not characterise it. The bridge "typed conversion =
  joinability + type-directed rules" is itself the hard theorem, and it is
  what `hComparison` states.
- Normalisation of the fork cannot be proved inside Rocq, which is why it is
  a section hypothesis.

Conclusion: route B (general 1a/1b) is conditional on the same hypotheses
as `conversion_strengthening`. It belongs next to it, in the safechecker
`Neutral` section, as a conditional lemma. That is a hypothesis already in
use, not a new axiom.

### Avoiding confluence by cleaning the middle term

- An "noccur projection" (replace the Δ variables in the middle terms by
  something Δ-free) has to preserve typing, because each convSpec0 rule
  requires both sides to be typed. So each Δ variable must be replaced by a
  term of its type in Γ, that is, by an instance `subslet Σ Γ s Δ`. This is
  exactly 1c. Variables cannot be replaced by an ill-typed dummy, because
  typedness is part of the judgment.
- Replacing a Δ variable by a fresh global axiom just moves the problem to
  the global form 1d.
- 1c applies when:
  - Δ consists only of let-ins (the instance is the bodies), or
  - each type of Δ is inhabited in Γ (or in a richer Γ ,,, Θ), or
  - in V2, the iso substitution of R1.
- 1c does not apply to arbitrary Δ: for example an empty type, or a Δ that
  is a hypothesis `False` in a context where the derivation actually uses
  it in a middle term.

## 3. Layers, files, estimate

| Layer | Content | File | Status |
|---|---|---|---|
| 1 | `typing_replace_context`, `convSpec0_replace_context`, `wf_local_replace_context` (+ `_lift` corollaries), strengthening with an instance `typing/convSpec0/wf_local_strengthening_subst(_lift)`, syntactic lemmas `lift_context_permute`, `subst_context_lift_context_cancel`, `subst_lift_replace`, `context_replace`, `weaken_replace_context` | `pcuic/theories/Typing/PCUICStrengthening.v` | built, 3 s |
| 1b | instance builders: let-only Δ (instance = bodies), one assumption with an inhabitant, `subslet` for `Θ := [y : tg args]`, `s := [from y]` (R1) | same file | ~1 run |
| 2 | 1a + 1b mutually, under `hNorm hInj hHeads hComparison`, using `typing_head_chain`, `typing_unique`, `annotated_typing_boundary`, `conversion_strengthening` | new `safechecker/theories/almost-untyped-template-checker/UntypedTypingStrengthening.v` | 4-8 runs (risks: wf_local of fix contexts, `conv_PI`/irrelevance sort preservation along a Chain, Case/Proj premises over Δ-dependent indices) |
| 3 | global form 1d: either R1/Design K (model of kn in Σ', V2-specific) or route B lifted to Σ ⊆ Σ' under the same hypotheses for both environments | setmodel or safechecker | open, needs a V2 decision |

Decision needed for V2: R1 iso-first (layer 1 plus a model of kn, no
hypotheses) or conditional strengthening (layers 2/3, which put
`hNorm`/`hInj`/`hComparison` on the V2 theorem).
