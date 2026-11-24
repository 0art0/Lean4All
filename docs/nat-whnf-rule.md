# A native Nat operation rule for the Template checker: design note

Status: step 0 of the "option C" ruling (give the Template checker's weak head
reduction a native Nat operation rule as in Lean's kernel). This note ends
with a STOP: the rule cannot be placed inside the reference `whnf_step`
without either redoing the completeness development or changing the PCUIC
side that the normalization assumption speaks about. Section 5 lists the
options. Nothing is implemented in the repository; an unverified prototype
outside the repository was used only to measure the benefit.

Each claim is tagged: [read] read in the code at commit f7e86ee8b, [measured]
measured on this machine, [reasoned] an argument not checked by a proof.

## 1. What exists today

### 1.1 PCUIC specification

- [read] A Nat literal is `tNat ind value` with `value : NatLit.natlit`
  (`pcuic/theories/PCUICAst.v:321`).
- [read] The only conversion rule that mentions literals is peeling:
  `Σ ⨾ Γ ⊢ tNat ind value ≡ nat_literal_view ind value : T`
  (`pcuic/theories/PCUICCumulativitySpec.v`, definition at :1132, rule at
  :1871). There is no rule for `Nat.add` or any other operation in
  `convSpec0`.
- [read] The deep normal form judgment has the matching single step
  `dn_nat_literal Γ ind value : normal_derivation (nj_step Γ (tNat ind value)
  (nat_literal_view ind value))`
  (`pcuic/theories/Conversion/PCUICDeepNormal.v:905`, certified twin in
  `PCUICNormalCertificate.v:943`). No operation step.
- [read] Operations are derived lemmas, parametric in a term `f` that
  satisfies defining equations given as conversions:
  `PCUICNatArithmetic.v` (`arithmetic_addition_equations Γ f` at :176,
  `arithmetic_addition_conversion` at :188 concluding
  `Σ ⨾ Γ ⊢ arithmetic_call key f (tNat a) (tNat b) ≡ tNat (NatLit.add a b) :
  literal_nat_type key`; open form `arithmetic_open_addition_equations f` at
  :252, two conversions in the context of two Nat variables, and
  `arithmetic_open_addition_instances` at :284, which turns the open
  equations of a closed `f` into the equations in every well formed context).
  Same pattern in `PCUICNatMultiplication.v`, `PCUICNatPower.v`,
  `PCUICNatShiftLeft.v`, `PCUICNatShiftRight.v`, `PCUICNatSubtraction.v`,
  `PCUICNatBoolean*.v`. The comment at `PCUICNatArithmetic.v:174` states the
  contract: the equations must be obtained by conversion checking the actual
  implementation.

### 1.2 Template weak head reduction

- [read] `whnf_step`
  (`safechecker/theories/template-cumulativity-checker/TemplateConversionPartial.v:347-374`)
  has no operation rule. A literal is peeled:
  `T.tNat ind value => call_whnf Γ (T.native_nat_constructor ind value)`, and
  `native_nat_constructor` (`template/theories/Ast.v:338`) returns
  `tConstruct ind 0 []` or `mkApps (tConstruct ind 1 []) [tNat ind previous]`.
  So a weak head normal form is never a `tNat`.
- [read] The application case reduces the head first
  (`let* f' := call_whnf Γ f`), and the constant case unfolds a body eagerly
  (`call_whnf Γ (subst_instance inst body)`). `p_application_step` (:302)
  then knows beta, the two quotient computations and fix unfolding.
- [measured] Consequence: `Nat.add a b` against a literal runs the structural
  recursion of `Nat.add` (through `Nat.rec` and `brecOn`) while the literal
  is peeled one successor at a time. `Nat.mul (Pw.k ⟨4, 1⟩) 8000 = 8000` takes
  6.8 s, linear in the literal.

### 1.3 The proposal layer

- [read] The mechanism is `utils/theories/CertifiedShortcut.v`: a proposal
  answers a request of the reference machine, and must satisfy
  `proposal_sound := forall a result, proposal a ↦ Some result -> graph
  reference a result` and `proposal_total`. The answer has to be exactly the
  answer of the reference graph, which is functional.
- [read] Arithmetic proposals answer `split_compare` requests with a Boolean
  (`template-typechecker/TemplateNatWorkerBackend.v:24`): both sides are
  reified by name based recognizers (`TemplateNatArithmeticEvaluator.v`, :166,
  :226, :331, :356), evaluated, and the answer is `NatLit.eqb a b`.
- [read] Soundness (`TemplateNatWorkerBackendProofs.v:55-140`) is semantic:
  the evaluator proves both sides convertible to literals, literal conversion
  is injective, and the completeness of the reference machine
  (`template_split_value_total`, under the normalization and injectivity
  hypotheses) shows that the reference graph returns the same Boolean. This
  works because a Boolean verdict is determined by convertibility.
- [read] Environment facts are established per firing, not once: every
  candidate numeral is verified by a run of the plain
  `isconv_template_split` (`TemplateNatCheckedNumeral.v:24-31`), and every
  operation node re-proves the defining equations of the operation by
  conversion (`TemplateNatAdditionFrameValidation.v:29`
  `arithmetic_validate_addition_frame`, and the multiplication and power
  twins). [measured] About 3550 such re-validations in the sine proof.
  The other agent's commits 2627d86f2 and f7e86ee8b add reuse of successful
  context evidence on top of this.
- [read] What is checked once per environment today: the shape of the
  literal Nat and Bool inductives
  (`template/theories/TemplateNatRegistration.v`, `template_literal_shapeb`,
  `template_literal_declarationb`, per completed declaration), and the
  quotient constants (`template_quot_registered`, `cst_quot`).

### 1.4 Lean's rule, for reference

- [read] `type_checker.cpp` (copy in
  `/home/rocq4lean/cslib-literal-metadata-20261120`): `reduce_nat e`: for one
  argument and head `Nat.succ`, whnf the argument, and if it is a literal or
  `Nat.zero` return the next literal; for two arguments and a constant head
  among add, sub, mul, pow, gcd, mod, div, beq, ble, land, lor, xor,
  shiftLeft, shiftRight, whnf both arguments and, if both are literals or
  `Nat.zero`, return the computed literal (a Bool constructor for beq and
  ble). `whnf` calls it after `whnf_core` and before `unfold_definition`;
  `lazy_delta_reduction` calls it on each side before any unfolding, when
  both sides are closed. There are size guards: a cap on the result size for
  add, sub, mul, succ, shiftLeft, and an exponent bound for pow. The
  operations are recognized by name; Lean does not check their definitions.

## 2. The rule as ruled (text)

Old (`whnf_step`, application case):

    | T.tApp f args =>
        let* f' := call_whnf Γ f in
        let '(f', prefix) := decompose_app f' in
        p_application_step Γ f' (prefix ++ args)

New, as the ruling describes it:

    | T.tApp f args =>
        match nat_operation_of universes f, args with
        | Some op, [a; b] =>
            a' <- call_whnf Γ a ;; b' <- call_whnf Γ b ;;
            match nat_value a', nat_value b' with
            | Some x, Some y =>
                match NatLit.nat_op_checked op x y with
                | Some r => call_whnf Γ (result_term r)
                | None => (old code)
                end
            | _, _ => (old code)
            end
        | _, _ => (old code)
        end

with these details.

- [reasoned] `nat_value` must read the two shapes that whnf returns
  (`tConstruct nat 0 []` and `mkApps (tConstruct nat 1 []) [x]`), and for a
  successor whose argument `x` is not a `tNat` it needs Lean's `Nat.succ`
  rule, that is a further whnf call on `x`. This is a loop of unbounded depth
  inside one step of the open recursion; it needs either a new request kind
  ("evaluate to a literal") or a result representation in which whnf may
  return `tNat` itself.
- [read] `NatLit.nat_op_checked` (`common/theories/NatLit.v:182`) already
  implements the operations with size guards modelled on Lean's
  (`nat_max_bits = 2^30`, exponent and shift bound `2^32`), and
  `nat_op_checked_spec` relates it to `nat_op_eval`.
- [measured] Recognizing only a syntactic constant head is not enough. With
  the prototype, `(Pw.k ⟨5, 3⟩) + 100000 = 100003` (through `HAdd.hAdd`)
  still times out, because the head `HAdd.hAdd ..` is reduced first and the
  constant case unfolds `Nat.add` eagerly; `Nat.add a b` never shows up as
  one application with a constant head. The rule therefore also has to sit
  in the application step after head reduction, and a registered constant
  must not be unfolded by the constant case when it is reached as a head.
  That changes the weak head normal form of the bare constant `Nat.add`.
- Partial application: no rule (the old code runs). Over-application cannot
  be well typed for these operations. `Nat.zero` and `Nat.succ` are
  constructors here and are covered by `nat_value`.
- Operations with PCUIC lemmas today: add, mul, pow, sub, shiftLeft,
  shiftRight, and the Boolean tests. Later work: div, mod, gcd, land, lor,
  xor, log2.
- Conversion side: try the rule on each side before unfolding either, as in
  `lazy_delta_reduction`.

## 3. Registration, checked once

- [reasoned] The evidence the rule needs for `Nat.add` is exactly
  `arithmetic_open_addition_equations f` for `f := tConst Nat.add []`: two
  conversions in the context of two Nat variables. It can be checked by the
  existing sound conversion checker when the declaration of the constant is
  completed, in the same pass that runs `template_literal_declarationb`, and
  the verdict stored with the environment summary, like the literal
  inductives and the quotient names. No trusted input: an environment whose
  `Nat.add` is an axiom, an opaque constant, or a different function fails
  the check and simply gets no rule for that name.
- [reasoned] The Template soundness proof then uses
  `arithmetic_open_addition_instances` and `arithmetic_addition_conversion`
  once per firing as lemmas (no conversion run), in every context, including
  open arguments: the rule only fires when both arguments have reduced to
  literals, and the PCUIC lemma holds in every well formed context.
- Soundness counterexamples looked for and not found, given the checked
  registration: open arguments (covered by the lemma), arguments that are
  literals only after delta (the rule calls whnf, and whnf is sound), a
  fake `Nat.add` (rejected by the registration check), huge results (the
  size guards make the rule decline, they do not make it wrong).

## 4. Proof impact, and why this stops

Soundness of the new case is local and follows from section 3.
Completeness is the problem.

- [read] The checker roots are equivalences with termination, for instance
  `isconv_template_split_total`
  (`TemplateConversionSplitTotality.v:1207`): for typed `t`, `u` the run
  returns `Some answer` and `answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥`.
- [read] Head progress is proved by following the PCUIC head reduction of the
  normal derivation given by the normalization assumption, one step at a
  time. `template_head_contraction`
  (`TemplateConversionFoundations.v:1172`) lists the PCUIC head steps (local
  definition, delta, zeta, beta, the two projection steps), and
  `template_partial_contraction_prefix` (`TemplateConversionPartialProofs.v:1568`)
  proves for each of them
  `template_generic_prefix Γ t u := forall result, whnf-call u result ->
  whnf-call t result` (:1345): the Template whnf of the redex returns the
  SAME TERM as the Template whnf of the reduct. The progress lemma
  (`template_partial_step_continuation`, :3170-3195) concludes that whnf
  returns `trans parent.(head_task_end)`, the translation of the PCUIC head
  normal form itself. The well founded order
  (`template_partial_evidence_lt`, :73) is on the sizes of the PCUIC
  certificates of those very terms.
- [reasoned] A native step breaks this invariant. `Nat.add 2 3` would return
  `succ [tNat 4]`, while the PCUIC head normal form of the same term, which
  is what the delta step and the rest of the derivation lead to, is
  `succ [t]` for a term `t` that is the unevaluated recursive call. The two
  are convertible but not equal, so: the delta case of the prefix theorem is
  false at a registered head; the result is no longer the translation of the
  PCUIC head normal form; and the fresh literal has no certificate below the
  parent in the evidence order. Every consumer of whnf in the completeness
  layers (PartialProofs, HeadRanks, DeltaFree*, HeadStable*, Fusion,
  PrefixWork*, the Split* files, the untyped checker twin through
  `UntypedConversion.whnf`, and `TemplateStaged.v:982-1273`) relies on this
  syntactic agreement. The directory is about 50k lines.
- [reasoned] The proposal layer does not face this problem and its mechanism
  cannot be reused for a whnf rule: it answers comparison requests, whose
  Boolean answer is determined by convertibility. A whnf answer is a term,
  and `proposal_sound` requires the reference graph's own term.
- Termination of the argument calls is not the obstacle: the arguments are
  typed, so they have their own normal derivations. The obstacle is that the
  proof has no way to relate what whnf returns afterwards to the derivation
  it is following.

## 5. Options (decision needed)

A. Rule in the reference `whnf_step`, PCUIC untouched. Root statements and
   assumptions keep their text. Requires restating head progress and every
   comparison agreement "up to literal folding" (a relation between the
   Template result and the PCUIC head normal form, with a new measure for
   literals created by the rule), through all the layers listed above. No
   new assumption is expected, but this is a rewrite of the completeness
   development, not a new case in it, and I cannot promise the measure
   exists before trying.

B. Rule in PCUIC as well: a native head step in the head reduction and in
   the normal derivation judgment (`dn_*`), so that the Template step again
   simulates one PCUIC step. The Template proofs then get a genuine new
   case. But the judgment that the normalization assumption quantifies over
   changes, so the assumption changes meaning, and determinism of deep
   normal forms has to be re-proved with two ways to reduce `Nat.add 2 3`
   (or the delta step has to be forbidden at registered heads, which makes
   the PCUIC judgment depend on the registration). This is the STOP case of
   the brief: it touches an assumption.

C. Lean's rule as a certified shortcut instead of a reference rule: a
   separate evaluator, the reference `whnf_step` plus the native case of
   section 2 (including the application step placement and the literal
   loop), run with a step budget and declining when the budget is
   exhausted; used as a proposal on comparison requests at the registered
   Nat and Bool types (evaluate both sides to literals, answer by literal
   equality), with the registration of section 3. It needs only soundness
   of the evaluator (the new case, plus the existing whnf soundness made
   parametric in the extra case); `proposal_sound` then follows from
   reference completeness and literal injectivity exactly as for the
   existing arithmetic proposals, and `proposal_total` from the budget.
   Roots, assumptions and the reference machine are untouched. Costs: it is
   still a layer, not a rule of the reference machine; it introduces a step
   budget, which the present design documents avoid; it accelerates only
   comparisons whose two sides are Nat or Bool valued (the three
   reproducers and the sine stall are of this kind), not a Nat operation
   that is the scrutinee of a match inside a comparison at another type.
   It replaces the name based recognizers and the per firing frame
   validations for the cases it covers.

Recommendation: C, then decide on A with the measurements in hand.

## 6. The existing proposal layer

Whatever option is chosen, keep it for now (new mechanism first, existing
proposals as fallback). Removal is later work.

## 7. Prototype measurements (unverified code, outside the repository)

The extracted `whnf_step` was patched by hand in a scratch copy of
`pipeline/_build` (operations add, mul, sub, div, mod, pow, beq, ble,
recognized by name, no registration check). Two variants: v1 fires only at a
syntactic constant head; v2 does not unfold a registered constant in the
constant case and fires in the application case after head reduction, as
section 2 requires. [measured], 8 GB address space:

| input | today | v1 | v2 |
| --- | --- | --- | --- |
| `Nat.mul (Pw.k ⟨4, 1⟩) 8000 = 8000` | 6.8 s | 0.03 s | 0.03 s |
| `Mon.code_k 10 (.mult ⟨5,1⟩ (.mult ⟨0,3⟩ .unit)) = 100003` | timeout 60 s | 0.04 s | 0.04 s |
| `Nat.add (sumk [1,2]) 100000 = 100003` | timeout 40 s | 0.03 s | 0.03 s |
| `Nat.pow 10 (Pw.x ⟨5,1⟩) = 100000` | timeout 60 s | 0.03 s | 0.03 s |
| `Nat.ble 100000 (Nat.add (Pw.k ⟨5, 3⟩) 100000) = true` | timeout 40 s | 0.03 s | 0.03 s |
| `(Pw.k ⟨5, 3⟩) + 100000 = 100003` (through `HAdd.hAdd`) | timeout 40 s | timeout 30 s | 0.03 s |
| `Complex.sin_bound._proof_1_4` | timeout 60 s | timeout 240 s | timeout 120 s |

The rule alone does not make the sine proof pass. [measured] With v2 the
rule fires about 9700 times in the first 20 s of checking (ble 4721, add
3873, beq 662, mul 364, pow 109, sub 26) and declines about 28000 times,
always on open arguments (the per-firing validations of the defining
equations by the existing proposal layer). After that the firing rate drops
from about 2500 per second to about 180 per second until the timeout, and
the only firings left are `Nat.ble` on values between 0 and 3. So the unary
countdown on `100003` is gone, and a second bottleneck remains that this
work did not diagnose. Candidates [reasoned, not checked]: the cost of the
per-firing validators, or a recursion that is not arithmetic on literals.
It should be profiled before any option of section 5 is implemented for the
sake of this proof.

These numbers bound what a rule inside whnf (options A, B) gives. Option C
was not prototyped at the time; section 8 does it.

## 8. Option C: design, prototype, and where it stops (2026-11-24)

Status: designed and prototyped in scratch (unverified OCaml outside the
repository). Not implemented in Rocq: its soundness needs one theorem the
repository does not have (8.5). Nothing of option C is in the checker.

### 8.1 The evaluator

The evaluator is a second body over the request language of
`TemplatePartial.step`. It does not copy `whnf_step`; it wraps it at request
level, so the reference step is unchanged and its roots are untouched.

- `request_whnf Γ (tConst op u)` with `op` a registered operation returns
  the constant itself instead of unfolding it.
- For any other weak-head request it runs the reference `whnf_step`. Nested
  requests issued by that step are answered by the evaluator body again, so
  the native case applies at every depth.
- When the answer is `mkApps (tConst op u) [a; b]` with `op` registered, it
  runs the literal loop on `a` and on `b` (weak-head request, then `tNat`,
  the zero constructor, or the successor constructor applied to a term the
  loop accepts). If both are literals and `NatLit.nat_op_checked` accepts
  the sizes, the answer is the literal result (through
  `native_nat_constructor`, so that no `tNat` is returned as a head, as in
  `whnf_step`) or the Bool constructor. Otherwise it unfolds `op` and
  requests the weak head of the body applied to `a` and `b`.

Registered operations in the prototype: `Nat.add`, `sub`, `mul`, `div`,
`mod`, `pow`, `beq`, `ble`, `shiftLeft`, `shiftRight`. The two shifts are
necessary: without them the sine proof stalls inside the unary unfolding of
`Nat.shiftLeft` at its 258th evaluator request (`Bool` constructor against
`Int.beq'`).

### 8.2 Which requests it answers

It is a proposal of the existing shortcut driver
(`template_shortcut_driver`), next to `arithmetic_checked_proposal`. It
answers `split_compare Γ A s Γ A s t u` when `A` is the registered Nat or
Bool inductive and one side is a literal form (a `tNat`, a Nat or Bool
constructor, a successor application, `OfNat.ofNat _ (tNat n) _`, or a
registered operation applied to two arguments) while the other side is
reducible (application, constant, match, projection, let). It evaluates
both sides and answers `Some (Some (NatLit.eqb a b))` on two Nat literals,
the equality of the two Bool constructors on Bool, and declines otherwise.
The `OfNat.ofNat` and operation forms are necessary: without them the
probe at `Nat.mul x 100000 =?= OfNat.ofNat Nat 100000 inst` is not selected
and three reproducers (S1.q5, S3.g6, S3.g7) keep timing out.

A proposal that declines after a long evaluation costs that evaluation, and
a proposal that does not return makes the request not return. The prototype
shows no such case on the 38 reproducers and the 105-entry manifest.

### 8.3 Soundness statement

`proposal_sound (TemplateSplit.step Σ universes) evaluator_proposal`, with
`proposal_total`, as for `arithmetic_worker_compare_proposal_sound`. Given
that, `template_shortcut_backend` applies unchanged and no root statement
moves. The proof would follow the existing one: validate the context
(`arithmetic_context_validated`), show that each evaluated side is
convertible to its literal at the registered type, then conclude with the
reference completeness (`template_split_value_total`) and
`literal_conversion_injective`.

### 8.4 Registration

Once per environment, by conversion checking each operation's defining
equations against its actual body, giving the `arithmetic_*_equations`
records of PCUICNatArithmetic.v and its twins (`arithmetic_open_addition_
equations`, `arithmetic_addition_conversion`, and the multiplication,
power, shift, subtraction and Boolean files). The evaluator needs the closed
instances only (`op (tNat a) (tNat b) ≡ tNat (f a b)`), in the validated
context.

### 8.5 Where it stops

The step "each evaluated side is convertible to its literal" needs:

> If every nested request of `whnf_step Σ universes Γ t` is answered by an
> oracle whose weak-head answers are convertible to their inputs (and whose
> inference, sort and comparison answers are sound), then the answer of
> `whnf_step` is convertible to `t`.

The repository has no such step-local statement. What it proves about weak
heads is about the whole reference graph: `obligation_whnf` of
`untyped_soundness_obligations`, and the totality theorems of
TemplateConversionSplitTotality.v, are of the form "the reference graph on
the translation of `t` returns the translation of the PCUIC head normal
form". The evaluator runs `whnf_step` under another body, so these do not
apply to it. The missing theorem covers beta, delta, let, fixpoint
unfolding, matches (including the singleton rule and its comparison),
projections and quotients, each on Template terms against typed PCUIC
conversion. It is a new development of the size of a soundness proof for
the reducer, not an assumption that can be discharged from what exists.
Landing option C without it would add an assumption, which is excluded.

### 8.6 A weaker variant that existing theorems cover

Variant C': the native case applies only to registered operations that are
syntactically visible in the compared terms; every other subterm is
evaluated by the unmodified reference weak head followed by the literal
loop. Its soundness follows from `obligation_whnf` on the reference graph
plus the closed `arithmetic_*_conversion` instances and congruence. It is
close to what the existing tree arithmetic worker already does, so it
belongs with that layer (TemplateNat* files, under active change by another
line of work) and was not written here.

### 8.7 Composition

With the proposal layers: the evaluator is tried after
`arithmetic_checked_proposal` declines, on a wider term selection, with the
request-level selection unchanged. With the weak-head replay
(`TemplatePartial.whnf_share`, pipeline/whnf_memo.ml): reference requests
and evaluator requests have different graphs, so their answers must not
share entries; the prototype puts one bit in the key. Replay inside the
evaluator needs the uniqueness of the evaluator graph, which
`graph_functional` gives for any body.

### 8.8 Prototype measurements

Scratch prototype on the extracted code of a8d77169b, 300 s budget, single
runs on a shared machine. "eq" is the physical equality answer of
`eqb_template_term`, "replay" is the weak-head replay at step level (the
prototype one, global table), C is the evaluator of 8.1 and 8.2 with the
wide selection. Times in seconds.

| target | base | eq | eq + replay | C + eq + replay | C' + eq + replay |
|---|---|---|---|---|---|
| `link2._proof_40` | 16.4 | 16.2 | | 7.9 | 7.7 |
| `o3` | 0.66 | 0.66 | | | 0.46 |
| `o4` | timeout | 289.9 | 43.9 | 1.64 | 5.4 |
| `balance!_eq_balanceₘ` | 24.8 | 21.8 | | | 21.3 |
| `Complex.sin_bound._proof_1_4` | timeout | timeout | timeout | 32.6 | timeout (150 s) |

Sine ablation (C with the wide selection): C alone, C + eq, C + eq with
replay restricted to evaluator requests: timeout. C + replay: 79.2. C + eq
+ replay: 32.6. C + eq with the upstream per-root table made persistent
instead of the step-level replay: 157.5. So sine needs the evaluator (with
the shifts) and the step-level replay together.

Reproducers (38 files, 60 s each): base 26 accepted, 12 timeouts. C + eq +
replay with the narrow selection: 35 accepted; the three left (S1.q5,
S3.g6, S3.g7) are accepted in 0.03 s each with the wide selection. C' + eq
+ replay: S1.p5, q5, r5, S2.e5, S3.d5, d6, g6 newly accepted; O1.o4, O1.o5,
S1.m5, S2.w5, S3.g7 still time out. No verdict flip against base, and the
manifest stays at 105 of 105, in the configurations run (narrow C; C' was
measured under load and three of its timeouts were load: O1.o2 runs in 17 s
alone).
