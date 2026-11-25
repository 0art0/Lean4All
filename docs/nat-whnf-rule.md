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

## 9. The oracle-soundness theorem for option C: statement and plan (2026-11-24)

User ruling of 2026-11-24: develop the theorem that section 8.5 lacks. This
section fixes the statement before any code. Nothing here changes a root
statement, adds an assumption, or weakens an existing lemma; the reference
reduction (`TemplatePartial.whnf_step`, `TemplatePartial.step`) is not edited.

### 9.1 What the proposal obligations actually need

The proposal is consumed by `template_shortcut_driver`
(`TemplateCertifiedStrategy.v`), which asks for

    proposal_sound (@template_split_body _ _ reference) proposal
    proposal_total proposal

with (`utils/theories/CertifiedShortcut.v`)

    proposal_sound := forall a result, proposal a ↦ Some result -> graph reference a result
    proposal_total := forall a, defined (proposal a)

Three facts follow from these definitions.

1. `proposal_total` has no typing hypothesis. The evaluator must therefore
   terminate on every input, typed or not: it carries a step budget. Since
   `whnf_step` contains no guard node (`o_grd`), the evaluator can be a plain
   Rocq function, structurally recursive on a fuel, that interprets the
   request tree of `whnf_step`. The proposal is then `p_ret` of a total
   function and `proposal_total` is immediate (`hasdef_ret`), plus the
   existing totality of the validation steps
   (`arithmetic_context_validate_correct`,
   `arithmetic_numeral_term_check_correct`). No completeness of the evaluator
   is needed: when it runs out of budget or does not reach two literals, the
   proposal declines (`Some None` is never produced; it answers `None`) and
   `shortcut_body` runs the reference.

2. `proposal_sound` asks that the answer be in the reference graph. The
   proposal answers `split_compare Γ A s Γ A s t u` with
   `Some (NatLit.eqb a b)`, for `true` and for `false` alike. The existing
   lemma `arithmetic_worker_evaluated_comparison`
   (`TemplateNatWorkerBackendProofs.v`) already turns

       value_correct t ind a   and   value_correct u ind b

   (a typed PCUIC preimage of each side, convertible to the literal) into
   graph membership of `Some (NatLit.eqb a b)`: the answer `true` by
   conversion transitivity, the answer `false` by
   `literal_conversion_injective`, and membership in the graph (rather than
   mere truth of the answer) by reference completeness,
   `template_split_value_total`. So the `false` answer and the graph
   membership cost nothing new. What is new is only

       evaluator Γ' t' = literal a,  t typed at the literal type, trans t = t'
       ->  Σ ⨾ Γ ⊢ t ≡ tNat ind a : literal_nat_type

   that is: **the evaluator's output is PCUIC-convertible to its input, at
   typed inputs.**

3. That statement cannot be obtained from the reference's whole-graph
   theorems. Reference soundness of whnf (`untyped_local_sound`,
   `UntypedLocalSoundness.v`) is derived from totality
   (`source_value_head_total`) and `graph_functional`: it speaks of the one
   answer the reference returns, and the evaluator's answers are different
   terms (a literal where the reference has an unfolded recursor). A check of
   the evaluator's answer by the reference comparison would cost what the
   proposal is meant to avoid. So the evaluator's soundness has to be proved
   on the evaluator, and since the evaluator is `whnf_step` whose nested
   requests are answered by the evaluator itself, the induction on the fuel
   needs exactly a step-local statement: one execution of `whnf_step` whose
   nested answers are sound returns a sound answer. There is no such lemma
   today (the per-step lemmas inside `TemplateConversionPartialProofs.v`
   are forward: from a PCUIC step to a Template execution, for completeness).

A cheaper statement does exist for a weaker evaluator (section 8.6, C'),
not for this one.

### 9.2 The theorem

Soundness of one whnf answer is the existing notion
(`UntypedConversionSoundness.v:167`), kept with its side condition (the
normalization assumption does not reduce proofs, so the statement is at
relevant types, as for the reference):

    Definition whnf_sound (Γ' : Ast.context) (t' : Ast.term) (r : option Ast.term) : Prop :=
      forall Γ t A s, Γ' = trans_local Γ -> t' = trans t ->
        Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ A : tSort s -> Sort.is_sprop s = false ->
        forall w, r = Some w -> ∥ ∑ t0, (trans t0 = w) × Σ ⨾ Γ ⊢ t ≡ t0 : A ∥.

A fully applied `tInd` or `tConstruct` node translates to an application
whose head atom has no typed preimage, so `whnf_sound` says nothing about the
answer on that head; the oracle must leave such atoms alone:

    Definition whnf_stable (t' : Ast.term) (r : option Ast.term) : Prop :=
      match t' with
      | Ast.tInd _ _ | Ast.tConstruct _ _ _ => forall w, r = Some w -> w = t'
      | _ => True
      end.

An oracle is an answer relation on requests. It is sound when its whnf
answers are sound and stable and it never accepts a comparison (the
evaluator answers every `request_compare` with `None`, as
`TemplatePartial.step` does, so the singleton rule of a match never fires
inside the evaluator; the prototype measured in 8.8 already ran this way):

    Definition oracle_sound (call : forall q, template_response q -> Prop) : Prop :=
      (forall Γ t r, call (request_whnf Γ t) r -> whnf_sound Γ t r /\ whnf_stable t r) /\
      (forall Γ A s t u r, call (request_compare Γ A s t u) r -> r <> Some true).

**Theorem (step-local soundness of the reference whnf step under an oracle).**
In the section context of the existing soundness files (`wfΣ`, `hInj`,
`hHeads`, `hNorm`, `hComparison`, `translated : trans_global_decls
Σ.1.(declarations) = Some declarations`, `universes = template_universes Σ`):

    Theorem whnf_step_oracle_sound call : oracle_sound call ->
      forall Γ t r,
        template_exec_with call (fun _ _ => True)
          (TemplatePartial.whnf_step declarations universes Γ t) r ->
        whnf_sound Γ t r /\ whnf_stable t r.

`template_exec_with` (`TemplateConversionVerdicts.v:160`) is the existing
execution relation of a request tree against an answer relation. The
hypotheses `hInj`, `hHeads`, `hNorm`, `hComparison` are the ones every
existing proposal proof already takes; no new one.

**Corollary (the evaluator).** With `nat_eval ops fuel Γ t : option Ast.term`
the evaluator of 8.1 (a `Fixpoint` on `fuel`), and `ops_registered Σ ops`
the registration evidence of 9.4:

    Theorem nat_eval_sound ops fuel Γ t : ops_registered Σ ops ->
      whnf_sound Γ t (nat_eval ops fuel Γ t) /\ whnf_stable t (nat_eval ops fuel Γ t).

By induction on `fuel`: the nested answers are `nat_eval ops fuel'` at a
smaller fuel, sound by the induction hypothesis, so the theorem applies to
the `whnf_step` layer; the three evaluator rules of 8.1 are added on top
(9.3, last block).

**Corollary (the proposal).** `proposal_sound (TemplateSplit.step declarations
universes) nat_eval_proposal` and `proposal_total nat_eval_proposal`, in the
form `template_shortcut_driver` takes, by 9.1.

### 9.3 Proof plan, case by case

Two existing results carry every reduction case.

* `computation_step_sound`
  (`pcuic/theories/Conversion/PCUICComputationalNormalCertification.v:153`):
  `whred1 Σ Γ t u -> Σ ⨾ Γ ⊢ t : T -> (Σ ⨾ Γ ⊢ u : T) × (Σ ⨾ Γ ⊢ t ≡ u : T)`.
  A PCUIC weak head step (`whred1`, a `normal_derivation` of `nj_step`,
  `PCUICDeepNormal.v:911`), lift steps included, is a typed conversion.
* The erasure simulation (`PCUICErasureSimulation.v`): `erase_step` maps a
  `whred1` step to either an erasure-preserving step or an `erased_step`;
  `erased_step_unique`. With `hNorm`, a typed term at a relevant type has a
  `whred` sequence to a weak head normal form, whose erasure is stuck
  (`erasure_normal_determinism`, `PCUICErasureNormalDeterminism.v:5375`).

So for a typed PCUIC term `T0` whose translation is a Template redex with
contractum `c'`, the PCUIC reduct `T1` with `trans T1 = c'` and
`T0 ≡ T1` is obtained either directly (build the `dn_*` step: beta, zeta,
rel, delta, projection, where the PCUIC redex is syntactically forced by the
inversion lemmas below) or by extraction (the first step of the normal
derivation of `T0` that changes the erasure; uniqueness of erased steps
identifies its result). The trans equations for the contracta are the
existing `template_partial_simulate_{beta,zeta,rel,delta,projection,
cofix_projection,constructor}` (`TemplateConversionPartialProofs.v:1452-1554`).

Backward inversion of `trans` (from the shape of the Template term to the
PCUIC term below its lifts) exists piecewise in
`almost-untyped-template-checker`: `trans_rel_inv`, `trans_const_inv`,
`trans_proj_inv` (`UntypedNeutralSoundness.v`), `trans_case_inv`
(`UntypedCaseAssembly.v`), `trans_fix_inv`, `trans_cofix_inv`
(`UntypedFixSoundness.v`), `lambda_source`
(`UntypedConversionStepSoundness.v:315`), `trans_construct_shape`,
`trans_ind_shape` (`UntypedGlobalCompleteness.v`), `typed_trans_shape`
(`UntypedHeadCompleteness.v`). Execution inversion:
`template_exec_with_inv`, `_bind_inv`, `_action_inv`, `_head_inv`
(`TemplateConversionPartialProofs.v:414-468`); the proof has the shape of
`template_whnf_invariant_holds` (same file, :798), a per-step invariant
proved by cases on `whnf_step`.

Cases of `whnf_step Γ' t'` with `t' = trans t`, `t` typed at a relevant type:

| Template case | result | argument |
|---|---|---|
| `tRel k`, body | oracle on the lifted body | `trans_rel_inv`; `dn_rel` step; `computation_step_sound`; oracle soundness at the reduct; transitivity |
| `tRel k`, no body; `tConst` without body; atoms; default | `Some t'` | reflexivity; stability holds by `w = t'` |
| `tConst kn u`, body | oracle on the instantiated body | `trans_const_inv`; `translated` to read the PCUIC declaration (`template_partial_simulate_delta`); `dn_delta` |
| `tLetIn` | oracle on the substituted body | let inversion; `dn_zeta`; `template_partial_simulate_zeta` |
| `tCast` | oracle on the inner term | no PCUIC term translates to a cast: vacuous |
| `tNat ind n` | oracle on `native_nat_constructor ind n` | `dn_nat_literal` (`tNat ind n` steps to `nat_literal_view ind n`), whose translation is the Template constructor form |
| `tApp f args`, head answer `f'` | `p_application_step` on the regrouped spine | spine inversion of `t` through lifts (`typed_trans_shape`, `template_mkApps_components_typed`); if the PCUIC head is a term, oracle soundness on it and congruence of the spine (the function type of a relevant application is relevant: `app_function_relevant`); if the node is a fully applied `tInd` or `tConstruct`, stability gives `f' = f` and the answer is `t'` |
| ... beta | oracle on the contractum | `lambda_source`; first erasure-changing step of the spine is `es_beta`; extraction |
| ... `Quot.lift`, `Quot.ind` | oracle on the applied function | oracle on the matched argument (relevance from `template_quot_relevance`), congruence, then `es_quot_lift` / `es_quot_ind` by extraction; `p_quot_mk_spine` mirrors `quot_mk_spineb` |
| ... `tFix` | oracle on the unfolded body | `trans_fix_inv`; oracle on the recursive argument (relevance from `template_fix_relevance`), congruence (`es_fix_arg` is the PCUIC counterpart); constructor head by `trans_construct_shape`; `es_fix` by extraction |
| ... other head | `Some (mkApps f' args)` | congruence only |
| `tCase`, irrelevant singleton | `None` or `Some t'` | the guard is a compare request, never `Some true` under `oracle_sound`; reflexivity |
| `tCase`, relevant | iota on the oracle's scrutinee | `trans_case_inv`; oracle on the scrutinee (a relevant inductive type), congruence of the match in its scrutinee; `es_iota` by extraction; `template_masked_compare`, `template_fields_context`, `template_context_values` against `iota_red` as in `template_generic_whnf_case` |
| `tCase`, stuck | `Some (tCase ci p c' brs)` | congruence |
| `tProj`, constructor | oracle on the field | `trans_proj_inv`; oracle on the record (relevant by `projection_record_relevant`), congruence; `es_proj` |
| `tProj`, cofix | oracle on the unfolded projection | `trans_cofix_inv`; `es_cofix_proj` |
| `tProj`, stuck | `Some (tProj pr c')` | congruence |

Evaluator rules on top (corollary `nat_eval_sound`):

1. `request_whnf Γ (tConst op u)` with `op` registered: answer `Some t'`,
   reflexivity.
2. answer `mkApps (tConst op u) [a; b]` and both arguments evaluate to
   literals `m`, `n`: the arguments are typed at the literal type (spine
   inversion of the typed preimage, type of the registered constant), the
   literal loop gives `a ≡ tNat ind m` and `b ≡ tNat ind n` (whnf soundness,
   then `tNat` versus zero and successor constructors: `dn_nat_literal`
   backwards, `PCUICNatLiteralView`, `literal_nat_next`), congruence of the
   application, and the closed instance of the registered operation:
   `arithmetic_addition_conversion` (`PCUICNatArithmetic.v:188`) and its
   twins in `PCUICNatMultiplication`, `PCUICNatPower`, `PCUICNatSubtraction`,
   `PCUICNatShiftLeft`, `PCUICNatShiftRight`, and `PCUICNatBoolean` for the
   Boolean tests; `nat_op_checked_spec` (`NatLit.v`) relates the guarded
   operation to `nat_op_eval`.
3. otherwise unfold `op`: the delta case above, under the spine.

`div` and `mod` have no PCUIC lemma today (no `PCUICNatDivision`); they are
left out of the first version and listed in 9.6.

### 9.4 Registration, once per checked declaration

For each operation the evidence is the existing record on the closed
constant `f := tConst op []`: a typing `Σ ⨾ [] ⊢ f :
arithmetic_binary_type key` and `arithmetic_open_addition_equations f`
(respectively the multiplication, power, subtraction, shift and Boolean
records). `arithmetic_open_addition_instances` turns it into
`arithmetic_addition_equations Γ f` for every well formed `Γ`, so the
evaluator needs no per-firing validation of the operation.

The check that produces the evidence is the existing validator
(`arithmetic_validate_addition_frame` and its twins,
`TemplateNatCheckedNumeral.v` and the `TemplateNat*` stage files), run once
on the empty context when the environment summary is built, next to the two
checks that are already once-per-environment
(`template/theories/TemplateNatRegistration.v`: literal shapes; quotient
constants). The summary stores the list `ops : list (kername × nat_op)` of
names that passed; `ops_registered Σ ops` is the proposition "every entry of
`ops` has its record", proved by the validators' existing correctness
lemmas. The proposal receives `ops` as data and `ops_registered` as a
section hypothesis discharged where the environment is assembled, like
`translated`.

What stays per firing: the request's context and the two sides must have
typed PCUIC preimages (`arithmetic_context_validate`,
`arithmetic_numeral_term_check`), because `proposal_sound` quantifies over
all requests, typed or not. This is one inference per side per firing. The
prototype did not pay it (see risks).

### 9.5 Size and files

New files (no existing proof is restructured):

| file | content | estimate |
|---|---|---|
| `safechecker/theories/almost-untyped-template-checker/OracleWhnfStatement.v` | `whnf_stable`, `oracle_sound`, statement | 60 lines |
| `.../OracleWhnfInversion.v` | spine inversion through lifts, congruences in head, scrutinee, record, recursive argument | 500 to 800 |
| `.../OracleWhnfReducts.v` | reduct extraction from the normal derivation; one lemma per contraction | 800 to 1200 |
| `.../OracleWhnfSoundness.v` | the theorem, by cases on `whnf_step` | 700 to 1000 |
| `safechecker/theories/template-typechecker/TemplateNatEvaluator.v` | `nat_eval`, literal loop, selection | 250 |
| `.../TemplateNatEvaluatorProofs.v` | `nat_eval_sound`, proposal soundness and totality | 600 to 900 |
| `.../TemplateNatEvaluatorRegistration.v` | `ops_registered`, once-per-environment check | 300 |

Existing files touched in step 2 only: `TemplateNatContextStage.v` (compose
the proposal and its selection in `arithmetic_worker_driver`), the
environment summary that stores `ops`, extraction lists, `_RocqProject`.
Total: 3000 to 4500 lines of proof, the bulk in the application, match and
fixpoint cases.

### 9.6 Risks

1. **Size.** The backward direction (Template redex to PCUIC step) has not
   been written anywhere in the development; every case meets lifts
   (`tUp`, `tUpA`) and annotated spines. The quotient and fixpoint cases
   have side conditions on erased data (relevance) that the Template step
   re-checks with `template_quot_relevance` and `template_fix_relevance`;
   their agreement with the PCUIC conditions is used forward today and is
   needed backward.
2. **Truth of the theorem.** No counterexample is known: every rule of
   `whnf_step` mirrors a conversion rule, and an unnormalized oracle answer
   only makes the step stop earlier (a stuck result is sound by
   congruence). The point to watch is a Template side check weaker than the
   PCUIC side condition at typed inputs (iota's `template_masked_compare`,
   the two relevance readers); if one is found the theorem needs an extra
   check in the evaluator, not a change of the reference.
3. **Per-firing typing cost.** `proposal_sound` gives no typing of the
   request, so the proposal re-infers both sides, as the arithmetic
   proposals do (about 3550 re-validations in sine today). The probe has
   already inferred both types before it calls the proposal; passing that
   evidence would need a typed variant of `proposal_sound` in
   `template_shortcut_driver` (a change of an internal statement, not of a
   root). Measured timings of 8.8 are a lower bound until then.
4. **Operations without lemmas.** `div`, `mod` need PCUIC equations
   (`PCUICNatDivision`) before they can be registered.
5. **Fuel in extraction.** The budget is a `nat` in Rocq; its extracted
   representation and the replay table of 8.7 (keyed separately from the
   reference) are step 2 matters.

### 9.7 Status of the proof (2026-11-24)

Proved, compiled, without `Admitted` and without new assumptions (files in
`safechecker/theories/almost-untyped-template-checker/`):

- `OracleWhnfStatement.v`: `whnf_stable`, `oracle_answer`, `oracle_run`, the
  statement `whnf_step_oracle_sound_statement` (a definition), inversion of
  executions, `reaches` and its closure under conversion, weak head steps and
  the two lift nodes.
- `OracleWhnfAtoms.v`: `typed_relevant`, `reaches_lifts`, and the cases of a
  variable, a constant, a let and a literal (`step_rel`, `step_const`,
  `step_let`, `step_nat`, `step_same`).
- `OracleWhnfApp.v`: the application case. `spine_head` replaces the head
  atom of a Template spine by the oracle's answer through application nodes
  and lifts; `beta_head` and `beta_spine` contract a lambda, also below arity
  lifts (`upA_beta_step_comparison_sound`); `application_step` and `step_app`
  conclude for every head but a fixpoint and a registered quotient constant.
- `OracleWhnfSoundness.v`:

  ```
  Theorem whnf_step_oracle_sound_modulo :
   fix_heads_sound -> quot_heads_sound -> proj_step_sound -> case_step_sound ->
   whnf_step_oracle_sound_statement.
  ```

The four premises of that conditional theorem are proved as well, and the
theorem holds without premises:

```
Theorem whnf_step_oracle_sound : whnf_step_oracle_sound_statement.
```

that is, for every `Γ t r`, an execution `oracle_run (TemplatePartial.whnf_step
declarations universes Γ t) r` gives `whnf_sound Γ t r /\ whnf_stable t r`. Its
`Print Assumptions` lists Rocq's primitive integer, float and string axioms
only. The oracle definition of section 9.2 is unchanged.

How the four premises were obtained. The source preservation of the opaque
weak head exposure (`TemplateConversionDeltaFree*Soundness.v`,
`TemplateConversionDeltaFreeApplications.v`, `TemplateConversionDeltaFreeSteps.v`)
already dispatches the projection, case, fixpoint and quotient steps of the
reference `whnf_step` at typed relevant sources, side conditions of the PCUIC
rules included (instance agreement through `chain_ind_collapse`, relevance of
the recursive argument, the quotient typing). Those proofs use their call
invariant in two places only: a nested whnf answer preserves its source
(`under_head_call`), and a singleton guard answered `true` is a conversion.
Since existing statements must not change, five files were at first copies of
them with the invariant replaced by a predicate `P` and those two facts as
hypotheses `head_call` and `compare_call` (the copies are gone since section
9.9, which proves each lemma once in its home file):

- `OracleWhnfApplications.v` (lambda, fixpoint and projection dispatch),
- `OracleWhnfCase.v` (`under_case`),
- `OracleWhnfQuot.v` (`quot_lift_dispatch`),
- `OracleWhnfConstant.v` (`constant_dispatch`, restated on the reference
  application step: a constant with a body at the head of a spine is stuck in
  both),
- `OracleWhnfSteps.v` (`application_dispatch`).

`OracleWhnfSoundness.v` instantiates them at `P := oracle_answer`:
`oracle_head_call` from the oracle's `whnf_sound`, `oracle_compare_call`
vacuously, since the oracle never answers a comparison `true`; then
`proj_sound`, `case_sound` and `dispatch_sound` (every head but an inductive
or a constructor atom) discharge the premises. The nine files had 2366
lines; four files remain after section 9.9.

Debt recorded at the time: the five copies duplicated about 1500 lines. It is
paid in section 9.9.

Superseded "Not done" list: see section 9.8.

### 9.8 The evaluator, its rule, the proposal and the wiring (2026-11-24)

Proved, compiled, without `Admitted` and without new assumptions.

`almost-untyped-template-checker/OracleWhnfEvaluator.v`: the fuelled
evaluator `evaluator declarations universes keep rule fuel Γ t` and
`evaluator_sound : rule_sound rule -> forall fuel, eval_sound (evaluator ...)`.

`OracleNatSpine.v`: `binary_spine` (a typed source whose translation is a
head applied to two arguments has typed argument sources and a type chained
to the result type, lifts in the spine being absurd) and `binary_const` (a
term typed at a binary function type whose translation is a constant is that
constant).

`OracleNatRule.v`: the rule. On an answer `tApp (tConst kn []) [a; b]` with
`kn` registered, both arguments are evaluated and read back as literals
(`tNat`, zero, and successors, crossed recursively by `eval_literal depth`);
the registered function computes the literal answer.

```
Theorem nat_rule_sound ops depth : ops_registered ops ->
 rule_sound (nat_rule ops (mkInd key 0) (mkInd boolean 0) depth).
```

`ops_registered ops` asks, for each registered constant, its typing at the
binary type in every well formed context and the conversion of its call on
two literals to the computed literal. The rule declines (`rule_none`) in
every other case: there is no `rule_continue` fallback, the stuck application
is the answer.

`template-typechecker/TemplateNatOracleRegistry.v`: `oracle_registration`
runs the existing validators and returns ten flags (add, mul, pow, shiftLeft,
sub, beq, ble, div, mod, shiftRight);

```
Theorem oracle_registration_sound flags :
 oracle_registration declarations (template_universes Σ) valid_sort valid_instance
   (mkInd key 0) (mkInd boolean 0) ↦ flags ->
 ops_registered (oracle_ops (mkInd key 0) flags).
Theorem oracle_registration_total : exists flags, oracle_registration ... ↦ flags.
```

Division, modulo and right shift, announced as left out in 9.7, are
registered: the Template layer has their conversions (worker entry
certificates, `arithmetic_worker_entry_call_correct`,
`arithmetic_mod_call_correct`, `arithmetic_shift_right_conversion`). The
size guards are those of `NatLit.nat_op_checked`. Registration is a
computation inside the proposal, not a hypothesis: no theorem gains a
premise. At run time the identity hook `oracle_registration_share` (below)
computes it once per checked declaration that asks for it, not once per
environment (section 9.10).

`TemplateNatOracleProposal.v`: `oracle_proposal validate declarations
universes valid_sort valid_instance fuel`. It answers `split_compare` at the
Nat inductive (answer `NatLit.eqb a b` on two literals) and at the Bool
inductive (answer `Bool.eqb` on two constructors), when the trigger holds
(one side of literal shape: a literal, a Nat or Bool constructor, a literal
under `OfNat.ofNat`, or a registered operation applied to two arguments; the
other side an application, constant, case, projection or let). Before
evaluating it validates the context and obtains a typed source of each side
with `arithmetic_numeral_term_check` (risk 9.6.3).

```
Theorem oracle_proposal_sound fuel :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ)) (proposal fuel).
Theorem oracle_proposal_total fuel : proposal_total (proposal fuel).
```

Statement changed during the work (a lemma of this branch only):
`oracle_proposal_inv`. Old conclusion: `exists Γ ind left right a b`, typed
sides at `tInd ind [] []`, conversions of the sides to `tNat ind a` and
`tNat ind b`, the request components equal to their translations, and
`result = Some (NatLit.eqb a b)`. New conclusion: `oracle_answer_evidence
context A lhs rhs result /\ context' = context /\ B = A /\ Sort.is_sprop s =
false /\ Sort.is_sprop r = false`, where the evidence is a typed pair of
sources at a type `T` of sort `type1` together with the reference graph of
their comparison answering `result`. Reason: Boolean answers.

Wiring, `TemplateNatContextStage.v` (edits to an existing file):
`arithmetic_oracle_fuel`, `arithmetic_oracle_request`,
`arithmetic_oracle_fallback`, `arithmetic_oracle_proposal`,
`arithmetic_oracle_selected`, `arithmetic_oracle_terms_selected`, their
soundness, totality and reference lemmas. Two definitions changed:

- `arithmetic_worker_driver`, old: `template_shortcut_driver ...
  (arithmetic_checked_proposal ...) (arithmetic_checked_selected declarations)
  (arithmetic_all_terms_selected declarations)`; new: the same with
  `arithmetic_oracle_proposal`, `arithmetic_oracle_selected`,
  `arithmetic_oracle_terms_selected`;
- `arithmetic_worker_certified_backend`, likewise.

No theorem statement of that file changed. Order: on a request with the
trigger that the earlier proposals (`arithmetic_checked_proposal`) were
already selected for, they are tried first and the evaluator's proposal when
they decline; on the other requests of the trigger only the evaluator's
proposal is tried. Reasons, both measured. The earlier proposals cost about
0.5 s each on the requests the wider trigger adds, whereas the evaluator's
proposal declines there in well under a millisecond: trying them on every
request of the trigger took `o4` from 43 s to 159 s. Conversely the
evaluator must not go first on the requests of the earlier proposals: it
unfolds operations it has no registration for (`Nat.modCore`, `Nat.land`),
and two tests of `make -C pipeline test` (`modCore_million`, `land_huge`)
then exceeded their 120 s limit.

`arithmetic_oracle_fuel` is `Nat.tail_mul 1024 1024`: the extracted constant
is evaluated when the program starts, and `Nat.pow 2 20` on unary numbers
overflowed a default 8 MB system stack.

Replay hooks (identities in Rocq, realized in `pipeline/oracle_memo.ml`
through `pipeline/SyntaxSharingExtract.v`): `eval_share` around the
evaluator body, `oracle_registration_share` around the registration,
`oracle_rule_scope` around a comparison. Evaluator entries have their own
table, keyed by environment, rule, context and term; they are never read by
the weak head memo of the reference graph, and conversely (8.7). Trusted on
the OCaml side: key equality as in `whnf_memo.ml`; a call-site invariant for
the registration cache and the replay of answers across fuels, both stated
in section 9.10. No monotonicity of the evaluator in its fuel is claimed.

Measurements (seconds, 300 s limit; before = bec9ff2bc):

| target | before | after | scratch prototype |
|---|---|---|---|
| `link2._proof_40` | 7.43 | 8.20 | 7.87 |
| `o3` | 0.48 | 0.52 | |
| `o4` | 43.0 | 44.5 | 1.64 |
| `balance!_eq_balanceₘ` | 19.96 | 21.54 | |
| `Complex.sin_bound._proof_1_4` | timeout | 33.0 | 32.6 |

The sine gain is reproduced. The `o4` gain is not. Diagnosis: the comparison
that matters there is `HDiv.hDiv Nat Nat Nat _ lit (Nat.succ p) =?= lit`
where `p` is a projection of an already unfolded body of `Nat.add` or
`Nat.mul` (their structural recursion, a `tFix` under projections of
`PProd`). `arithmetic_numeral_term_check` cannot infer a type for such a
term, so the proposal has no typed source for that side and declines before
evaluating; the reference then unfolds `Nat.div` (270 weak head requests of
about 0.2 s). The scratch prototype had no typing step. Closing the gap
needs a typed source for mid-reduction terms: either the inference used for
typed sources learns fixpoints, or the proposal is given the typing of the
request by its caller (a change of `proposal_sound`, which has no typing
hypothesis today).

Not done:

- the `rule_continue` fallback of 8.1 (unfolding a registered operation when
  its arguments are not literals);
- replaying evaluator answers at the step level inside the reference graph;
- the duplication debt of 9.7.

### 9.9 The duplication removed: one proof per lemma, over an abstract invariant (2026-11-24)

User ruling of 2026-11-24. The five copies of section 9.7
(`OracleWhnfApplications.v`, `OracleWhnfCase.v`, `OracleWhnfQuot.v`,
`OracleWhnfConstant.v`, `OracleWhnfSteps.v`, 1410 lines) are deleted. Each
copied lemma is now proved once, in its home file, under the name
`NAME_generic`, in a section `Calls` whose context abstracts the call
invariant:

```coq
(P : forall q, template_response q -> Prop)
(head_call : forall Γ source A answer,
  Σ ⨾ Γ ⊢ source : A -> is_relevant typing Σ Γ A -> answer <> None ->
  TemplateDeltaFreeSource.under P (TemplatePartial.call_whnf (trans_local Γ) (trans source)) answer ->
  TemplateDeltaFreeSource.result (Σ:=Σ) Γ source A answer)
```

The case lemmas from `under_singleton_case` on also take

```coq
(compare_call : forall Δ X Y s, typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
  under P (TemplatePartial.compare (trans_local Δ) (Ast.tSort Sort.type0)
    (Sort.super Sort.type0) (trans X) (trans Y)) (Some true) ->
  ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥)
```

in place of the former `guard_sound`, and the two lemmas of
`TemplateConversionDeltaFreeSteps.v` also abstract the application step, since
the reference checker and the oracle do not run the same one at a constant
head:

```coq
(app_step : Ast.Env.context -> Ast.term -> list Ast.term -> TemplatePartial.action Ast.term)
(app_step_plain : forall Γ head args,
  match head with Ast.tConst _ _ => False | _ => True end ->
  app_step Γ head args =
  TemplatePartial.p_application_step declarations (template_universes Σ) Γ head args)
```

Every former lemma keeps its name and its exact statement (checked: `Check`
and `About` of every lemma of the five home modules print the same text
before and after, implicit arguments included) and is now the instance at
`P := call_invariant (Σ:=Σ) declarations`, with `head_call :=
under_head_call declarations`, `compare_call` derived from `guard_sound`
through `under_reference_call` (new lemma `under_compare_call`), and
`app_step := TemplateDeltaFree.application_step declarations universes`.
`constant_dispatch` keeps its first proof step (a constant with a body is
stuck) and calls `constant_dispatch_generic`, stated on
`p_application_step`, for a constant without body. No caller and no root
changes. `OracleWhnfSoundness.v` instantiates the generic lemmas at
`P := oracle_answer`, `app_step := p_application_step` with
`app_step_plain := fun _ _ _ _ => eq_refl`.

In `TemplateConversionDeltaFreeSteps.v` the section variable
`constant_dispatch` of the generic lemmas is stated on `app_step`, and the one
of the corollaries on `TemplateDeltaFree.application_step` as before. In
`TemplateConversionDeltaFreeConstantSoundness.v` the section variable
`quot_lift_dispatch` is stated on `P` for the generic lemmas.

Lemmas that do not mention the invariant (`result_spine_refl`,
`decompose_app_head`, `result_strip_lifts`) moved into the section `Calls`
unchanged. The statements, old and new; in each pair `invariant` stands for
`call_invariant (Σ:=Σ) declarations` in the old text and for `P` in the new
one, and `universes` for `template_universes Σ`.

`TemplateConversionDeltaFreeApplications.v`:

Old, kept as corollary:

```coq
Lemma result_follow Γ source A middle raw
 (relevant : is_relevant typing Σ Γ A)
 (prefix : result (Σ:=Σ) Γ source A (Some middle))
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) middle) (Some raw)) :
 result (Σ:=Σ) Γ source A (Some raw).
```

New:

```coq
Lemma result_follow_generic Γ source A middle raw
 (relevant : is_relevant typing Σ Γ A)
 (prefix : result (Σ:=Σ) Γ source A (Some middle))
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) middle) (Some raw)) :
 result (Σ:=Σ) Γ source A (Some raw).
```

Old, kept as corollary:

```coq
Lemma spine_head_source Γ head arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps head arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) (trans head)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps head arguments) A
   (Some (Ast.mkApps raw (map (fun a => trans a.(aa_arg)) arguments))).
```

New:

```coq
Lemma spine_head_source_generic Γ head arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps head arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) (trans head)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps head arguments) A
   (Some (Ast.mkApps raw (map (fun a => trans a.(aa_arg)) arguments))).
```

Old, kept as corollary:

```coq
Lemma spine_argument_source Γ head before arg after A raw
 (typed : Σ ⨾ Γ ⊢ mkApps head (before ++ arg :: after) : A)
 (argument_relevant : is_relevant typing Σ Γ arg.(aa_dom))
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) (trans arg.(aa_arg))) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps head (before ++ arg :: after)) A
 (Some (Ast.mkApps (trans head)
   (map (fun a => trans a.(aa_arg)) before ++ raw ::
    map (fun a => trans a.(aa_arg)) after))).
```

New:

```coq
Lemma spine_argument_source_generic Γ head before arg after A raw
 (typed : Σ ⨾ Γ ⊢ mkApps head (before ++ arg :: after) : A)
 (argument_relevant : is_relevant typing Σ Γ arg.(aa_dom))
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) (trans arg.(aa_arg))) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps head (before ++ arg :: after)) A
 (Some (Ast.mkApps (trans head)
   (map (fun a => trans a.(aa_arg)) before ++ raw ::
    map (fun a => trans a.(aa_arg)) after))).
```

Old, kept as corollary:

```coq
Lemma lambda_dispatch Γ na sa sb domain codomain body arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps (tLambda na sa sb domain codomain body) arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplateDeltaFree.application_step declarations (template_universes Σ)
     (trans_local Γ) (trans (tLambda na sa sb domain codomain body))
     (map (fun a => trans a.(aa_arg)) arguments)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps (tLambda na sa sb domain codomain body) arguments) A (Some raw).
```

New:

```coq
Lemma lambda_dispatch_generic Γ na sa sb domain codomain body arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps (tLambda na sa sb domain codomain body) arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplateDeltaFree.application_step declarations (template_universes Σ)
     (trans_local Γ) (trans (tLambda na sa sb domain codomain body))
     (map (fun a => trans a.(aa_arg)) arguments)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps (tLambda na sa sb domain codomain body) arguments) A (Some raw).
```

Old, kept as corollary:

```coq
Lemma fix_dispatch Γ definitions index arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps (tFix definitions index) arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplateDeltaFree.application_step declarations (template_universes Σ)
     (trans_local Γ) (trans (tFix definitions index))
     (map (fun a => trans a.(aa_arg)) arguments)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps (tFix definitions index) arguments) A (Some raw).
```

New:

```coq
Lemma fix_dispatch_generic Γ definitions index arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps (tFix definitions index) arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplateDeltaFree.application_step declarations (template_universes Σ)
     (trans_local Γ) (trans (tFix definitions index))
     (map (fun a => trans a.(aa_arg)) arguments)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps (tFix definitions index) arguments) A (Some raw).
```

Old, kept as corollary:

```coq
Lemma projection_dispatch Γ p u pars s subject A raw
 (typed : Σ ⨾ Γ ⊢ tProj p u pars s subject : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
  (TemplatePartial.whnf_step declarations (template_universes Σ) (trans_local Γ)
   (trans (tProj p u pars s subject))) (Some raw)) :
 result (Σ:=Σ) Γ (tProj p u pars s subject) A (Some raw).
```

New:

```coq
Lemma projection_dispatch_generic Γ p u pars s subject A raw
 (typed : Σ ⨾ Γ ⊢ tProj p u pars s subject : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
  (TemplatePartial.whnf_step declarations (template_universes Σ) (trans_local Γ)
   (trans (tProj p u pars s subject))) (Some raw)) :
 result (Σ:=Σ) Γ (tProj p u pars s subject) A (Some raw).
```

`TemplateConversionDeltaFreeCaseSoundness.v`:

Old, kept as corollary:

```coq
Lemma under_iota_reduct {Γ ci p k inst args brs A md id br raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (instances : (template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true) :
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.call_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
   (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
```

New:

```coq
Lemma under_iota_reduct_generic {Γ ci p k inst args brs A md id br raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (instances : (template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true) :
 TemplateDeltaFreeSource.under P
  (TemplatePartial.call_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
   (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
```

Old, kept as corollary:

```coq
Lemma under_iota_values {Γ ci p k inst args brs A md id cd br rawmd fields values raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (instances : (template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
 template_fields_context ci.(ci_ind) p.(puinst) rawmd rawcd (map trans p.(pparams))
   (map decl_name br.(bcontext)) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) (map trans args)) = Some values ->
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.call_whnf (trans_local Γ) (Ast.subst0 values (trans br.(bbody)))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
  (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
```

New:

```coq
Lemma under_iota_values_generic {Γ ci p k inst args brs A md id cd br rawmd fields values raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (instances : (template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
 template_fields_context ci.(ci_ind) p.(puinst) rawmd rawcd (map trans p.(pparams))
   (map decl_name br.(bcontext)) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) (map trans args)) = Some values ->
 TemplateDeltaFreeSource.under P
  (TemplatePartial.call_whnf (trans_local Γ) (Ast.subst0 values (trans br.(bbody)))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
  (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
```

Old, kept as corollary:

```coq
Lemma under_iota_values_typed {Γ ci p k inst args brs A md id cd br rawmd fields values raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
 template_fields_context ci.(ci_ind) p.(puinst) rawmd rawcd (map trans p.(pparams))
   (map decl_name br.(bcontext)) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) (map trans args)) = Some values ->
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.call_whnf (trans_local Γ) (Ast.subst0 values (trans br.(bbody)))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
  (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
```

New:

```coq
Lemma under_iota_values_typed_generic {Γ ci p k inst args brs A md id cd br rawmd fields values raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
 template_fields_context ci.(ci_ind) p.(puinst) rawmd rawcd (map trans p.(pparams))
   (map decl_name br.(bcontext)) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) (map trans args)) = Some values ->
 TemplateDeltaFreeSource.under P
  (TemplatePartial.call_whnf (trans_local Γ) (Ast.subst0 values (trans br.(bbody)))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
  (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
```

Old, kept as corollary:

```coq
Lemma under_singleton_finish {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (data : D.irrelevant_case_data Σ Γ ci p c brs)
 (proofs : constructor_fields_are_proofs data.(D.ic_cdecl) = true)
 (guard : Σ ⨾ D.ic_context data ⊢ D.ic_left data ≡ D.ic_right data :
    tSort p.(psort)) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind)
   #|data.(D.ic_mdecl).(ind_bodies)| #|data.(D.ic_mdecl).(ind_params)|
   (Instance.of_level_instance (abstract_instance data.(D.ic_mdecl).(ind_universes))) data.(D.ic_cdecl) in
 let fields := trans_local (inst_case_branch_context p data.(D.ic_branch)) in
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf (trans_local Γ)
   ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)
   rawcd (template_erased_branch data.(D.ic_branch)) fields) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
```

New:

```coq
Lemma under_singleton_finish_generic {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (data : D.irrelevant_case_data Σ Γ ci p c brs)
 (proofs : constructor_fields_are_proofs data.(D.ic_cdecl) = true)
 (guard : Σ ⨾ D.ic_context data ⊢ D.ic_left data ≡ D.ic_right data :
    tSort p.(psort)) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind)
   #|data.(D.ic_mdecl).(ind_bodies)| #|data.(D.ic_mdecl).(ind_params)|
   (Instance.of_level_instance (abstract_instance data.(D.ic_mdecl).(ind_universes))) data.(D.ic_cdecl) in
 let fields := trans_local (inst_case_branch_context p data.(D.ic_branch)) in
 TemplateDeltaFreeSource.under P
  (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf (trans_local Γ)
   ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)
   rawcd (template_erased_branch data.(D.ic_branch)) fields) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
```

Old, kept as corollary:

```coq
Lemma under_singleton_case {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (data : D.irrelevant_case_data Σ Γ ci p c brs) :
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
```

New:

```coq
Lemma under_singleton_case_generic {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (data : D.irrelevant_case_data Σ Γ ci p c brs) :
 TemplateDeltaFreeSource.under P
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
```

Old, kept as corollary:

```coq
Lemma under_relevant_case {Γ ci p c brs A md id raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant) :
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
```

New:

```coq
Lemma under_relevant_case_generic {Γ ci p c brs A md id raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant) :
 TemplateDeltaFreeSource.under P
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
```

Old, kept as corollary:

```coq
Lemma under_case {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A) :
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
```

New:

```coq
Lemma under_case_generic {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A) :
 TemplateDeltaFreeSource.under P
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
```

`TemplateConversionDeltaFreeQuotSoundness.v`:

Old, kept as corollary:

```coq
Lemma lift_redex_source Γ lift u decl mk instance declmk
 n1 n2 n3 n4 n5 n6 m1 m2 m3 na sA sB domain codomain suffix A raw
 (declared : declared_constant Σ lift decl) (kind : decl.(cst_quot)=Some QuotLift)
 (declaredmk : declared_constant Σ mk declmk) (kindmk : declmk.(cst_quot)=Some QuotMk)
 (matched : n6.(aa_arg)=mkApps(tConst mk instance)[m1;m2;m3])
 (handler : quot_function_domain decl.(cst_type) u n1 n2 n3 = Some(tProd na sA sB domain codomain))
 (typed : Σ ⨾ Γ ⊢ mkApps(tConst lift u)([n1;n2;n3;n4;n5;n6]++suffix) : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant (TemplatePartial.call_whnf (trans_local Γ)
   (Ast.mkApps (trans n4.(aa_arg)) (trans m3.(aa_arg)::map(fun a=>trans a.(aa_arg))suffix))) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps(tConst lift u)([n1;n2;n3;n4;n5;n6]++suffix)) A (Some raw).
```

New:

```coq
Lemma lift_redex_source_generic Γ lift u decl mk instance declmk
 n1 n2 n3 n4 n5 n6 m1 m2 m3 na sA sB domain codomain suffix A raw
 (declared : declared_constant Σ lift decl) (kind : decl.(cst_quot)=Some QuotLift)
 (declaredmk : declared_constant Σ mk declmk) (kindmk : declmk.(cst_quot)=Some QuotMk)
 (matched : n6.(aa_arg)=mkApps(tConst mk instance)[m1;m2;m3])
 (handler : quot_function_domain decl.(cst_type) u n1 n2 n3 = Some(tProd na sA sB domain codomain))
 (typed : Σ ⨾ Γ ⊢ mkApps(tConst lift u)([n1;n2;n3;n4;n5;n6]++suffix) : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant (TemplatePartial.call_whnf (trans_local Γ)
   (Ast.mkApps (trans n4.(aa_arg)) (trans m3.(aa_arg)::map(fun a=>trans a.(aa_arg))suffix))) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps(tConst lift u)([n1;n2;n3;n4;n5;n6]++suffix)) A (Some raw).
```

Old, kept as corollary:

```coq
Theorem quot_lift_dispatch
 (constants:template_constants_translated Σ declarations)
 Γ name instance cb arguments A raw
 (declared:declared_constant Σ name cb)(kind:cb.(cst_quot)=Some QuotLift)
 (typed:Σ ⨾ Γ ⊢ mkApps(tConst name instance)arguments : A)
 (relevant:is_relevant typing Σ Γ A):
 under invariant(TemplatePartial.p_quot_step declarations(trans_local Γ)
  (trans(tConst name instance))(trans_constant_body cb)instance
  (map(fun a=>trans a.(aa_arg))arguments)5)(Some raw)->
 result(Σ:=Σ)Γ(mkApps(tConst name instance)arguments)A(Some raw).
```

New:

```coq
Theorem quot_lift_dispatch_generic
 (constants:template_constants_translated Σ declarations)
 Γ name instance cb arguments A raw
 (declared:declared_constant Σ name cb)(kind:cb.(cst_quot)=Some QuotLift)
 (typed:Σ ⨾ Γ ⊢ mkApps(tConst name instance)arguments : A)
 (relevant:is_relevant typing Σ Γ A):
 under invariant(TemplatePartial.p_quot_step declarations(trans_local Γ)
  (trans(tConst name instance))(trans_constant_body cb)instance
  (map(fun a=>trans a.(aa_arg))arguments)5)(Some raw)->
 result(Σ:=Σ)Γ(mkApps(tConst name instance)arguments)A(Some raw).
```

`TemplateConversionDeltaFreeConstantSoundness.v`:

Old, kept as corollary:

```coq
Lemma quot_ind_dispatch Γ name instance cb arguments A raw
 (declared : declared_constant Σ name cb) (kind : cb.(cst_quot)=Some QuotInd)
 (typed : Σ ⨾ Γ ⊢ mkApps (tConst name instance) arguments : A)
 (relevant : is_relevant typing Σ Γ A) :
 under invariant (TemplatePartial.p_quot_step declarations (trans_local Γ)
   (trans(tConst name instance)) (trans_constant_body cb) instance
   (map (fun a=>trans a.(aa_arg)) arguments) 4) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps(tConst name instance) arguments) A (Some raw).
```

New:

```coq
Lemma quot_ind_dispatch_generic Γ name instance cb arguments A raw
 (declared : declared_constant Σ name cb) (kind : cb.(cst_quot)=Some QuotInd)
 (typed : Σ ⨾ Γ ⊢ mkApps (tConst name instance) arguments : A)
 (relevant : is_relevant typing Σ Γ A) :
 under invariant (TemplatePartial.p_quot_step declarations (trans_local Γ)
   (trans(tConst name instance)) (trans_constant_body cb) instance
   (map (fun a=>trans a.(aa_arg)) arguments) 4) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps(tConst name instance) arguments) A (Some raw).
```

Old, kept as corollary:

```coq
Theorem constant_dispatch Γ name instance arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps(tConst name instance) arguments : A)
 (relevant : is_relevant typing Σ Γ A) :
 under invariant (TemplateDeltaFree.application_step declarations universes
   (trans_local Γ) (trans(tConst name instance))
   (map (fun a=>trans a.(aa_arg)) arguments)) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps(tConst name instance) arguments) A (Some raw).
```

New:

```coq
Theorem constant_dispatch_generic Γ name instance arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps(tConst name instance) arguments : A)
 (relevant : is_relevant typing Σ Γ A) :
 under invariant (TemplatePartial.p_application_step declarations universes
   (trans_local Γ) (trans(tConst name instance))
   (map (fun a=>trans a.(aa_arg)) arguments)) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps(tConst name instance) arguments) A (Some raw).
```

`TemplateConversionDeltaFreeSteps.v`:

Old, kept as corollary:

```coq
Lemma application_dispatch_plain Γ source A raw_head raw_arguments raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (head_unraised : match (decompose_app source).1 with
                  | tUpA _ _ _ => False | _ => True end)
 (ordinary : template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 under invariant (TemplateDeltaFree.application_step declarations universes
   (trans_local Γ) raw_head raw_arguments) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
```

New:

```coq
Lemma application_dispatch_plain_generic Γ source A raw_head raw_arguments raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (head_unraised : match (decompose_app source).1 with
                  | tUpA _ _ _ => False | _ => True end)
 (ordinary : template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 under invariant (app_step
   (trans_local Γ) raw_head raw_arguments) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
```

Old, kept as corollary:

```coq
Lemma application_dispatch Γ source A raw_head raw_arguments raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (ordinary : template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 under invariant (TemplateDeltaFree.application_step declarations universes
   (trans_local Γ) raw_head raw_arguments) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
```

New:

```coq
Lemma application_dispatch_generic Γ source A raw_head raw_arguments raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (ordinary : template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 under invariant (app_step
   (trans_local Γ) raw_head raw_arguments) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
```

### 9.10 Review of the evaluator hooks: corrections and tests (2026-11-24)

An independent review of the hooks found no blocking issue and asked for the
following corrections.

Fuel. Earlier text of this document and of `pipeline/oracle_memo.ml` said
that the evaluator is monotone in its fuel. This is false and was never
proved: close to exhaustion the evaluation of an argument answers `None`,
the rule then declines (`rule_none`) and the answer is the stuck
application, whereas a larger fuel answers a literal. The fuel is not in the
key of the replay table and an answer `None` is never stored, so answers are
routinely replayed at another fuel than the one they were computed at. What
soundness rests on: every stored answer is an answer of the evaluator at
some fuel for the same key; `evaluator_sound` holds at every fuel and
`rule_sound` quantifies over any sound `eval`, so the function that replays
stored answers is still `eval_sound`. The extracted evaluator differs from
the Rocq function only by answering, on some requests, as the Rocq function
does at another fuel.

Registration cache. Its key is the declarations and the universe comparison,
by physical identity, and the Nat and Bool names; `valid_sort`,
`valid_instance` and the staged view are not in the key. This is safe only
by an invariant of the call sites: the single chain
`direct_global_declaration`, `arithmetic_worker_driver`, `oracle_run` builds
the universe comparison and the two validity tests together from the same
prepared levels, so one universe comparison never comes with two different
pairs of validity tests. The universe comparison is a fresh record for each
checked declaration, so the cache is in effect per checked declaration, not
per environment. The header of `oracle_memo.ml` states the invariant.

Check mode. `ROCQ4ALL_WHNF_MEMO_CHECK` now also covers `oracle_memo.ml`: the
first hit of each stored answer runs the evaluator again and compares, the
first 64 hits of the registration cache run the registration again and
compare; a difference prints `ORACLE MEMO MISMATCH` and exits with code 4. A
recomputation that runs out of fuel is counted, not reported.
`ROCQ4ALL_ORACLE_MEMO_STATS` prints the counters on stderr.

Tests. The 105 entries of the manifest never reach the evaluator. The
pipeline tests now have inputs that do, in `pipeline/fixtures/lean/oracle`:
`OracleArith.lean` (the reviewer's statements on a structure with two
natural number fields: division and modulo by zero, truncated subtraction,
`0 ^ 0`, `shiftRight`, `Nat.beq`, `Nat.ble`, `decide`, a size cap) and its
export `oracle_arith.ndjson` of 21 theorems, expected ACCEPT;
`run_tests.sh` also checks that the evaluator received requests on it, and
derives nine false variants by changing one literal each (two for the cap),
expected REJECT. `make -C pipeline test-whnf-memo-check` runs the same
inputs in check mode.

Known limits, measured by the review and not addressed here. Three true
statements time out before the evaluator is reached, with `Nat.sub`,
`Nat.pow` and `Nat.shiftLeft` on projected operands (`s0`, `p1`, `sl` of
`OracleArith.lean`); they are left out of the export. The false variants of
`p1` and `sl` therefore get no verdict either (timeout, not ACCEPT).

### 9.11 The o4 gap: the typed source check rejects every fixpoint

`o4` (the synthetic four variable omega certificate, standing for the
`tree_omega` family) takes about 47 s in production and 1.64 s in the
unverified prototype of section 8. This section records where the time goes,
measured on an instrumented scratch copy of the extracted checker at
`976418c91` (counters around the four stages of `oracle_run`; the checker
logic is unchanged in the mode called production below).

**Measurement.** One declaration, `o4`, 45.6 s on the instrumented copy.

| stage of `oracle_run` | calls | outcome | seconds |
|---|---|---|---|
| context validation | 628 | 628 accepted | 0.004 |
| typed source of the left side | 628 | 284 accepted, 344 declined | 0.12 (both sides) |
| typed source of the right side | 284 | 284 accepted | |
| registration | 284 | 1 computed, others shared | 0.06 |
| evaluation and literal comparison | 284 | 258 answered, 26 declined | 0.03 |

The evaluator itself is not the cost: it answers 258 requests in 0.03 s.
All the remaining time is the reference reduction that runs after the 344
declines of the typed source check, which unfolds `Nat.div` and its
companions structurally.

**Reason of the 344 declines.** `oracle_run` asks
`arithmetic_numeral_term_check` for a typed preimage of each side. That
check is `direct_check` over `arithmetic_frame_infer`, which is
`template_direct_infer_casts`, which is `template_direct_infer_terms`
instantiated with the guard `fun _ _ _ => false`. Its `tFix` case,
`direct_recursive`, answers `None` when the guard answers `false`. So the
check declines every term that contains a fixpoint node, whatever its
typing. The sides of the requests that matter here are terms in the middle
of a reduction: operands that carry the unfolded bodies of `Nat.add`,
`Nat.mul` and of the well founded recursion under `Nat.div`, all of which
contain `tFix`.

Re-running the same 344 terms through `template_direct_infer_terms` with
the guard of the declaration check (`template_recursive_guard`, the one the
enclosing `direct_arithmetic_constant_check` already holds) gives a typed
source for every one of them: no failure of the cast view, of inference or
of the final cumulativity. The same holds on the other benchmarks.

| declaration | proposal runs | typed source declines (left, right) | accepted with the real guard | answered | evaluation declines |
|---|---|---|---|---|---|
| `o4` | 628 | 344, 0 | 344 | 258 | 26 |
| `link2._proof_40` | 1434 | 400, 20 | 420 | 952 | 62 |
| balance | 82 | 8, 6 | 14 | 23 | 45 |
| sine | 579 | 273, 0 | 273 | 306 | 0 |

**What must be answered.** With the real guard in the typed source check
(scratch copy, same evaluator, same trigger) `o4` is accepted in 1.56 s:
322 proposal runs instead of 628, 38 of them rescued by the guard, 296
answered, 26 evaluation declines. Skipping the typed source check
altogether (unsound, measured only as a lower bound) gives 1.48 s with the
same counts. So the 26 evaluation declines, the missing `rule_continue`
and the narrow trigger are not what separates production from the
prototype on this declaration; the reject all guard is. Cost of the guarded
inference on the rescued terms: 0.06 s on `o4`, 0.27 s on `link2._proof_40`
(7.38 s to 7.45 s), 0.02 s on balance (21.1 s to 21.3 s), 1.33 s on sine
(9.4 s to 10.8 s, 273 more requests answered by the evaluator).

**Fix.** The typed source check of the evaluator proposal takes the guard
of its caller instead of the constant `false` guard. No statement of the
shortcut interface changes: `proposal_sound` and `proposal_total` keep
their form, and the proposal is still total on all requests because the
generic inference is total for every guard that satisfies
`direct_recursive_guard_spec`.

New definitions (`arithmetic_guarded_frame_infer` and its correctness in
`TemplateNatBooleanFrameValidation.v`, the check and its two lemmas in
`TemplateNatCheckedNumeral.v`, next to the ones they generalize):

```coq
Definition arithmetic_guarded_frame_infer declarations universes valid_sort valid_instance guard raw Γ :=
 if eqb_template_term (direct_cast_view declarations valid_instance raw) raw then
  template_direct_infer_terms declarations universes valid_sort valid_instance guard raw Γ
 else p_ret None.

Definition arithmetic_guarded_term_check declarations universes valid_sort valid_instance
 guard ind context term :=
 direct_check declarations universes context
  (arithmetic_guarded_frame_infer declarations universes valid_sort valid_instance guard term context)
  (Ast.tInd ind []).
```

Statements, under the section hypotheses of
`arithmetic_numeral_term_check_correct` extended with
`guard (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard)`:

```coq
Lemma arithmetic_guarded_term_check_correct Γ term :
 wf_local Σ Γ ->
 exists result, arithmetic_guarded_term_check declarations (template_universes Σ)
  valid_sort valid_instance guard (mkInd key 0) (trans_local Γ) term ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ source, (Σ ⨾ Γ ⊢ source : literal_nat_type key) * (trans source = term) ∥ end.

Lemma arithmetic_guarded_term_accepted Γ term result :
 wf_local Σ Γ ->
 arithmetic_guarded_term_check declarations (template_universes Σ) valid_sort valid_instance
  guard (mkInd key 0) (trans_local Γ) term ↦ Some result ->
 ∥ ∑ source, (Σ ⨾ Γ ⊢ source : literal_nat_type key) * (trans source = term) ∥.
```

The Boolean family gets the same generalization of
`arithmetic_local_boolean_check_correct`, as the local lemma
`oracle_guarded_boolean_check_correct` of `TemplateNatOracleProposal.v`.

Changed signatures (a `guard` argument is added, nothing else):

```coq
oracle_run validate guard declarations universes valid_sort valid_instance fuel boolean ind context lhs rhs
oracle_proposal validate guard declarations universes valid_sort valid_instance fuel q
arithmetic_oracle_proposal declarations universes valid_sort valid_instance guard q
arithmetic_worker_driver declarations universes valid_sort valid_instance guard   (* the one of TemplateNatContextStage *)
```

and the theorems keep their text, in sections that now also assume
`guard (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard)`:

```coq
Theorem oracle_proposal_sound fuel :
 proposal_sound (template_split_graph declarations (template_universes Σ))
  (oracle_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance fuel).
Theorem oracle_proposal_total fuel :
 proposal_total (oracle_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance fuel).
```

`direct_arithmetic_constant_check` passes the guard it already receives to
its backend, and its correctness lemma already assumes
`direct_recursive_guard_spec` of that guard, so no theorem above the stage
gains a hypothesis. The trusted OCaml surface does not change: the guard is
the executable guard the declaration check already calls, and the replay
hooks are untouched. A verdict cannot change, since a proposal answer is in
the reference graph and the graph is functional.

**Not addressed by this fix.** `rule_continue` stays unimplemented, the 26
evaluation declines of `o4` stay, and the three review statements that
time out before the evaluator is reached (9.10) are a different cause.

**Implemented.** The fix is in place as stated. Besides the signatures
above, `arithmetic_direct_check_model` and `arithmetic_staged_context_driver`
of `TemplateNatStagedContext.v` take the guard (and, for the model, its
specification); their callers pass the guard they already hold
(`direct_complete_guard` with `direct_complete_guard_sound`, and
`direct_env_guard`). No root statement changes, and the assumptions of the 35
roots are unchanged. Measured on the production checker, base
`a6d7bf1a0` against the fix, seconds, the five runs in parallel:

| case | before | after |
|---|---|---|
| `link2._proof_40` | 7.77 | 8.17 |
| `o3` | 0.52 | 0.55 |
| `o4` | 46.04 | 1.74 |
| balance | 21.78 | 21.89 |
| sine | 32.56 | 33.90 |

On `o4` the evaluator now sees 322 comparison requests and declines 26, all
at evaluation. The cost is the guarded inference on the operands that the
former check refused at once: it is visible on sine (583 requests, all
answered, about 1.3 s more) and on `link2._proof_40` (about 0.4 s more).
The 38 reproducers keep their verdicts (32 accepted, 6 timeouts at 150 s),
and the three statements of 9.10 still time out.
