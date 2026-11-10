<!--
E2 (tUp elaborator) design, copied into the repository on 2026-11-10 from the design pass of the same day.

Status (2026-11-10): design accepted with the coordinator decisions below; implementation in progress, see the
section "E2" of setmodel/NESTED_MODEL_HANDOFF.md for what is done. The text after this header is the design pass
as written (its section 6 lists the open points D1-D6 as they were BEFORE the decisions).

USER RULING on class (c) (section 0, finding 3, and D1): the 21 container-instance sites
(list@{s} X against list@{List.400} (tUp ..)) need a conversion that is cumulativity for inductives
(Irrelevant variance / template polymorphism). That belongs to the separate cumulative-inductives work, which is
not ready and must NOT be integrated or imitated here. E2 does the parts that do not depend on class (c) and
records the dependency: when cumulative inductives land upstream, the gate and the model need a case for the new
conversion rule.

Coordinator decisions on the open points:
- D1: out of scope, blocked on the cumulativity work (see the ruling above).
- D2 + E5: the inference gets a boolean parameter upb : sort -> sort -> bool. The existing gate mvp_env_okb and the
  existing final theorems are not changed; an extended gate with the extra inputs and new final theorems are added
  alongside, and the old gate implies the extended one at the trivial inputs.
- D3 (pin): test-level boolean check up to annotations, lifts and eta; not needed before the elaborator stage.
- D4: K1 (the compiler s beta step strips the outer lift; restriction "key body is the block under outer lifts"),
  with an invariance lemma on the compiled targets first.
- D5: wf_ext of the elaborated environment stays a documented hypothesis. The quoted environment s constant bodies
  still carry placeholder annotations, so that hypothesis is not met today.
- D6: never emit tUp b b.

Paths of the form S/e2/... below are scratchpad paths of the design pass and are not in the repository.
-->

# E2 / B14 design pass: explicit lifts by following the Template checker

Scope: design only. Nothing was edited, built or committed in `/home/rocq4lean/wt-setmodel-m5` (WT below).
All files produced are in `/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/e2/` (S/e2 below):
`DESIGN.md` (this file), `NOTES.md` (raw reading notes with line numbers), `run.sh` (probe runner), probes
`ProbeElab.v`, `ProbeElab2.v`, `ProbeElab3.v`, `ProbeRaw.v`, `ProbeRaw2.v` and outputs `pElab.out`, `pElab2.out`, `pElab3.out`.

Marking used below: **[R]** verified by reading the file, **[P]** verified by a compiled probe, **[I]** inferred, not verified.

## 0. Headline findings (read this first)

1. **The witness of the direct checker cannot be reproduced from the raw term and the checker's computed data alone.**
   Its `tUp` placement is determined (two sites, both guarded by `template_sort_leq b a = Some true`), but the
   annotations of the witness (`sA sB A B` on `tApp`, `sB B` on `tLambda`, the sorts of products) are read off
   *existential annotated heads* supplied by the conversion contract (`direct_model_head_complete`,
   `direct_model_types_total`), which rest on `hNorm`, `hInj`, `hHeads`, `hComparison`. Only `trans H` is ever computed. **[R]**
   A function can still reproduce the *placement* if it carries annotated types itself. `mvp_reannot_tm` already does
   exactly that (returns the re-annotated term and its annotated type); the elaborator is that pass plus a coercion. **[R]**

2. **The checker is not run by `vm_compute` in Rocq, and it has never accepted the real `typing` closure with universes enabled.**
   Accepted only by the extracted OCaml checker, on the plugin-quoted raw Template closure, with universe validation
   *and comparison* bypassed (about 250 s for 2,724 declarations); with normal universes it times out (180 s / 600 s)
   or stops at a "conversion rejection". Since lift placement is decided by `template_sort_leq`, the bypassed run says
   nothing about lifts. **[R]** (section 3)

3. **Measured on the real data: the checker's two sort-versus-sort sites are necessary but not sufficient.** **[P]**
   A scratch prototype elaborator (re-annotation + coercion at `tApp`, `tInd`, `tConstruct` arguments, whole
   environment in dependency order, then the `typing` block) inserts 835 lifts in the 891 dependency declarations and
   144 in the `typing` block, and uses term-level raise/lower 70 + 20 times. In the `typing` block 106 argument
   positions still do not match. They fall in five classes:

   | class | count in block | what it is | expressible in the annotated system? |
   |---|---|---|---|
   | delta/beta | 64 | `context` vs `list ..`, `aname` vs `binder_annot name`, `judgment`, `Sort.t`, `mfixpoint` | yes; this is E1, already decided (traces) |
   | (b) raise/lower | (20 accepted) | a term of type `A` used at `tUp s s' A` or conversely | yes, `type_Raise`/`type_Lower`, term unchanged: **the gate must compare types modulo outer `tUp`** |
   | (d) composed lifts | 2 | `tUp b c (tUp a b X)` vs `tUp a c X` (`prim_val`) | yes, `conv_up_up`: gate needs a lift normal form |
   | (e) function-typed argument | 19 | `lift_typing0 (..) : judgment -> Type@{501}` where `judgment -> Type@{1242}` is expected | yes, but only by eta-expansion plus a lift under the binder: **the raw term changes**, `trans (elab raw) = raw` fails there |
   | (c) container instance | 21 | `option@{List.400}(tUp s 400 X)` vs `option@{s}(X)`, `list@{82}(tUp ..)` vs `list@{s}(..)` | **no**: `conv_Ind` compares instances by equality; no rule relates the two |

   Class (c) is a real obstruction that no placement of lifts removes (section 1.5). It needs a decision that is
   outside "follow the Template checker" (open decision D1).

4. **`wf_ext Σ` is a hypothesis of every final theorem**, so the gate does not have to *decide* `leq_sort` for a
   lift occurring in a declaration of Σ; it can either decide it (universe data enters the gate) or obtain it from
   `wf` (no change of the hypothesis type). Both are instances of one boolean parameter of the inference (section 5).

## 1. Witness construction in the direct checker's soundness proof

Files (WT-relative): `safechecker/theories/typing/TemplateDirectCheck.v` (1833 l.), `TemplateDirectCheckApplication.v` (328 l.),
`TemplateDirectConversionModel.v`, `TemplateDirectEnvCheck.v` (592 l.), `TemplateDirectDeclarationCheck.v`,
`safechecker/theories/template/TemplateConversion.v`, `TemplateConversionCumul.v`, `TemplateConversionCumulSound.v`.

### 1.1 Specification
`direct_inference_spec` (TemplateDirectCheck.v l.404): on `Some A`, `∥ ∑ t T, typing Σ Γ t T * (trans t = raw) * (trans T = A) ∥`;
the comment says "Certificates are squashed, including the annotated witnesses. No annotated term is part of an inference result." **[R]**
`infer_template_direct_sound` (l.1333) is exactly as quoted by the coordinator. **[R]**
`trans` erases lifts: `template/translation/PCUICToTemplate.v:35`, `| P.tUp _ _ A => trans A`
(the pointer `TemplateStaged.v:1558` is wrong, the fact is right). **[R]**

### 1.2 Per term constructor (`template_direct_infer_correct`, l.1189-1245, `fix ih 1; destruct raw`) **[R]**

| raw | witness | annotations come from |
|---|---|---|
| `tRel n` | `tRel n : lift0 (S n) decl_type` | the annotated context `Γ` |
| `tSort s` (if `valid_sort s`) | `tSort s : tSort (super s)` | computed |
| `tProd na A B` | `tProd na sa sb A' B'` (`direct_product_correct` l.662) | `sa`, `sb` from `direct_sort` (head of the inferred type; retyped with `type_Conv` + `typing_source_surface_core`, which strips outer lifts of the existential head `H`, l.433) |
| `tLambda na A b` | `tLambda na sa sb A' B' b'` (`direct_lambda_correct` l.699) | `B'` = annotated inferred type of the body; `sb` from `annotated_typing_boundary` (existential, never computed) |
| `tLetIn` | `tLetIn na s b' A' t' B'` (l.731) | as above |
| `tApp f args` (`isApp f = false`, args nonempty) | iterated `tApp na sa sb A B f' a'` (`direct_apply_correct` l.774, `direct_spine_correct` l.1001) | `tProd na sa sb A B = source_surface_core H`, `H` the annotated product view of the annotated type of `f` (`H := X` when `trans X` is a syntactic product, `direct_product_view_total` l.422; otherwise the existential whnf) |
| `tConst` | `tConst k u` (`direct_constant_correct`) | computed |
| `tInt/tFloat/tString/tArray` | literal lemmas | computed |
| check mode on a lambda / let (`direct_check_lambda_correct` l.549, `_let_` l.618) | `tLambda na s0 sb D Bp bt` | `sb`, `Bp` from `source_surface_core H`, `H` the existential annotated whnf of the expected type |
| `tInd`, `tConstruct` bare | `p_ret None` in `template_direct_infer`; handled by `direct_global_head` (l.1413): the head is typed as its **eta expansion** (`direct_inductive_head` l.1385, `template_abstract Δ (mkApps (tInd ind inst) args)`); `direct_global_head_sound` l.1728 gives `trans t = view` and `template_adaptation raw (trans t)`, **not** `trans t = raw` | computed view |
| saturated `tInd`/`tConstruct` application | `tInd ind u args'` / `tConstruct ..`, each argument produced by the check contract (`direct_global_application_correct`, TemplateDirectCheckApplication.v l.252; `direct_arguments` l.33 walks the telescope) | computed telescope, arguments by `direct_check` |
| `tCase`, `tProj`, `tFix`, `tCoFix` | `TemplateDirectCheckEliminations.v` (1739 l.) | **not read**; not needed for the declaration of an inductive block |

### 1.3 Every site that inserts a `tUp` **[R]**
- **Site 1, `direct_check`** (definition l.106-119, proof `direct_check_correct` l.466-526): inferred type `B`, expected `A`,
  both whnf heads are sorts `tSort b`, `tSort a`, and `universes.(template_sort_leq) b a = Some true`. Witness `tUp b a t`
  by `type_Up` and `template_sort_leq_sound`, then `chain_retype` back to `A`. The lift is inserted **also when `b = a`**.
  Callers: every checked argument (`tApp` spines, saturated `tInd`/`tConstruct` arguments, checked lambda bodies, eliminations).
- **Site 2, `direct_spine_interpolant`** (definition l.261, proof l.892-972): end of a spine whose result head is `tSort x`
  against an expected `tSort a` with `template_sort_leq x a = Some true`: witness `tUp x a h`, `h` the whole applied spine
  ("a saturated spine at a sort is lifted outside the head (note 66)").
- Nothing else inserts a `tUp`. All other pairs go to `infer_template_backend_conversion Γ B A` (conversion on the
  erasures); the proof then keeps the term and retypes it along a `PCUICConversionChain.Chain` (steps: conversion,
  `chain_raise`, `chain_lower`) obtained from `direct_model_types_total`. **This is where `type_Raise`/`type_Lower` are
  used without changing the term**: whenever the inferred and expected annotated types differ only by lifts, the
  erasures are equal, the Template conversion says yes, and the chain exists.
- Declaration level only: `template_cumul_elaborate plan t` (`template/TemplateConversionCumul.v:149`) eta-expands a
  **constant body** against its declared type (`TemplateDirectDeclarationCheck.v:198`), soundness
  `TemplateConversionCumulSound.v:110`. It is not applied in argument position.

### 1.4 Declarations, inductives, environments **[R, statements only]**
`direct_global_declarations_correct` (TemplateDirectEnvCheck.v l.484): `Some checked` gives
`∥ ∑ ds, on_global_decls .. ds * (trans_global_decls ds = Some checked) * direct_declarations_adaptation raws checked * .. ∥`.
The checker returns a **`checked` environment that differs from the raw one** (constant bodies replaced by their eta
"view"); `trans Σ = checked`, and `raw` is related to `checked` by the adaptation relation only.
`direct_global_environment_correct` l.526, `check_template_direct_environment_sound` l.569:
`∥ ∑ cf Σ, wf Σ * (trans_global_env Σ = Some checked) * direct_environment_adaptation raw checked ∥`.
Inductives: `direct_inductive_correct` l.329 and `TemplateDirectInductiveCorrectness.v`; proofs not read.

### 1.5 Is the witness a function of the raw term and computed data? No.
- Lift placement: yes, a function of the two sorts compared and of `template_sort_leq`.
- Annotations: no. They are projections of existential annotated terms: the annotated whnf head `H`
  (`direct_head_total` l.415: `exists H, head .. ↦ Some (trans H) /\ ∥ typing H .. * convSpec0 A H ∥`), the boundary sort of
  `annotated_typing_boundary`, the chains of `direct_model_types_total`. The class is
  `direct_conversion_contract` (TemplateDirectConversionModel.v l.29), instantiated by
  `completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated` (TemplateDirectCheck.v l.1296).
  So the witness depends on `hNorm` (`TypingCertificates.DeepNormalizationIn Σ`) and the injectivity statements.
- Therefore: a function cannot be extracted from the proof. A function can be *written* that carries annotated types
  and is exact whenever the function type is a syntactic product after the substitutions made so far (the case
  `H := X`), and needs help (E1 traces) where the checker reduces.
- And the witness does not exist for class (c) (section 0): `conv_Ind`
  (`pcuic/theories/PCUICCumulativitySpec.v:924`) requires `cmp_universe_instance (eq_universe Σ) u u'`
  ("Inductive cumulativity is excluded, so the instances are compared pointwise by equality"), and the Template side
  uses `template_instance_compare := forallb2 compare` (TemplateConversion.v l.84-90, pointwise equality under the
  constraints). The quoter gives polymorphic containers an Irrelevant level (`list`, `option`, `eq`:
  `Polymorphic_ctx ([nAnon], ∅)`, `ind_variance = Some [Irrelevant]`) **[P]**, instantiated by the exact algebraic sort
  of the argument at a free occurrence and by the constant's own level inside a monomorphic constant
  (`nth_error`: `list@{List.400}`, `option@{List.400}`; `rev`: `List.970`) **[P]**. Example, `type_Fix`:
  `nth_error (def term) mfix n = Some decl` with `mfix : mfixpoint term`, which unfolds to `list@{s}(def ..)`,
  `s = {0, BasicAst.191, .532, .533}`, while `nth_error` wants `list@{List.400}(tUp s 400 (def ..))`. A *variable* of the
  first type cannot be given the second by `tUp`, raise/lower or `convSpec0`. In Rocq the instance is not in the
  kernel term at all (template polymorphism), so nothing is visible. I did not check whether the constraints happen
  to equate such pairs (unlikely for `List.400`); if they did, `eq_universe` would make `conv_Ind` apply.

## 2. The checker's computational form

- `template_direct_infer` (l.340-372) is a structural `Fixpoint` into `partial (option T.term)`, in
  `Section Algorithm` (l.299) with `Context declarations (universes : template_universe_comparison) valid_sort valid_instance`
  and `backend : template_split_backend declarations universes`. **[R]**
- `partial A := guarded { defined : hProp ; value : defined → A }` (library `Partial`, `Partial.v` l.20);
  `e ↦ v := defined e ∧ ∀ p, value e p = v`; `hasdef_equiv`. The recursion on reduction uses
  `computational_pfix` (`safechecker/theories/support/PartialFixpoint.v` l.8-45): `Acc_intro_generator 1000`, with the
  comment that the library `pfix` gets stuck on the opaque accessibility proof and "Extraction erases this proof". **[R]**
- `infer_template_direct declarations levels constraints retro valid_sort raw Γ certificate` (l.1327) is
  `value (template_direct_infer declarations (template_environment_universes constraints retro (template_quot_names_of declarations)) valid_sort (direct_instanceb levels constraints) raw Γ) (direct_certificate_domain .. certificate)`.
  The certificate (`direct_checking_certificate`, l.1305, a `Prop` packing `cf`, `Σ`, `wf Σ`, `hInj`, `hHeads`, `hNorm`,
  `hComparison`, the translation equation and a `wf_local`) is needed for *definedness*. So the "computable entry point"
  needs a proof that an annotated well-formed Σ already exists. **[R]**
- **In Rocq nobody evaluates `value` by `vm_compute`.** The tests prove `.. ↦ Some decl` with the tactic `quot_step`
  (`kernel/TemplateDirectQuotTests.v` l.157-196), which walks the binds, `vm_compute`s the pure pieces and certifies
  each partial fixed point by graph lemmas. `prod` and `list` "take minutes each" (`pipeline/TemplateQuoteTemplateTests.v`).
  Real runs are extraction only (`pipeline/run_tests.sh`, `tools/lean-arena-pipeline`). **[R]**
- Pure, `vm_compute`-able pieces: `template_sort_leq` of `template_environment_universes constraints retro quots`
  (`:= Some (if template_prepared_leq_sort_dec (prepare_universes constraints) s t then true else false)`, TemplateConversion.v
  l.76-96); `direct_instanceb`; and, independently of the checker, `leq0_universe_check ϕ u u'` with
  `leq0_universe_check_spec ϕ u u' : leq0_universe_check ϕ u u' = true <-> leq0_universe ϕ u u'`
  (`common/theories/UniversesDec.v`, no hypothesis on `ϕ`). `template_sort_leq_sound` (TemplateConversionCumulSound.v:71):
  `(template_universes Σ).(template_sort_leq) b a = Some true -> leq_sort (global_ext_constraints Σ) b a`, no `wf` hypothesis. **[R]**
  Cost of either on the real constraint set (`typing_environment`: 191 levels, 4,548 constraints **[P]**) not measured.

### What an elaborator looks like
Not "the same recursion with an extra output": the checker's recursion is on Template terms, in `partial`, calls the
reduction backend, and its results are Template types. The annotations it would have to output are not among its
data (1.5). The realistic shape is a **parallel, total, structural function on annotated terms that returns the
annotated type**, i.e. `mvp_reannot_tm : context -> term -> term × option term`
(`setmodel/theories/NestedMvpReannot.v` l.133-166, fuel-free) extended with a check-mode coercion
`coerce t T E` used at `tApp` arguments and at `tInd`/`tConstruct` arguments (expected type = telescope declaration
after `subst_telescope`), mirroring site 1, and at the end of declaration types mirroring site 2:
1. `T == E`: keep;
2. equal after stripping outer lifts: keep (raise/lower);
3. `T = tSort b`, `E = tSort a`: emit `tUp b a t` (only if `b ≠ a`; the checker's `b = a` lift is `conv_up_refl` noise);
4. `t` a lambda, `E` a product: go under the binder; `t` not a lambda, both types products with different codomain
   sorts: eta-expand and recurse (class (e));
5. otherwise leave unchanged (the gate will refuse, or an E1 trace applies).
The prototype in `S/e2/ProbeElab3.v` implements 1-3 and the first half of 4 in about 110 lines and runs on the whole
environment (elaboration itself: 6.7 s for the 18 constructors, a few minutes for 891 declarations with diagnostics). **[P]**

### Can the checker's soundness proof be reused to prove `elab raw = Some t -> typing Σ Δ t T /\ trans t = raw`?
No, not at reasonable cost. (i) The proof constructs witnesses from existential heads, so there is no function to
compare `elab` with; one would have to prove a *uniqueness* statement (the elaborated term is the witness up to the
annotated conversion), which is a coherence theorem for lifts. (ii) It needs `wf Σ` and the certificates of an
annotated Σ to start with, which is what we want to obtain. (iii) `trans t = raw` is false at eta sites (bare global
heads, class (e)); the checker itself only states `trans t = view`. (iv) It would import `hNorm`-style hypotheses
into the set-model theorems.
The cheap proved statement is different and already half there: **the gate's inference is itself a sound checker
of the annotated fragment** (`mvp_infer_app_sound`, NestedMvpInfer.v l.589: `mvp_infer_app Γ t = Some T -> wf_local Σ Γ -> wf_universes Σ t -> Σ ;;; Γ |- t : T`).
With the `tUp` arm of section 4 it proves `typing` for every elaborated field it accepts.

### The untrusted variant, and what stays a hypothesis
`elab` is untrusted preprocessing, like `mvp_reannot` today (which proves only `annot_erase` invariance). The gate
runs on its output. What remains a hypothesis of the final theorems, exactly as today:
- `hwf : wf_ext Σ_elab` for the **whole** elaborated environment. Note that `mvp_env_okb` skips constants
  (`ModelNestedEnv.v` l.339-345), and `annotate` leaves placeholder annotations in constant bodies, so today's
  `typing_environment` cannot satisfy `wf` either; elaborating bodies (which contain `tCase`/`tFix`) is a separate,
  larger task and is the real content of "discharging `wf`".
- the pin. `trans (elab raw) = raw` holds for lifts and raise/lower (provable by a 30-line induction, as
  `mvp_reannot_tm_erase`), and fails at eta sites; there it must be stated up to the checker's own
  `template_adaptation` relation, or checked by a boolean eta-aware comparison (decision D3).

## 3. Does the Template checker accept the real thing?

Nothing was re-run; all of the following is from the repository's own records. **[R]**
- `safechecker/theories/README.md` l.93-97: normal 2,884-declaration self-check closure, "Initial checking wall time
  drops from 19.80s to 11.96s **before the existing conversion rejection**; quotation time is separate."
- `tools/lean-arena-pipeline/README.md` l.129 "Self-checking is not yet established."; l.146-154: the four larger
  PCUIC probes exceed 180 s; `typing` quotation about 10 s; its 2,735-declaration closure has 334 global levels and
  7,014 constraints, and "validating that universe context alone also exceeded a 60-second diagnostic run";
  l.222-243: with wrappers (`Box`, `MRNoConfusion`, Prop-only Stdlib replacements) "the separate **universe-bypassed**
  runs accept `typing` (2,724 declarations), `convSpec0` (2,723), and `wf` (2,793) ... approximately 246-265 seconds
  per run, excluding quotation. This is diagnostic acceptance, not acceptance by the normal checker with universe
  validation enabled"; "normal-universe acceptance remains open. The combined probe with a freshly built normal
  checker reached its 600-second limit without a verdict."
- Input form: the plugin's recursive quotation of aliases (raw Template environment, with source rewrites), run by
  the **extracted OCaml** arena checker (`tools/lean-arena-pipeline/selfcheck.py`, cases `pcuic-typing`, ...). Not
  `typing_environment` of `safechecker/theories/nested/PCUICNativeTypingData.v`, which is an annotated environment
  built by `annotate` from `tmQuoteRecTransp (@PCUICTyping.typing) false` (l.56) and is never given to the checker.
- In Rocq: only small fixtures (`wrap`, `nest`, `both`; `kernel/TemplateDirectQuotTests.v`,
  `pipeline/TemplateQuoteTemplateTests.v`), via `quot_step`. `PCUICNativeTyping*Tests.v` are read-back and positivity
  witnesses for the 15 quoted constructors, not typing. `tools/test-nested-positivity.py` is an extracted positivity run.
- (The test files are in `kernel/`, `pipeline/`, `nested/`; several of the paths under `typing/` in the brief do not exist.)

Consequence. There is no evidence that the Template checker with universes accepts `typing`, and two reasons to
expect that it does not: class (c) (instance equality) and class (e) (product against product goes to conversion,
which compares the codomain sorts by equality; the eta plans exist for constant bodies only) **[I]**. This matches
the README's "existing conversion rejection". So "the checker proves that lifted terms exist" holds per accepted
term, but the premise "the checker accepts `typing`" is not established.

## 4. Gate side

`grep tUp setmodel/theories` **[R]**: the semantic layer already interprets lifts
(`ModelInterp.v` l.146 `| tUp _ _ A => interp g v γ A`, also `headok` l.219, `wfm` l.690; `ModelSound.v` l.2117 `pabs_up`;
`ModelRel.v` l.424 `dom_noocc`; `ModelAbsSyntax.v`, `ModelAbsSem.v`, `ModelNestedAbstraction.v` l.92 uses `inversion_tUp`;
`NestedHeadTranslation.v` l.24; `ModelRecursive.v` l.136). `no_ind_occ` descends through lifts
(`pcuic/theories/PCUICAst.v` l.685), `wf_universes` covers their sorts (`PCUICWfUniverses.v` l.449),
`inversion_tUp` exists (`PCUICConversionBoundary.v` l.383).
**No `tUp` at all** in `NestedMvpIContainer.v`, `NestedMvpCompile.v`, `NestedMvpTarget.v`, `NestedMvpCtorTyping.v`,
`NestedMvpILead.v`, `NestedMvpBodyCheck.v`, `NestedMvpConv.v`, `NestedMvpCtxInst.v`, `NestedMvpTyping.v`; in
`NestedMvpInfer.v` only `mvp_lv` (l.271).

| component | today | needed |
|---|---|---|
| `mvp_infer_app` (NestedMvpInfer.v l.465-539) | `| _ => None` on `tUp`; all comparisons are syntactic `==` | G1: arm `tUp s s' A`: `mvp_infer_app Γ A == Some (tSort s)` and `upb s s'` and `wf_sortb`, result `tSort s'`. G2: at the three check positions (`Ta == A` in `tApp`, `T == d.(decl_type)` in the `inst` loops of `tInd`/`tConstruct`) compare by `mvp_ty_eqb`, equality after lift normalisation (collapse `tUp b c (tUp a b X)` to `tUp a c X`, drop `tUp s s`) and after stripping the remaining outer lifts, each stripped layer re-inferred. Soundness: `type_Up`; `type_Raise`/`type_Lower`; `conv_up_up`, `conv_up_refl` with `type_Conv`. |
| `mvp_infer`, `mvp_mono_inst` (closed gate) | unchanged | **not touched** (closed gate literally unchanged) |
| `mvp_infer_app_of_infer` (l.544) and the `false -> true` monotonicity lemmas | | still hold; one new monotonicity lemma in `upb` |
| `mvp_ufreeb`, `mvp_levels_okb`, `mvp_lv` (E3) | `mvp_lv` already has the `tUp` case | check that `mvp_univ_free` has one |
| occurrence recognition (`SupportedNestedSpec.v` l.59-71, `NestedMvpIContainer.v` l.92-125) | `direct_occ` wants a syntactic `tInd` of the block; `nested_arg kn a := direct_occ kn a || (no_ind_occ kn a && closedn 0 a)` | a closed block-free lifted parameter `tUp s l term` **is already a `nested_arg`**. New: lifted occurrence `tUp b a (tInd block ..)` in `direct_occ`-like positions and as lambda-key body |
| `mvp_wf` (NestedMvpCompile.v l.35) | `tRel/tSort/tProd/tInd`, `_ => false` | `tUp _ _ A => mvp_wf k A` |
| `mvp_beta1`, `mvp_beta_leaf` (l.50, l.85) | the lambda body must be a syntactic `tInd` of the target | see "key body" below |
| `mvp_view_of_term` l.217, `mvp_classify` l.347, `mvp_abstract` l.518, `mvp_occurrence` l.734 | not read in detail; no `tUp` arm, so a lift falls in the default arm | block-free lifted arguments must be treated as opaque block-free terms (probably the default arm already; **to check in stage 1**); a lifted occurrence needs an arm |
| checks in `NestedMvpTarget.v` (`mvp_src_check app`, `mvp_late_okb`, `mvp_orig_lead_okb`, `mvp_container_capb`, `mvp_beta_key_okb` l.3115, `mvp_res_inst_appb`, `mvp_key_ue` l.3591) | call `mvp_infer_app`/`mvp_check_app` (3 direct uses; 16 in `NestedMvpILead.v`, 13 in `NestedMvpConv.v`, 2 in `NestedMvpCtorTyping.v`) | inherit G1/G2 through the section parameter; `mvp_tele_eqb` (restriction R2, syntactic comparison of the key telescope with the parameter type) must use `mvp_ty_eqb` |
| constructor typing proofs (`NestedMvpCtorTyping.v`, 3760 l.) | consume `mvp_infer_app_sound` | unchanged where they only consume `typing`; the G7c-1 case l.1941 ("a lambda key argument whose body is the block") changes with the key body |
| positivity (`ModelRecursive.v` `mpos`, l.136) | the `tUp` case accepts only when `no_ind_occ kn (tUp s s' ty)` | a lifted *occurrence* is refused today; needs `mpos` through `tUp` (the interpretation is the identity, so the semantic lemma is immediate; the syntactic invariance lemmas are the work) |
| semantic layer | interprets `tUp` | nothing |

### The key body of `primitive_typing_hyps`
`type_Prim` passes `typing` unapplied; `annotate` eta-expands it (`saturate`, PCUICNativeTypingData.v l.108), so the
key is `fun Σ Γ t T => typing .. Σ Γ t T` and, once the sorts are right, `fun Σ Γ t T => tUp b a (typing .. Σ Γ t T)`.
Restriction R4 of G7c-3 (handoff l.6146-6165: "the key body is the block itself at its parameters") fails in:
`lam_occ_arg` (`direct_occ kn t || lam_occ_arg kn t` under the lambda), `mvp_beta_leaf`/`mvp_beta1` (match on
`Some (tInd ind u pars)`), `mvp_beta_key_okb` and its `_of_old`/`_of_none` lemmas, `mvp_key_indices`
(NestedMvpILead.v l.501), the G7c-1 case of `NestedMvpCtorTyping.v`, and the invariance lemmas I1
(`lam_occ_arg_of1`, `mvp_key_arg_of1`, `mvp_iocc_of1`, `*_eq1`, `*_not1`).
Two ways:
- **K1 (recommended): lift-transparent beta.** `mvp_lam_body` returns the body with outer lifts stripped and
  remembers the pair `(b, a)`; the beta-reduct put in the copy field is the bare occurrence `typing .. args`, typed at
  `b`. The field of the container was `P args : Type@{a}`; in the copy it is the occurrence at `b`, and the copy's sort
  is the E4 maximum (`mvp_cap_sort`, `mvp_key_sort`), which absorbs the difference because `b <= a` is exactly the
  lift's side condition. R4 becomes "the key body is the block, possibly under outer lifts" (decidable, documented).
- K2: keep the lift in the copy field and teach `mvp_view_of_term`/`mvp_classify`/`mpos` about lifted occurrences. More
  general (also covers `All (fun x => tUp .. (typing ..)) l`-style fields in non-key position), more code.
K1 first; K2 only if the real block shows lifted occurrences outside key bodies (the prototype's class (e) sites
`lift_typing0 (fun ..)`, `All_local_env (..)` suggest it does: 19 sites, to be classified in stage 4).

## 5. Universe constraints in the gate

Today (`setmodel/theories/NestedEnvConsistency.v`, 113 l., read in full): `checked_model {cf} (Σ : global_env_ext)`
takes `Σ.1.(retroknowledge) = Retroknowledge.empty`, `wf_ext Σ`, `axiom_free Σ.1`, `mvp_env_okb Σ.1.(declarations)`;
`checked_sprop_consistency Σ na t hretro hwf haf hok ht` and the others follow. The gate sees declarations only.
`Section Infer` (NestedMvpInfer.v l.22) is already parametrised: `Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool)`,
with soundness hypotheses `hlk`, `hoki` in `mvp_infer_app_sound`.

**Proposal: one more section parameter `upb : sort -> sort -> bool`** for `Section InferApp` only, with
`hupb : forall s s', upb s s' -> leq_sort (global_ext_constraints Σ) s s'` in the soundness section. Then:
- `upb := fun _ _ => false` gives *definitionally today's capture gate* (the `tUp` arm returns `None`, and
  `mvp_ty_eqb` must be written so that it reduces to `==` when no lift is accepted; simplest: keep `==` first,
  `eqb || (uses-lifts-check)`), so every existing lemma about `mvp_env_okb` keeps its statement;
- monotonicity `upb ⊆ upb' -> mvp_infer_app upb Γ t = Some T -> mvp_infer_app upb' Γ t = Some T` is a routine induction.

Two instances:
- **F2 (decide; the literal reading of the decision).** `upb := fun s s' => leq_sortb_check ϕ s s'`, built on
  `leq0_universe_check ϕ` (`UniversesDec.v`, spec without hypotheses) or on `template_sort_leq` of
  `template_environment_universes ϕ retro quots` with `template_sort_leq_sound`. The gate becomes
  `mvp_env_okb_u (ϕ : UnivConstraintSet.t) (decls)`, and the hypothesis becomes
  `hok : mvp_env_okb_u (global_ext_constraints Σ) Σ.1.(declarations)` (for `Σ = (Σ', Monomorphic_ctx)` this is
  `Σ'.(universes).2`; `leq_sort` is monotone in the constraint set, so passing `Σ.1.(universes).2` is also sound).
  "Accepts everything accepted today": `Lemma mvp_env_okb_u_of ϕ decls : mvp_env_okb decls -> mvp_env_okb_u ϕ decls`
  by monotonicity in `upb`, so the old statements are corollaries and the public theorems only get stronger.
  The alternative literal form `hok : mvp_env_okb decls || mvp_env_okb_u ϕ decls` is then unnecessary but equivalent.
  Risk: evaluation cost of the universe decision on 4,548 constraints (not measured; the extracted checker needs
  more than 60 s to *validate* a comparable context, which is a different computation).
- **F1 (derive from `wf`).** `upb := fun s s' => mem (s, s') U`, `U` the list of pairs at the `tUp` nodes of the
  monomorphic declarations of the environment (computed by the gate from `decls`). Soundness: `wf_ext Σ` gives, for
  every node of every declaration, `leq_sort` by a new lemma "typing implies all lift nodes are valid" (an induction
  over `typing` in the style of `typing_wf_universes`, about 200-400 lines; `inversion_tUp` gives the node case).
  No universe data in the gate, **the type of `hok` does not change**, no evaluation cost. Precedent: E3
  (`mvp_lv_sub`, `mvp_levels md cmd`) derives level declaredness from the source block's well-formedness, and
  `mvp_infer_app_sound` already assumes `wf_universes Σ t`. Limit: pairs under a universe instance substitution
  (polymorphic declarations) are not in `U` syntactically; fall back to `s == s'`.
F1 and F2 can coexist (`upb := F1 || F2`). Recommendation in section 8 (D2).

Independently of the choice, a `vm_compute` *test* "every lift inserted by the elaborator satisfies
`leq0_universe_check typing_environment.(universes).2`" (33 distinct pairs in the block **[P]**) is worth having: it is
the only machine check of the lifts that does not presuppose `wf`.

Addendum to section 4, additional facts read **[R]**: `mvp_univ_free` (NestedMvpInfer.v l.213) has no `tUp` arm (`_ => false`),
so a lifted term is never "universe free" and always goes through `mvp_levels_okb` (whose `mvp_lv`, l.271, has the arm);
add `tUp s s' A => mvp_sort_free s && mvp_sort_free s' && mvp_univ_free A`. `mvp_view_of_term` (NestedMvpCompile.v l.217)
and `mvp_classify` (l.347) have default arms `nfv_constant t` / `mk_fixed`: a block-free lifted field is already a
constant field. The positivity proof says "A lift is not of the shape `forall Δ, I ...`: it is block-free"
(`ModelRecursive.v` l.136): a lifted recursive occurrence is refused by positivity, which is one more reason for K1.

## 6. Relation to the upstream refactor

`git -C WT log 74c0c6d30..origin/fully-annotated-syntax`: 7 commits, 258 files, +1549/-796 **[R, `git diff -M --stat`]**:
`0d29082fd` Move shared support into Utils, PCUIC and Template; `eea467c47`, `9d7e914e8` NatLit (WP1);
`12377949f` Name Template typing and cumulative comparison directories explicitly; `870175d8b` Name PCUIC,
almost-untyped Template and environment checkers explicitly; `4c3af787a` Distinguish typecheckers from other checker
directories; `233110be3` Describe mode-free conversion consistently in comments.

| piece relied on | status upstream |
|---|---|
| `typing/TemplateDirectCheck.v`, `TemplateDirectCheckApplication.v` | renamed 100% to `template-typechecker/` |
| `typing/TemplateDirectEnvCheck.v` (98%), `TemplateDirectInductiveCorrectness.v` (97%) | renamed to `template-typechecker/`, `Require` lines only |
| `template/TemplateConversion.v`, `TemplateAnnotationSearch.v` (99%), `TemplateConversionCumulSound.v` (98%) | renamed to `template-cumulativity-checker/` |
| `nested/PCUICNativeTypingData.v` | renamed 100% to `nested-checker/` |
| `support/PartialFixpoint.v` | moved 100% to `utils/theories/PartialFixpoint.v` |
| `support/TemplateEnvUniverses.v` | moved 100% to `pcuic/theories/PCUICEnvUniverses.v` |
| `pcuic/theories/PCUICTyping.v` (6 lines), `PCUICAst.v` (28), `PCUICCumulativitySpec.v` (24) | comments only |
| `PCUICEquality.v` (88 lines), `PCUICAnnotatedTypingUnique.v` (10) | changed, **not inspected** (not used by this design) |
| `common/theories/UniversesDec.v`, `template/translation/PCUICToTemplate.v`, `PCUICConversionChain.v`, `PCUICWfUniverses.v` | unchanged |
| setmodel | `NestedMvpCtorTyping.v` gets `From MetaRocq.PCUIC Require Import PCUICAbstractUniverseIdentity`; a few test/typing files, handoff, README; `safechecker/_RocqProject.in` rewritten |

No statement used here changed. The design below puts all new code in `setmodel/theories` and uses from the
safechecker only `PCUICNativeTypingData` (logical path `MetaRocq.SafeChecker`, unchanged by the renames) and
optionally `template_sort_leq_sound`; from `common` only `UniversesDec`. So a later rebase costs `-R` path lines.
Using `leq0_universe_check` (in `common`) instead of `template_sort_leq` (in the renamed directory) removes even
that dependency (decision D2).

## 7. Staged plan

Rules respected at every stage: no `Admitted`/`admit`/`Axiom`/new `Parameter`/fuel in the gate and its proofs; closed
gate (`app = false`) not touched; capture mode only; the old gate is the instance `upb := fun _ _ => false` so
nothing accepted today is rejected and the old theorem statements remain corollaries; every new restriction is a
boolean and is listed in the handoff. The elaborator is untrusted preprocessing and may be changed freely.

### Stage 0 (1 day, tests only): pin the measurements
- File: `setmodel/theories/NestedMvpElabTests.v` (new, tests) from `S/e2/ProbeElab3.v`.
- Content: the class table of section 0 as `vm_compute` equalities on the real block; and the universe sanity test:
  the 33 lift pairs of the block satisfy `leq0_universe_check typing_environment.(universes).2`. This also measures
  the cost of the universe decision (unknown today) and so decides between F1 and F2.
- Risk: the decision is too slow in `vm_compute`; then F1.

### Stage 1 (smallest testable stage): `tUp` in the capture inference, hand-built shapes
- Files: `NestedMvpInfer.v` (Section InferApp), new tests in `ModelNestedEnvTests.v`.
- Definitions: section parameter `upb`; arm `tUp s s' A` of `mvp_infer_app`; `mvp_univ_free` arm.
- Lemmas: `mvp_infer_app_sound` new case (`type_Up`; 15 lines); `mvp_infer_app_upb_mono`; `mvp_infer_app` with
  `upb := fun _ _ => false` equals the old function (by `reflexivity` if the arm is written as
  `if upb s s' then .. else None` after the recursive call is guarded; otherwise a 20-line induction);
  re-thread the parameter through the roughly 60 call sites (`NestedMvpILead.v` 16, `NestedMvpConv.v` 13,
  `NestedMvpTarget.v` 3, `NestedMvpCtorTyping.v` 2, plus sections) with the instance fixed at the top
  (`ModelNestedEnv.v`), exactly as `oki` is threaded today.
- `upb` instance for this stage: `fun s s' => s == s'` composed with F1 or F2 per D2.
- Tests (hand-built, universes `Set < u`): a block with a field `box (tUp Set u nat)`; a container applied to a
  lifted closed type, `list@{u} (tUp Set u A)` as a nested occurrence parameter next to the block
  (`pair_container (tUp ..) (block ..)`), accepted by `mvp_nested_cap_okb`; a negative test with an invalid pair.
  Needs: lifted block-free parameter is a `nested_arg` (already true), `mvp_wf` arm, compiler default arms.
- Size: 150-300 lines of proof changes, mostly mechanical. Risk: low; the one unknown is whether some lemma in
  `NestedMvpTarget.v` pattern-matches on the shape of key parameters and needs a `tUp` case (the file has none today).

### Stage 2: types modulo lifts (raise/lower, composed lifts)
- Files: `NestedMvpInfer.v` or a new `NestedMvpLift.v`.
- Definitions: `mvp_up_norm` (collapse towers, drop `tUp s s`), `mvp_ty_eqb Γ T E` = `T == E` or, after `mvp_up_norm`
  and stripping outer lifts, equal with each stripped layer `tUp a b X` satisfying `X : tSort a` (re-inferred) and `upb a b`.
  Used at the three check positions of `mvp_infer_app` and in `mvp_tele_eqb`.
- Lemmas: `mvp_ty_eqb_sound : mvp_ty_eqb Γ T E -> t : T -> t : E` (by `type_Lower` down the layers of `T`, `type_Raise`
  up the layers of `E`; `conv_up_up`/`conv_up_refl` + `type_Conv` for the normalisation; needs the sorting of `E`,
  available in the telescope/product premises). 150-250 lines.
- Tests: hand-built `f : tUp s s' A -> B` applied to `a : A`; `prim_val`-like composed lift.
- Risk: medium. `conv_up_up` needs typing premises of the inner type; if the normalisation proof is awkward, restrict
  to "strip outer lifts only" and make the elaborator emit collapsed lifts (it controls the output).

### Stage 3: lifted key body (K1)
- Files: `NestedMvpIContainer.v` (`lam_occ_arg`), `NestedMvpCompile.v` (`mvp_lam_body`, `mvp_beta1`, `mvp_beta_leaf`,
  lemmas `mvp_lam_body_occ`, `mvp_beta_leaf_inv`, `mvp_beta_occ`, `mvp_beta_view`, `mvp_beta_of1`),
  `NestedMvpTarget.v` (`mvp_beta_key_okb` and `_of_old`/`_of_none`, `mvp_beta_new_invalid`), `NestedMvpILead.v`
  (`mvp_key_indices`), `NestedMvpCtorTyping.v` (G7c-1 case, l.1941; uses at l.3190/3354/3697).
- Definitions: `mvp_strip_up`; R4 relaxed to "key body is the block under outer lifts"; the copy field is the stripped
  beta-reduct. New invariance lemma: on a key body without lift everything is literally the old function.
- Semantics: copy field typed at `b`, copy sort is the E4 maximum; `interp (tUp _ _ A) = interp A`, so the container
  instance is the same set. The typing of the constructor of the copy needs `b <= copy sort`, which is what E4 gives.
- Test: hand-built `primitive_typing_hyps`-like container `H (P : A -> Type@{a})` with key `fun x => tUp b a (blk x)`.
- Size: 400-800 lines. Risk: **high**; this is where the 3760-line `NestedMvpCtorTyping.v` is touched. Mitigation:
  do it as "old || new" on the key recogniser so that all existing lemmas keep their hypotheses.

### Stage 4: the elaborator, on the real environment
- File: `NestedMvpElab.v` (new; replaces `NestedMvpReannot.v` as the preprocessing; keep the old file for its tests).
- Definitions: `mvp_elab_tm` (= `mvp_reannot_tm` + `coerce` of section 2), `mvp_elab_ctx/_block/_gdecl/_env`
  (dependency order, constants' types), eta at function-typed arguments.
- Lemmas (cheap, optional): `trans`/erase invariance for the non-eta part (`mvp_elab_tm_strip`: erasing lifts and
  annotations gives the input), in the style of `mvp_reannot_tm_erase`.
- Tests: defect counters per constructor; expected after stages 1-3: classes (b), (d) accepted; class (e) accepted
  where the eta-expanded argument is a legal key/occurrence; remaining = E1 (delta) and class (c).
- Size: 300 lines + tests. Risk: low for the function; the outcome depends on D1.

### Stage 5: class (c), per decision D1; then E1 traces; then the full gate on `typing`
- With D1 option A (quote-side fix) this is a change in `PCUICNativeTypingData.v`'s `annotate` or in an untrusted
  environment transformation, plus the documentation of the changed pin.
- Then the per-conjunct tables of the handoff (l.6660-6672, l.7006-7029) are re-run; target: `mvp_copy_lead_okb`,
  `mvp_beta_key_okb`, `mvp_args_capb`, `mvp_res_inst` pass for all 18 constructors.

### Stage 6 (separate, large): `wf_ext` of the elaborated environment
Not needed for the gate to accept; needed to *use* the final theorem on `typing_environment`. Requires elaborating
constant bodies (`tCase`, `tFix`) and a proved checker for the whole annotated environment, or the Template checker's
soundness on an environment it accepts (not the case today, section 3). Keep as a hypothesis and say so.

## 8. Open decisions

**D1. Class (c): container instances at the boundary with monomorphic constants (21 sites in the block, about 150 in
the dependencies).** No lift placement solves it; the Template checker with universes rejects it too.
- A. *Change the quoted data* (untrusted side): give each use of a polymorphic container inside the block the
  instance required by the consumer and lift the element type, i.e. make `mfixpoint term := list@{L}(tUp s L (def ..))`
  consistently, by elaborating the *definitions of the aliases* (`mfixpoint`, `context`, ...) first with a single
  chosen level per container occurrence, or by replacing algebraic instances with one fresh level and constraints.
  This changes instances, so the pin becomes "equal up to the instances of Irrelevant positions"; it also changes the
  universe context if fresh levels are introduced.
- B. *Quote differently*: have the fork quoter emit the Stdlib list/option functions as universe-polymorphic too (so
  `nth_error@{s}` can be instantiated at the algebraic sort), or monomorphise containers at the quoting stage.
- C. *Extend the annotated system* with instance conversion at Irrelevant positions (`cmp_ind_universes` exists as a
  definition and is unused by `conv_Ind`). Excluded by the brief as I read it (E2 option (iii) was excluded), and it
  would ripple through the set model.
- D. *Restrict the target*: accept the block with those constructor premises abstracted (not the real `typing`).
- Recommendation: decide between A and B after stage 0 measures how many constants are involved; I lean to **B for
  constants whose universe is a single level used only as the container parameter** (`nth_error`, `rev`, `map`, ...: they
  are morally polymorphic), because it keeps the elaborator a pure lift-inserter and the pin exact; A otherwise.
  This must go to the user: it revises the premise of the decision ("lifted annotated terms exist").

**D2. Where does `leq_sort` come from in the gate?** F1 (table from the environment, justified by `wf`; `hok`
unchanged; needs a new 200-400 line induction over `typing`), F2 (decided from the constraints by
`leq0_universe_check` or `template_sort_leq`; gate takes `global_ext_constraints Σ`; old statements are corollaries
by monotonicity; evaluation cost unknown), or both. Recommendation: implement the `upb` parameter (stage 1) so the
choice is an instance; **start with F2 using `leq0_universe_check`** (no dependency on the renamed safechecker
directories, spec lemma without hypotheses, matches the user's decision); fall back to F1 if stage 0 shows the
decision is too slow. `template_sort_leq` is the same decision behind `prepare_universes`; prefer it only if its
prepared state is measurably faster on 33 queries.

**D3. The pin.** `trans (elab raw) = raw` cannot hold at eta sites (bare/partially applied global heads, which
`annotate` already eta-expands with `saturate`, and class (e)). Options: (a) pin up to `annot_erase` + lift erasure +
eta, by a boolean checker; (b) pin through the Template checker's `template_adaptation`; (c) accept an informal pin
as today (`mvp_reannot_*_erase` are the only proved statements). Recommendation: (a), as a test-level check, since
the elaborator is untrusted anyway and the theorem's hypothesis is about the elaborated environment.

**D4. Key body.** K1 (strip the lift in the copy; R4 relaxed to "block under outer lifts") or K2 (lifted occurrences
as first-class views). Recommendation: K1.

**D5. Is `wf_ext Σ_elab` in scope?** The brief hopes the checker's soundness discharges it. It does not (sections 2,
3): the checker has not accepted this environment, and its soundness gives a squashed *other* Σ. Recommendation:
keep `wf_ext` as the documented hypothesis for now (stage 6 separate), and state in the handoff that the gate result
on `typing` will be "accepted by `mvp_env_okb`" with the consistency theorem conditional on `wf_ext`.

**D6. The checker's `b = a` lift.** The witness inserts `tUp b b t`; the elaborator should not (it would need
`conv_up_refl` everywhere). Recommendation: do not emit; let `mvp_up_norm` drop it if it appears.

### Not verified
- `TemplateDirectCheckEliminations.v` and the inductive/constructor correctness proofs were not read (only statements
  of the environment-level lemmas).
- No run of the direct checker was made; section 3 relies on the two READMEs. The claim that the normal checker
  rejects classes (c) and (e) is an inference from `direct_check` and `template_instance_compare`.
- Whether the universe constraints of `typing_environment` equate any of the class (c) pairs (stage 0 can test it
  with `leq0_universe_check` in both directions).
- Cost of `leq0_universe_check` / `template_sort_leq` on 191 levels and 4,548 constraints.
- Hypotheses of `template_sort_leq_complete` (`TemplateConversionSplitInferred.v:285`).
- The prototype does not handle `tCase`/`tProj`/`tLambda` bodies in check mode; its counts for the dependencies
  (528 mismatches in 22 declarations, 439 of them in `convSpec0`) include those gaps. The block's counts do not
  involve such terms except 2 "fun-not-prod" sites.
- That the compiler's default arms really treat a block-free lifted argument as opaque everywhere in
  `NestedMvpTarget.v` (no `tUp` there today); stage 1 tests decide.
- `PCUICEquality.v` upstream changes (88 lines) were not inspected.
