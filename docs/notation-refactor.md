# Notation refactor of the statements

Branch `fas-notations`, from `origin/fully-annotated-syntax` at `06a74bff8`.
Goal: write the statements of lemmas, theorems and root definitions with the
notations of the development, and give typing and conversion UTF-8 notations.
Only readability changes: no statement changes meaning (see section 6).

## 0. State of the base tip

Built at `06a74bff8` before any change (per file cap 1800 s, 48 GB):
utils, common, pcuic, template, export and setmodel are green. safechecker
is red in six leaf test files, which no other file depends on; 385 of its
392 files compile. The refactor leaves these six files untouched, and its
pass criterion for safechecker is: the same six failures and no others.

| File (safechecker/theories) | Error at base |
|---|---|
| template-cumulativity-checker/TemplateConversionDeltaHeightsTests.v | line 42, characters 72-83: `Unable to unify "Some (TemplateDeltaHeights.T.tConst (MPfile [], "base") [], ...)"` |
| template-cumulativity-checker/TemplateRecursiveExecutionTests.v | line 19, characters 7-29: `arguments_under_lambda` has type `untyped_conversion ... ↦ Some true`, expected `(if template_backend_prefer_split then ... else ...) ↦ ...` |
| template-cumulativity-checker/TemplateProductionComparisonTests.v | line 22, characters 49-78: `Unable to unify "defined (untyped_recursive_run ?Σ ?universes ?q) /\ ..."` |
| almost-untyped-template-checker/UntypedNestedArgumentTests.v | line 128, characters 22-33: `Unable to unify "Some (tSort ...)"` |
| template-typechecker/TemplateNatWorkerParsingTests.v | line 20, characters 7-18: `Unable to unify "None" with "arithmetic_worker_parse (tApp (tConst (MPfile [], "unrelated") []) arguments)"` |
| environment-checker/TemplateDirectQuotTests.v | no error message: killed by the 1800 s per file cap of the build (make error 143) |

The first five are unification failures of computed test values and are
deterministic: TemplateNatWorkerParsingTests.v, compiled alone, fails with the
same message after 4 seconds, far from any time or memory cap. The sixth is
an effect of the build settings, not an error of the file.

## 1. Notations: old and new

| Relation | Old notation | New notation (printing) | Kept, only parsing |
|---|---|---|---|
| `typing Σ Γ t T` | `Σ ;;; Γ \|- t : T` (PCUICTyping.v:71, 317) | `Σ ⨾ Γ ⊢ t : T` | `Σ ;;; Γ \|- t : T` |
| `convSpec0 typing Σ Γ t u A` | `Σ ;;; Γ \|- t =s u : A` (PCUICTyping.v:323, expanded to `convSpec`) | `Σ ⨾ Γ ⊢ t ≡ u : A` | `Σ ;;; Γ \|- t =s u : A`, `Σ ;;; Γ ⊢ t =s u : A` |
| `convSpec0 ?typing Σ Γ t u A` inside the inductive | `Σ ;;; Γ ⊢ t =s u : A` (PCUICCumulativitySpec.v:434, 1866) | `Σ ⨾ Γ ⊢ t ≡ u : A` | `Σ ;;; Γ ⊢ t =s u : A` |
| `conv_context _ cmp_decl_sort Σ Γ Δ` | `Σ ⊢ Γ =s Δ` (PCUICCumulativitySpec.v:1885) | `Σ ⊢ Γ ≡ Δ` | `Σ ⊢ Γ =s Δ` |
| `well_subst Σ Γ σ Δ` | `Σ ;;; Δ ⊢ σ : Γ` (Syntax/PCUICInstDef.v:76) | `Σ ⨾ Δ ⊢s σ : Γ` | `Σ ;;; Δ ⊢s σ : Γ` (the old text itself is gone: it is the grammar of typing) |

These are all the notations of the tree that use `;;;`, apart from the one
of common described below. The mixed forms `Σ ;;; Γ ⊢ t : T` and
`Σ ;;; Γ ⊢ t ≡ u : A` are not declared.

All are at level 50 with their arguments at the next level, as before.

Existing notations used as they are:

| Notation | Expands to | Defined at |
|---|---|---|
| `x@[u]` | `subst_instance u x` | common/theories/Universes.v:2399 |
| `x@@[u]` | `subst_level_instance u x` | common/theories/Universes.v:2394 |
| `M {j := N}` | `subst1 N j M` | pcuic/theories/PCUICAst.v:488 |
| `Γ ,, d` | `snoc Γ d` | common/theories/BasicAst.v:362 |
| `Γ ,,, Δ` | `app_context Γ Δ` | common/theories/BasicAst.v:366 |
| `lift0 n t` | `lift n 0 t` | abbreviation |
| `wf_local Σ Γ` | `All_local_env (lift_typing1 (typing Σ)) Γ` | pcuic/theories/PCUICTyping.v:69, 318 |
| `t.[σ]`, `↑`, `⇑ σ`, `σ ∘s τ`, `t ⋅ σ`, `s ⋅n σ`, `↑^k`, `⇑^n σ` | sigma calculus | pcuic/theories/PCUICSigmaCalculus.v:668 to 1002 |
| `Σ ⊢ t ==[ n ] u` | `eq_term_upto_univ_napp` | pcuic/theories/PCUICEquality.v:353, 477 |
| `t ≡ u` (level 70) | `upto_names` | pcuic/theories/PCUICEquality.v:1205 |

Notations of other packages. `common/theories/EnvironmentTyping.v:3113`
declares `Σ ;;; Γ |- t : T` inside `Module Type Typing`, whose only instance is
`PCUICTypingDef` (PCUICTyping.v:350); it is left as it is and common is not
touched. template and safechecker declare no typing notation of their own:
their statements use the PCUIC one. setmodel has `x ≡ y` (level 70, set
equality, setmodel/theories/SetLogic.v:64), which does not clash: the
conversion notation is at level 50 and its arguments at level 49.

Corrected figure: the form `;;; ... |-` occurs on about 1300 lines of the tree
(pcuic 1107, setmodel 145, safechecker 41, common 3), not 65000.

## 2. Decisions to review

**RULED: the well_subst notation is renamed to `⊢s`.**
Ruling (user, 2026-11-22): "I prefer ⊢s for substitution".
`Σ ;;; Δ ⊢ σ : Γ` was already the notation of `well_subst`, with exactly the
grammar wanted for typing, so the two cannot coexist. Old text:
`Notation "Σ ;;; Δ ⊢ σ : Γ" := (well_subst Σ Γ σ Δ) (at level 50, Δ, σ, Γ at next level).`
New text: the same with `"Σ ;;; Δ ⊢s σ : Γ"`. Its 59 occurrences in 8 pcuic
files are rewritten, proof scripts included, in a commit of their own (the
separator ruling below then makes the printed form `Σ ⨾ Δ ⊢s σ : Γ`). `⊢s`
is one token; no text of the tree had `⊢` directly followed by `s` before,
so no other site had to be touched. A variable named `s` after the typing
turnstile must be written with a space, `⊢ s`.

**RULED: the separator `;;;` becomes `⨾`.**
Ruling (user, 2026-11-22): "go with B".
The printing notations use the single character `⨾` (U+2A3E, Z notation
relational composition) in place of `;;;`. Every `;;;` form is kept as
`only parsing`, so proof scripts are not rewritten; statements and the rule
definitions of `typing` and `convSpec0` are rewritten to the new form.
Scratch test (on the base build): `⨾` is a token of its own, `Σ⨾Γ` and
`(Σ0, φ)⨾[]⊢t:A` parse; old and new forms coexist at level 50; Rocq prints
`Σ ⨾ Γ ⊢ t : A`, `Σ ⨾ Γ ⊢ t ≡ u : A`, `Σ ⨾ Δ ⊢s σ : Γ`; an ltac pattern
written with `;;; |-` matches a goal printed with `⨾ ⊢`.
Typing the character: it has no ASCII input, so use an editor abbreviation.
Emacs: `C-x 8 RET 2A3E`, or an abbrev or `quail` rule mapping `\;;` to `⨾`.
VS Code: a snippet or the `unicode-latex` style extension with a custom
entry (the LaTeX name is `\fcmp`). Vim: `:digraph` or `:inoremap`. In a
proof script the old `;;;` forms always work.

**Decision (to review): the conversion notation expands to `convSpec0 typing`.**
Outside the inductive, the old `Σ ;;; Γ |- t =s u : A` expanded to
`@convSpec _ _ typing Σ Γ t u A`, where `convSpec typing Σ Γ := convSpec0 typing Σ Γ`
is a definition, while about 1550 statements say `convSpec0 typing Σ Γ t u A`.
The old notation was used in 5 places only (3 in PCUICTyping.v, 2 in
Typing/PCUICWeakeningEnvTyp.v). Experiment (scratch file `E1.v`, compiled
against the base pcuic): with the `convSpec` form, `constr_eq` against
`convSpec0 typing Σ Γ t u A` fails and
`match type of H with convSpec0 _ _ _ _ _ _ => _ end` fails; only unification
up to delta (`eauto`, `apply`) still works. Rewriting 1550 statements to that
form would change each of them by a delta step and endanger every proof that
matches on the head. So the notation is changed instead: both the new
`⊢ ≡` form and the old `|- =s` form now expand to `@convSpec0 _ _ typing Σ Γ t u A`.
Every rewritten statement is then syntactically equal, after elaboration, to
what it was (experiment `E2.v`: `constr_eq` succeeds), and only the 5 old uses
change, by one delta step. `convSpec` itself is kept.

**Decision (to review): the UTF-8 forms print, the ASCII forms only parse.**
`|-` and `=s` remain accepted everywhere, so no proof script is rewritten.
Goals and error messages now print `⊢` and `≡`. No proof depends on printed
output; ltac patterns written with `|-` still match (experiment `E3.v`).
Inside the `convSpec0` inductive the notation leaves the typing relation
open; PCUICTyping.v redeclares the same notation with `typing` pinned (with
`#[warning="-notation-overridden"]`), as Conversion/PCUICOnFreeVarsSpec.v:955
already did locally.

## 3. Statement occurrences before the rewrite

Statement text only (not proofs), at `06a74bff8`. Columns: pcuic, template,
safechecker, setmodel. Statements: 6313, 574, 11470, 7093.

| Form | pcuic | template | safechecker | setmodel |
|---|---|---|---|---|
| `typing ...` plain (partial applications included) | 3243 | 9 | 4809 | 220 |
| `;;; \|- :` notation | 913 | 0 | 54 | 130 |
| `convSpec0 ...` plain | 784 | 1 | 813 | 94 |
| `\|- =s` notation | 4 | 0 | 0 | 0 |
| `subst_instance u x` plain | 390 | 1 | 386 | 179 |
| `x@[u]` | 572 | 0 | 96 | 32 |
| `subst1` plain | 4 | 1 | 0 | 0 |
| `M {j := N}` | 103 | 0 | 13 | 2 |
| `app_context` plain | 0 | 0 | 3 | 0 |
| `,,,` | 903 | 0 | 724 | 100 |
| `lift n 0 t` plain | 0 | 0 | 3 | 0 |
| `lift0` | 323 | 0 | 286 | 37 |
| `All_local_env (lift_typing...` plain | 92 | 0 | 4 | 37 |
| `wf_local` | 817 | 1 | 512 | 79 |
| `conv_context` plain | 2 | 0 | 0 | 0 |
| `Σ ⊢ Γ =s Δ` | 1 | 0 | 0 | 0 |

Rewrites the script performs on this tip (dry run): pcuic 1528 typing, 776
conversion, 337 `@[u]`, 30 `wf_local`, 3 `{j := N}`, and 917 + 5 ASCII tokens
turned into `⊢` and `≡`; template 8 typing, 1 conversion, 1 `@[u]`;
safechecker 3634 typing, 739 conversion, 337 `@[u]`, 9 `lift0`, 3 `,,,`, 54
tokens; setmodel 107 typing, 40 conversion, 194 `@[u]`, 1 `lift0`, 130 tokens.
common has 4 plain `subst_instance` inside a functor and is skipped; export
and utils have none.

Left in plain form by design: partial applications (`lift_typing typing Σ Γ j`,
about 500 statements; `ctx_inst (typing Σ)`; `(convSpec0 typing)` or
`(typing Σ)` passed as an argument), explicit `@typing cf gc ...` and
`@convSpec0 cf gc typing ...`, `convSpec0` at a typing relation other than
`typing`, and everything that is not a statement (hypotheses, `Context`,
fields, `Instance`, `Equations`, `Fixpoint`, proof scripts).

## 4. Frequent relations without notation (candidates, none introduced)

Occurrences in statements, as heads applied to the environment, all packages:
`wf` 681, `declared_inductive` 643, `lift_typing typing Σ Γ j` about 500,
`whnf` 502, `deep_normal` 480, `wf_sort` 476, `Chain Σ Γ A B` 470 (pcuic 223,
safechecker 246, setmodel 1), `deep_type` 442, `template_universes` 430,
`certified_derivation` 421, `normal_form_eqb` 419, `consistent_instance_ext`
380, `declared_constructor` 373, `normal_derivation` 352, `whne` 254,
`normal_ctx_bridge` 238, `declared_constant` 222, `whred` 214, `deep_neutral`
201, `DeepNormalizationIn` 201, `whred1` 199, `DeepTypeCtorInjStatement` 191,
`eq_sort` 187, `deep_args` 143, `subslet` 131, `conv_ctx` 123,
`DeclarativeNeutralInjectivity` 123, `compare_sort` 112, `Raise` 101 (pcuic
47, safechecker 54), `declarative_neutral_agree` 99,
`DeclarativeComparisonInjectivity` 58, `template_heterogeneous_conversion` 57.
The best candidates for a notation are the judgment-like ones: `Chain`,
`Raise`, `whred`, `whred1`, `whnf`, `whne`, `deep_normal`, `deep_neutral`,
`lift_typing typing Σ Γ j` and `conv_ctx`. No notation is introduced for
them here; that is left to the user.

## 5. The rewrite method

A script (`nrw.py`, kept outside the repository) splits each file into
sentences (aware of comments and strings), and only edits statement text:
the whole sentence of a `Lemma`, `Theorem`, `Corollary`, `Proposition`,
`Fact`, `Remark` or `Property`; for a `Definition` or `Example`, the text
before the top level `:=`, and the body too when the declared type is a
sort (root and assumption statements). It tokenizes the statement, builds
the bracket tree and rewrites innermost first:

- `typing Σ Γ t T` with exactly four arguments, not itself an argument,
  becomes `Σ ;;; Γ ⊢ t : T`;
- `convSpec0 typing Σ Γ t u A` with exactly six arguments, the first being
  literally `typing`, becomes `Σ ;;; Γ ⊢ t ≡ u : A`;
- `subst_instance u x`, `subst1 N j M`, `lift n 0 t`, `app_context Γ Δ`,
  `snoc Γ d`, `All_local_env (lift_typing1 (typing Σ)) Γ` become their
  notations;
- the tokens `|-` and `=s` become `⊢` and `≡` (also inside the `Inductive`
  declarations of pcuic, so that the rules read the same way).

Parentheses around an argument are dropped only when its content is an
application or a context extension; the result is put in parentheses unless
it stands alone between brackets or next to a looser connective (`->`, `,`,
`×`, `/\`, `<->`, `:`).

## 6. How sameness is verified

For every statement the script changes, the elaborated type is printed
before and after with `Set Printing All` (`Check @name`, or `Print name`
when the body of a definition was rewritten) and the two outputs are
compared with `diff`; they must be identical. Notations do not exist in
that output, so identity there is identity of the elaborated terms. This
covers all roots and open assumptions whose text changes. Statements inside
functors (setmodel) cannot be reached by a qualified name; for those the
same commands are injected after the proof in a scratch copy of the file,
compiled before and after. Every package is then rebuilt in full, and no
`Admitted`, `admit` or `Axiom` is added.

## 7. Result

Commits, on top of `06a74bff8`: the survey, the `⊢s` rename, pcuic (two
commits), template, safechecker, setmodel. common, utils and export are
untouched.

### Counts in statement text, before and after

Columns: pcuic / template / safechecker / setmodel.

| form | before | after |
|---|---|---|
| typing notation (`;;; |- :` before, `⨾ ⊢ :` after) | 913 / 0 / 54 / 130 | 2320 / 8 / 3692 / 237 |
| `typing` written plainly (every form, partial applications included) | 3243 / 9 / 4809 / 220 | 1060 / 0 / 446 / 73 |
| conversion notation (`|- =s` before, `⨾ ⊢ ≡` after) | 4 / 0 / 0 / 0 | 777 / 1 / 735 / 40 |
| `convSpec0` written plainly | 784 / 1 / 813 / 94 | 6 / 0 / 74 / 54 |
| `x@[u]` | 572 / 0 / 96 / 32 | 909 / 1 / 432 / 226 |
| `subst_instance` written plainly | 390 / 1 / 386 / 179 | 56 / 0 / 54 / 12 |
| `M {j := N}` | 103 / 0 / 13 / 2 | 106 / 0 / 13 / 2 |
| `,,,` | 903 / 0 / 724 / 100 | 903 / 0 / 727 / 100 |
| `lift0` | 323 / 0 / 286 / 37 | 323 / 0 / 296 / 38 |
| `wf_local` | 817 / 1 / 512 / 79 | 821 / 1 / 512 / 79 |
| `⊢s` (well_subst) | 35 as `⊢ σ : Γ` | 35 / 0 / 0 / 0 |

The old ASCII forms `;;; |- :` and `|- =s` no longer occur in any statement;
they remain in proof scripts, where they parse to the same terms.

Rewrites applied by the script: pcuic typing 1529, convSpec0 779,
subst_instance 337, wf_local 30, subst1 3, separator 3403; template typing 8,
convSpec0 1, subst_instance 1; safechecker typing 3634, convSpec0 739,
subst_instance 336, lift0 10, app_context 3, separator 54; setmodel typing 107,
convSpec0 40, subst_instance 194, lift0 1, separator 130.

### What stays plain, and why

All remaining plain occurrences are positions where the notation does not
apply:

- `typing` passed as an argument or partially applied: `lift_typing typing Σ Γ j`
  (348 / 0 / 272 / 147), `case_side_conditions ... typing Σ Γ ...`,
  `ctx_inst (typing Σ)`, `on_obligation (typing Σ) Γ`,
  `All_local_env_over (typing Σ)`, `All_local_env (lift_typing ...)` as an
  argument.
- `(convSpec0 typing)` passed as an argument, for example
  `constructor_uniform (convSpec0 typing)` (2 / 0 / 71 / 54).
- `subst_instance` partially applied or under `map`, and explicit `@typing cf gc`.
- 15 pcuic statements in which `typing` is a bound variable (a section
  `Context` or a lemma binder): the notations pin the global `typing`, so using
  them there would change the meaning. They are in `PCUICCumulativitySpec.v`
  (`is_relevant`, `is_irrelevant`, `convSpec`, `conv_spec_refl`,
  `convSpec0_ind_all`, `convSpec0_rect`, `convSpec0_rec`, `convSpec0_ind`),
  `PCUICCumulSize.v` (`is_relevant_size`, `is_irrelevant_size`, `csc_size`,
  `cbt_size`), `Conversion/PCUICOnFreeVarsSpec.v` (`case_open_facts`,
  `convSpec0_is_open_gen`) and `PCUICTyping.v` (`primitive_typing_hyps_size`).
- The six safechecker test files that are red at the base tip (section 0) are
  left untouched; one of them holds one rewritable statement.
- Declarations that are not statements: `Context`, `Variable`, `Hypothesis`,
  `Instance`, `Equations`, `Fixpoint`, and, outside pcuic, inductive
  constructors and record fields.

### Decision to review: the parameterised conversion notation has its own scope

Inside `PCUICCumulativitySpec.v` the conversion notation leaves `typing` as a
hole (the judgment is still a parameter there). Declared in `type_scope` it
competed with the pinned notation of `PCUICTyping.v` under the same string, and
the last import won (`Conversion/PCUICNormalCertificate.v` failed with "Cannot
infer this placeholder"). The parameterised notation now lives in
`conv_spec_scope`, opened locally in `PCUICCumulativitySpec.v` only. The local
override in `Conversion/PCUICOnFreeVarsSpec.v` became dead and was removed.

### Proofs touched

None. No proof script was edited for the statement rewrite. The `⊢s` rename
did rewrite the 59 uses of the old notation, proof scripts included, because
the old string had to be freed.

### Two rewriter bugs, found by the build and repaired

- `subst_instance u t.[σ]` was first rewritten to `t@[u].[σ]`, which reads
  differently. Two statements were hit (`shift_subst_instance`,
  `inst_subst_instance`); both failed to compile and were restored to their
  meaning by hand. The tokenizer now treats `.[` as a postfix.
- When dropping the parentheses of `f(subst_instance u t)` the separating space
  was lost (`ft@[u]`). 26 sites in safechecker `nested-checker` files; all
  were unbound identifiers or lexical errors, and were repaired.

Both classes are also covered by the comparison below, which would have shown
any silent change.

### Verification performed

- Before and after the rewrite, for each of the 4206 rewritten statements and
  for each of the 75 roots and open assumptions, `Check @name` (or `Print name`
  for a definition whose body was rewritten) under `Set Printing All`, compared
  with `diff`. Statements inside functors of setmodel (226, plus 13 roots) were
  printed by compiling an instrumented scratch copy of their file.
- Roots: identical in all three packages (pcuic 8, safechecker 35, setmodel 32).
- Statements: identical, except three pcuic files. `PCUICTyping.v` (2
  statements) and `Typing/PCUICWeakeningEnvTyp.v` (1) show `convSpec0` where
  `convSpec` was printed: the five old uses of the `|- =s` notation, one delta
  step, as decided in section 2. `PCUICCumulSize.v` prints
  `PCUICTyping.All_local_env` for `PCUICCumulativitySpec.All_local_env`, two
  names of the same constant (checked with `Locate` and `constr_eq`).
- The two names of `TemplateConversionDeltaHeightsTests.v` cannot be printed,
  before or after: the file is red at the base tip and was not changed.
- Builds: utils, common, pcuic, template, export, setmodel green; safechecker
  shows exactly the six failures of section 0 and no other.
- No `Admitted`, `admit` or `Axiom` appears in the diff.
- `make -C pipeline test` passes on the final tip (exit 0). It was not run at
  the base tip.
