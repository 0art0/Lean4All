# Notation refactor of the statements

Branch `fas-notations`, from `origin/fully-annotated-syntax` at `06a74bff8`.
Goal: write the statements of lemmas, theorems and root definitions with the
notations of the development, and give typing and conversion UTF-8 notations.
Only readability changes: no statement changes meaning (see section 6).

## 1. Notations: old and new

| Relation | Old notation | New notation (printing) | Kept, only parsing |
|---|---|---|---|
| `typing Σ Γ t T` | `Σ ;;; Γ \|- t : T` (PCUICTyping.v:71, 317) | `Σ ;;; Γ ⊢ t : T` | `Σ ;;; Γ \|- t : T` |
| `convSpec0 typing Σ Γ t u A` | `Σ ;;; Γ \|- t =s u : A` (PCUICTyping.v:323, expanded to `convSpec`) | `Σ ;;; Γ ⊢ t ≡ u : A` | `Σ ;;; Γ \|- t =s u : A`, `Σ ;;; Γ ⊢ t =s u : A` |
| `convSpec0 ?typing Σ Γ t u A` inside the inductive | `Σ ;;; Γ ⊢ t =s u : A` (PCUICCumulativitySpec.v:434, 1866) | `Σ ;;; Γ ⊢ t ≡ u : A` | `Σ ;;; Γ ⊢ t =s u : A` |
| `conv_context _ cmp_decl_sort Σ Γ Δ` | `Σ ⊢ Γ =s Δ` (PCUICCumulativitySpec.v:1885) | `Σ ⊢ Γ ≡ Δ` | `Σ ⊢ Γ =s Δ` |
| `well_subst Σ Γ σ Δ` | `Σ ;;; Δ ⊢ σ : Γ` (Syntax/PCUICInstDef.v:76) | `Σ ;;; Δ ⊢ σ :s Γ` | none (renamed) |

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

**Decision (coordinator, to review): the well_subst notation is renamed.**
`Σ ;;; Δ ⊢ σ : Γ` was already the notation of `well_subst`, with exactly the
grammar wanted for typing, so the two cannot coexist. Old text:
`Notation "Σ ;;; Δ ⊢ σ : Γ" := (well_subst Σ Γ σ Δ) (at level 50, Δ, σ, Γ at next level).`
New text: the same with `"Σ ;;; Δ ⊢ σ :s Γ"`. Its 43 uses in 8 pcuic files
are rewritten, proof scripts included, in a commit of their own. An
alternative name is `Σ ;;; Δ ⊢s σ : Γ`; changing the name later is a
mechanical rename.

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
