# A set model of the kernel: consistency

This subproject proves that the kernel of `pcuic/` is consistent, by
interpreting well-formed environments and typed terms in every model of an
intuitionistic set theory with universes. It depends on `pcuic/` and on the
structural guard in `safechecker/theories/template-typechecker/GuardChecker/`, not on the checker. Build it
with `make setmodel` from the repository root (which builds `safechecker`
first); `make` (`make all`) builds it too.

## What is proved

The two review-surface files state the theorems as module types; the files
proving them implement those module types for every model of the set theory.

- [`theories/ConsistencySpec.v`](theories/ConsistencySpec.v), proved in
  `Consistency.v`. `ConsistencySig` (`Consistency`): for `wf_ext Σ`,
  `only_supported Σ` and `axiom_free Σ` (no constant without a body but the
  quotient constants), there is
  no closed term of type `forall P : SProp, P` (`sprop_consistency`, with
  `sprop_checker_flags`) nor of type `forall P : Prop, P` (`prop_consistency`,
  with `prop_checker_flags`), and no closed term inhabits a declared inductive
  type without constructors (`empty_inductive`, any flags).
- [`theories/CheckerConsistencySpec.v`](theories/CheckerConsistencySpec.v),
  proved in `CheckerConsistency.v`. `CheckerConsistencySig`
  (`CheckerConsistency`): the corollary for global environments, at the
  judgement a checker establishes (`wf Σ`). In a well-formed global
  environment satisfying the same side conditions, no declared constant has
  type `forall P : s, P` for a propositional sort `s`, whatever the
  annotations of the product (`wf_env_no_forall_P_P`), nor a declared
  inductive type without constructors as its type
  (`wf_env_no_empty_constant`).

Both are stated for typing at the recursor-shaped guard
`structural_guard_checker`
(`safechecker/theories/template-typechecker/GuardChecker/PCUICStructuralGuard.v`), whose contract
`GuardCheckerCorrect` is proved
(`PCUICStructuralGuardCorrect.structural_guard_checker_correct`). The
statements have no premise about the guard.

Each theorem has three variants with axioms, stated after the axiom shapes:
`ConsistencyAxiomsSig`/`CheckerConsistencyAxiomsSig` (`ConsistencyAxioms`,
`CheckerConsistencyAxioms`; every model of `IZFU`, `safe_axioms`),
`ConsistencyEMSig`/`CheckerConsistencyEMSig` (every model of `IZFU_EM`,
`classical_safe_axioms`, adding excluded middle) and
`ConsistencyACSig`/`CheckerConsistencyACSig` (every model of `IZFU_AC`,
`choice_safe_axioms`, adding excluded middle and the axiom of choice).

**Nested semantics now follows the paper's mutual-first construction.**
The ordinary mutual target is modeled first; original containers are then
instantiated at completed, small target families. The Box/Tree example has
full target checking/model extension, `BoxTreeM ≡ Box TreeM`, constructor and
branch equations, and nested induction. In particular, `node (wrap leaf)`
belongs to the new interpretation. The old universe-guard counterexample
remains valid and is preserved: the new interpretation is deliberately not
identified with that old nested least-prefixed-point intersection.
See the [realization and remaining obligations](NESTED_MODEL_HANDOFF.md#mutual-first-realization-and-the-repaired-boxtree-example).
General source translation and consistency extension remain unfinished;
`only_supported` and checker acceptance are unchanged.

## Nested inductives: semantic mutualization

`ModelNestedPolynomialSets.v` constructs small parameter/self container sets
for every argument independently of a source model or selected specialization.
It retains the parameter universe guard, proves smallness constructively even
for invalid arguments, and derives unfolding, induction, universe independence
and covariance at small parameters. Actual emitted copies equal this set
interpretation by completed-target leastness and bounds. Composing these
parameterized interpretations and constructing the full source semantic
environment remain open.

`ModelNestedFinitePair.v` derives two-family decomposition from actual target
induction. `ModelNestedCompositionalRealizationTests.v` uses it to realize
Tree/Rose/Box from actual emissions: RoseTree satisfies the nested Rose
fixed-point equation at completed Tree, and BoxRoseTree equals original Box at
the small completed RoseTree. Constructor/case computation and nested induction
are proved without assuming an original Rose model.

`ModelNestedFiniteFamily.v` generalizes the pair to N copy families (joint
least fixed point of the selected copies, nested equation for the main family,
copies at the completed main family). `ModelNestedContainerRealization.v`
proves, for every first-order container block (uniform `Type` parameters, no
indices, non-dependent fields that are parameters or block bodies), that the
original container evaluated at completed families equals the corresponding
copy families (`completed_container_realization`), and that it is small.
`ModelNestedContainerRealizationTests.v` re-derives Rose/Box as instances.
`ModelNestedBlockRealization.v` drops the templates and works on the
declaration. Every block accepted by `SupportedNestedSpec.nested_container`
(including universe-polymorphic ones, at any consistent instance) is a
`block_shape`. A selected body is the least fixed point of its constructor
algebra at any fitting parameters (`block_fixed_point`). Recursive fields may
be direct (`C A`) or under a closed-domain arrow (`X -> C A`). Every other
field (parameters, closed captures, closed function types) is read by its
fixed semantics. Every selected body, informative or not, is small at its
declared sort (`block_family_small_selected`). Fields nested through another
container inside the container (`list (C A)`) remain; they need the earlier
block's M6 realization (see the M5 entry of `NESTED_MODEL_HANDOFF.md`). Two block shapes related field by field by a copy map
(`blocks_corr`, the interface for the M3 compiler) have equal semantics
(`block_realization`, instance `completed_block_realization`).
`NestedSupportedTarget.v` (M3, MVP fragment) proves that an MVP-shaped
`nested_declaration_block` is supported/plain, block-shaped for every
selection, and installable with an environment model when its typing check is
supplied. `ModelNestedSupportedCorr.v` turns a decidable specialization
certificate (`nested_copy_certb`) into `blocks_corr` and `block_realization`
for copies that specialize a container occurrence (`subst (List.rev args)`,
after `subst_instance` at the key instance: since G2 the container may be
universe polymorphic, the source instance and the target instance may differ
as long as the key instance is closed).
Rose/list, Box→Tree and the Box copy of Box→Rose→Tree are regressions.
Deriving the typing check from the source derivation is still open (see the
M3 entry of `NESTED_MODEL_HANDOFF.md`). `NestedInductiveRenaming.v` provides
the environment side of the needed renaming transport (`rename_agree`,
declarations, telescopes, `ctx_inst`, staged `arities_env`).
`NestedInductiveRenamingCases.v` shows that renaming commutes with the case
and projection constructions. `NestedInductiveRenamingTyping.v` proves the
typing transport `typing_rename_inductives` (with the convSpec0 and
`wf_local` companions) under `rename_agree`, `f` injective, preserved uniform
prefixes, `rename_rec_agree` and fresh target names; the guard side follows from
the global-renaming laws of `GuardCheckerCorrect`
(`guard_rename_inductives`, `guard_obligations_rename_inductives`).
`NestedInductiveRenamingPrefix.v` discharges the uniform-prefix premise on the
staged `arities_env` environments where the constructor typings live
(`uniform_prefix_arities`, `prefix_agree_arities_env`); on full compiled
declarations it is false in general. The container-to-copy transport and
the end-to-end theorem without caller typing premises are still open.
*Capture route (historical).* The next four files, together with
`NestedCaptureCertificates.v`, `NestedCopyCaptures.v` and the restrictions
R2/R3 of `SupportedNestedSpec.nested_supported`, belong to the old capture
route. They are not on the route-(B) critical path. R2 and R3 are not
conjuncts of `mvp_env_okb` (`ModelNestedEnv.v`), and no route-(B) file
imports these files. They still build and are kept for reference (see
"Generalization plan (2026-11-08)", G0, in `NESTED_MODEL_HANDOFF.md`;
G2 there lists the remaining universe restrictions: monomorphic sources and
closed key instances).
`NestedFaithfulAnnotations.v` proves that the decidable restriction
`nested_annotations_faithful` (part of `nested_supported`, not of `mvp_env_okb`: annotation caches
read only locals bound inside the term) implies the R2 hypothesis of the
capture certificates (`capture_annotations_faithful_of_syntax`,
`nested_supported_annotations_faithful`).
`NestedRigidExpansion.v` shows positivity reduction stutters on rigid roots
and that `rigid_faithful` (faithful terms without open applications) is
stable under reduction, lift and substitution: the layer for wiring the
capture certificates to the block-free branch. The restriction R3
`nested_rigid_sources` (part of `nested_supported`, not of `mvp_env_okb`: rigid sources over the
block and hereditarily rigid containers) is used only in
`NestedRigidSources.v` (`nested_rigid_invariant`, an instance of the
expansion invariant of `NestedCopyCaptures.v`), and
`NestedRigidCaptures.v` concludes that every copy of a supported block takes
the block-free capture branch (`nested_supported_capture_block_free`).
`NestedStagedTyping.v` derives the staged parameter typing of a checked
compiled block (`nested_staged_binders_typed`) and the base parameter typing
from the source `on_inductive` (`nested_binders_typed_of_on_inductive`).
`NestedMvpCompile.v` is the explicit compiler of route (b) from MVP nested
sources to mutual target blocks; `ModelNestedMvpCorr.v` proves its copy
blocks satisfy the M5 certificate (`mvp_compile_copies_certb`, under the
decidable `mvp_occurrences_okb`), and `NestedMvpTarget.v` proves the
compiled block satisfies the MVP target restriction (`mvp_compile_targetb`,
under the source restriction `mvp_source_okb`), uniform parameters
(`mvp_compile_parameters`) and constructor validity (`mvp_compile_valid`,
under `mvp_fields_okb` and the checked `mvp_copies_validb`).
`FreshNameInvariance.v` (generic) shows that a renaming fixing every declared
name fixes every well-typed term and declaration (`fixed_env_prop`,
`fixed_env_rename_agree`, `fresh_rename_agree`); `NestedMvpTyping.v` holds the
recursivity agreement for blocks with trailing copies
(`rename_rec_agree_arities`). The fragment is further restricted by the
decidable `mvp_order_okb` and `mvp_block_okb`
(Finite, no variance, `ind_npars_rec = #|params|`, no indices). Block-free
fields before the first genuine occurrence (`n : nat`, `l : list nat`) are
ordinary fixed fields of the compiled original, not copy keys
(`mvp_first_occ`, `mvp_occurrence` in `NestedMvpCompile.v`). Since G1,
`mvp_order_okb` no longer requires occurrence/recursive fields to come last:
a non-key field after the first genuine occurrence (resp. a fixed container
field after a recursive one, or the domain of a `forall x : X, C ...`
recursive container field) must be the lift of a term accepted by the
decidable syntax-directed inference `mvp_check` of `NestedMvpInfer.v`
(sound by `mvp_infer_sound`/`mvp_check_sound`) in the parameter context
alone; the compiled field is then typed by weakening, so no typing
strengthening is needed (`mvp_late_okb`, `mvp_copy_orderb`,
`mvp_copy_pi_domsb` in `NestedMvpTarget.v`). Recursive container fields may
be products (`mk_pi`). Key arguments must still be direct block references
(`mvp_args_okb`). Since G3, source constructor fields may be dependent:
`mvp_source_okb` only requires assumptions, and the positional check
`mvp_deps_okb` (`mvp_depsb` in `NestedMvpTarget.v`) lets a fixed field
(block-free, not a copy key) mention earlier fixed fields only, while
occurrence and recursive fields mention no earlier field (e.g.
`node (n : nat) (v : natbox n) (l : list Tree)` is accepted). Keys stay
closed and container/copy fields stay non-dependent; the compiled originals
are only required to be assumptions with `rec_args_ok`
(`nested_mvp_orig_bodyb`), and `block_shape` asks non-dependence only of
the selected bodies. Since G3b, leading recursive fields (before the first
genuine occurrence) may mention earlier fixed fields, e.g. the `T n` of
`node (n : nat) (t : T n)`. G4 phase 1: source blocks may be indexed. The
compiled originals carry the source indices (`mvp_original_indices`),
`block_shape` asks empty indices only of the selected (copy) bodies, and the
semantic side (ST, NewInd) is index-generic under `mvp_indices_okb` and the
extended `mvp_closedb`. The typing side requires `mvp_indexed_okb`
(`NestedMvpTarget.v`): indices are assumptions, constructor indices are
closed and free of source/target names, and every body with indices has no
genuine occurrence in any of its constructors. So
`T : nat -> Type := leaf : T 0 | node n (u : U) (t : T n) : T (S n) with
U := mk : list U -> U` is accepted, but an indexed constructor with a
`list U` field is not. Copy key arguments must name index-free bodies
(`mvp_arg_okb`). G5 phase 1 (`ModelNestedIndexedRealization.v`)
proves the semantic core for indexed containers with dependent fields
(`iblock_fixed_point`, `iblock_realization`); it is not yet connected to
the compiler. G5 phase 2 (`NestedMvpIContainer.v`) adds the decidable
indexed-container checks `mvp_icontainer` / `mvp_iocc` (implied by the old
ones), not yet used by the gate. G5 phase 3: the compiler (`NestedMvpCompile.v`)
splits occurrences into a uniform-prefix key and an index suffix and gives
copies the container's indices (index-free output unchanged). G5 phase 4a
(`NestedMvpILead.v`) adds the decidable restriction `mvp_copy_lead_okb`
(copy indices mention only parameters and leading fields) with
`mvp_inst_check_sound`; not yet in the gate. G5 phase 5: the indexed realization runs over
`realized_env_model`, the indexed copy certificate (`nested_icopy_certb`,
`nested_compiled_iblock_realization`) is proved for compiled copies
(`mvp_compile_icopies_certb`, given the new gate check `mvp_counts_okb`),
and the source transfer of container fields goes through it. G5 phase 4b
(partial): the target check accepts indexed copies (`nested_mvp_itargetb`,
copy selection on `iblock_shape`), `NestedMvpCtxInst.v` transports and joins
`ctx_inst` derivations, `mvp_type_iind` types indexed target inductives, and
the copy arity is typed under the new decidable restriction
`mvp_copy_indices_okb` (container index types checked in the empty context);
copy constructors with indexed recursive fields are typed
(`copy_fields_typed`, `copy_ncc_indices`), and the gate side of phase 6 has
started: `mvp_container_okb` checks `mvp_copy_lead_okb` and
`mvp_copy_indices_okb`, and the new runtime check `mvp_copies_recb`
(compiled copies satisfy `rec_args_ok`) feeds `mvp_compile_itargetb`. G5 stage 2: the gate uses `mvp_iocc`, original
occurrences may carry index arguments (typed in the leading fixed prefix,
`mvp_orig_lead_okb`), and `container_field_transfer` runs on `iblock_shape`
with interpreted index arguments. So indexed containers with uniform
parameters are accepted end to end, e.g. `node (n : nat) (v : vec Tree n)`.
Nonuniform container parameters are deferred (decision (a), see the G5 entry
of `NESTED_MODEL_HANDOFF.md`); container index types may not mention the
parameters. G6 step B1: a key argument may also be a closed, block-free term that
`mvp_check` types against the (closed) parameter type, using only level `lzero`
(`mvp_closed_arg_okb`), e.g. `node (p : pair nat Tree)`.
G6 step (A): a key argument may also be a one-binder lambda
`fun _ : A => I` with `A` closed and `I` an index-free body of the block
(`mvp_lam_arg_okb`), e.g. `node (b : pfbox (fun _ => Tree))`. A container field
`Π ȳ. P y` then β-reduces in the copy (`mvp_beta`), which needs the redex
argument to be Π-bound and the container to be index-free
(`mvp_beta_key_okb`). Uses of `P` at earlier fields (`pbox`) or at closed
arguments are still refused. G6 background: a field-by-field probe
of the PCUIC typing block shows that no rejected field is blocked by lambda key
arguments alone (open key arguments, δ-unfolding of `lift_typing`, closed key
arguments and parameter-mentioning index types are also needed); see the G6
entry of `NESTED_MODEL_HANDOFF.md`. G6b (open key arguments, i.e. keys that
mention earlier fields such as `ctx_inst .. Γ args`) is done under the S1
"value translation" design (handoff, G6b entry). The test target `ctxbox (P :
nat -> Type) (n : nat) := mk : P n -> ctxbox P n` with `node (n : nat) (h :
ctxbox (fun k => Tree) n)` is accepted end to end (`ctxtree_env_ok` in
`ModelNestedEnvTests.v`).
The compiler abstracts a key over the bare earlier fields it mentions
(`mvp_occ_captures`, `mvp_abstract`, `mvp_key_caps`), the copies get the
captured fields as leading fixed fields (`nbv_captures`) and the originals pass
them as index arguments; `mvp_caps_okb` (in `mvp_copies_validb`) checks that
every occurrence of a key agrees on the capture telescope, and `mvp_occ_depsb`
lets key arguments mention earlier fixed fields.
The gate has two modes for a nested block (`mvp_env_okb` in
`ModelNestedEnv.v`: `plain_blockb || mvp_nested_okb || mvp_nested_cap_okb`):
- closed mode `mvp_nested_okb`, unchanged (copy check `mvp_copy_okb`, which
  rejects captured variables); the block is interpreted by `nested_step` as
  before;
- capture mode `mvp_nested_cap_okb`: the same checks with `mvp_copy_okb`
  replaced by the capture-aware `mvp_copy_capb`, plus `tau_block_okb` on the
  compiled target. The block is interpreted by `nested_tau_step`: the source
  inductive `mkInd kn i` denotes the image of the compiled family under the
  capture-stripping translation τ. `genv_checked` selects the interpretation
  (by `mvp_copy_okb`), and `nested_env_model` / `checked_model` and the final
  theorems of `NestedEnvConsistency.v` are stated for it, with unchanged
  statements.
Capture mode only adds blocks (`mvp_nested_okb_of_cap`); its restrictions are
decidable and apply to capturing blocks only:
- `mvp_copy_capb` (`NestedMvpTarget.v`): the key argument forms of
  `mvp_args_capb` (now including a captured earlier fixed field), captured
  field types are closed (`mvp_caps_closedb`), the capture sort is
  propositional, `Set` or the sort of the container body
  (`mvp_cap_sorts_okb`: a captured field becomes a field of every constructor
  of the copy, so its sort must fit the copy's sort);
- `tau_block_okb` (`ModelNestedTauCorr.v`): no function field into the block
  in the compiled target (`tau_nopib`, the first version of the totality of
  τ), and no field type or constructor index of the compiled target mentions
  an earlier recursive field or the target name outside a canonical recursive
  head (`tau_fields_okb`).
The proof: `NestedMvpCtorTyping.v` and `NestedMvpBodyCheck.v` type the compiled
target of a block with captures (`mvp_compiled_target_environment` on
`mvp_copy_capb`). `ModelNestedTau.v` is the generic core of the translation:
`tau_rel` (least relation on body, index values, compiled value, translated
value), `tau_functional`, `tau_injective` (on each fibre, when the index
values determine the capture fields), `tau_total` (under `tau_nopib`),
`tau_identity` / `tau_img_identity` (without captures the translation is the
identity) and the image family `tau_img` with `tau_img_spec`.
`ModelNestedTauCopy.v` gives the two generic readings through the translation:
`tau_copy_realization` (the image of a copy with leading capture fields, at
the capture values, is the container family at the key-argument values, from
a field-wise correspondence `tblocks_corr`) and `tau_source_realization` (the
image of a compiled original is `ind_sem` of the source body in the source
interpretation, from `sctors_corr`). `ModelNestedTauGenv.v` defines
`nested_tau_step`, `ModelNestedTauCorr.v` the decidable copy certificate
`tau_icopies_certb` and its soundness, `ModelNestedTauSource.v` the original
side, `ModelNestedTauNewInd.v` the full `new_ind_model` of the source block
(`tau_new_ind_model`, `tau_env_model_cons`), `ModelNestedTauCert.v` that the
output of `mvp_compile` satisfies the certificate
(`tau_compile_icopies_certb`; no translation validation at the gate), and
`ModelNestedEnv.v` discharges every remaining hypothesis from the gate and the
typing of the block (`nested_tau_cons_checked`; in particular the index types
of the source do not mention the block, `mvp_indices_nooc_typed`).

Status toward the native PCUIC `typing` block (design pass of 2026-11-10;
details, per-field table and the design of each milestone are in the "G7
design pass" entry of `NESTED_MODEL_HANDOFF.md`; milestone G7a is done, see
below). The block has
2 parameters, 4 indices and 18 constructors; 15 constructors have a refused
field, 24 refused fields in 10 classes. Every refused field names the block
*at indices* inside a key (`typing cf gc Σ Γ0 t T` under a lambda), in a
constructor of an *indexed* body that goes on after the occurrence. So every
one of them needs the open second phase of indexed sources: (B8) an indexed
source body with a genuine occurrence, with later fields and result indices
that mention the leading fields, and (B9) key arguments naming the block at
indices. Lambda keys with captures under binders (B1) unlock no field alone
and cannot be exercised on a typing-like shape before B9. The chosen order
is G7a (B8; target `node (n : nat) (u : list U) (t : T n) : T (S n)`, refused
until then by `mvp_late_okb`, `mvp_deps_okb` and `mvp_indexed_okb`), G7b (B9,
`list (T n)`), G7c (multi-binder lambda keys with the block at indices,
β-fields applied to container fields or parameters), G7d (richer index
telescopes and `tApp` in `mvp_infer`: first 3 fields, `ctx_inst`), G7e (βδι
normalisation and inner-container chains: 20 fields), G7f (let-in fields, bare
block parameters as key arguments: 22 fields). `case_branch_typing` (through
`All2i`, whose counter is a nonuniform parameter) and `convSpec0` need
nonuniform container parameters. By a user decision of 2026-11-10 nonuniform
container DATA parameters (`All2i`'s counter, `convSpec0`'s context) are
allowed, read as an index of the copy, while nonuniform predicate/type
parameters stay forbidden; this is scheduled after G7f as G7g (reaching
`type_Case`), followed by G7h for containers that are themselves nested
inductives (`convSpec0`, needed by `type_Conv`). Neither is implemented yet,
so today the ceiling is 22 of 24 fields, 16 of 18 constructors. The quoted `typing_block` carries placeholder annotations on
applications, so a faithfully annotated block is also needed before the typing
layer can run on it (not before G7d).

G7a is done (2026-11-10): an indexed source body may contain a genuine nested
occurrence, and the fields after it and the result indices may mention the
leading fields (those before the first occurrence). The mixed block above
(`idx_mixed_block`, formerly the rejected `idx_bad_block`) is accepted by the
closed gate, the capture gate and `mvp_env_okb`. Only three checks changed,
each as `old || new` with a lemma that the old check implies the new one
(`mvp_late_okb_of_old`, `mvp_indexed_okb_of_old`, `mvp_deps_okb_of_old`); the
compiler and the semantic layer are unchanged, the typing layer changed in
`NestedMvpCtorTyping.v` only. First-version restrictions: the later fields and
result indices see the leading fields only (not fields declared after the
first occurrence), and must be in the `mvp_infer` fragment (no application);
both are pinned by rejected tests (`idx_late_dep_*`, `idx_late_app_*`,
`idx_res_late_*`, `idx_res_app_*`). No field of the `typing` block is unlocked
yet (each also needs B9). Next is G7b.

G7b-1, the first stage of G7b (B9), is done (2026-11-10): a key argument of a
container occurrence may name the block at an indexed body, at the bare
parameters followed by closed index arguments
(`node (l : list (T 0)) : T 1`, `kidx_closed_block`), in the closed mode and
in the capture mode, also together with the G7a shape (`kidx_mixed_block`).
No compiler change: the checks `mvp_arg_okb` and `mvp_arg_capb` gain the
disjunct `mvp_idirect_arg_mb` (the old checks imply the new ones:
`mvp_arg_okb_of_old`, `mvp_arg_capb_of_old`), and the typing layer and both
semantic modes gain the matching case. First-version restrictions, pinned by
rejected tests (`kidx_cap_*`, `kidx_app_*`, `kidx_illtyped_*`, `kidx_lam_*`):
the index arguments are closed, universe-free and in the `mvp_infer` fragment,
the index telescope of the named body is closed, and lambda key arguments
still name index-free bodies only. G7b-2, the second stage, is done too (2026-11-10): in
the capture mode the index arguments of a direct key argument may mention
earlier fixed fields (`node (n : nat) (l : list (T n)) : T (S n)`,
`kidx_cap_block`, compiled to the copy `list_T : nat -> Type` with `n` as a
capture). The compiler now captures every earlier field that occurs free in a
key argument (`mvp_occ_captures`; `mvp_deps_okb_captures_old` shows the capture
lists, hence the compiled targets, of blocks accepted before are unchanged).
The dependency check has two strengths: the closed gate keeps the strict
`mvp_deps_okb`, the capture gate uses the weaker `mvp_deps_capb`. Restrictions
pinned by rejected tests (`kidx_cap_nonfixed_*`, `kidx_cap_app_*`,
`kidx_cap_illtyped_*`, `kidx_cap_lam_*`): the mentioned fields are fixed
fields, the key argument is a direct one whose index arguments are
universe-free and in the `mvp_infer` fragment, and lambda key arguments over
captures were not supported at that stage. G7c-1 is done (2026-11-10): in the
capture mode a single-binder lambda key argument may name the block at index
arguments over the captures and the lambda binder
(`node (n : nat) (h : ctxbox (fun k => T k) n) : T (S n)`, also
`fun k => T 0`, `fun _ => T n`, `fun k => T (S k)`; blocks `kidx_clam_*`,
compiled to the copy `ctxbox_T : nat -> Type` with `n` as a capture). There is
no compiler change: the new disjunct `mvp_clam_arg_mb` of `mvp_arg_capb` checks
the lambda, and the β-field check of the capture gate gains an alternative
(`mvp_beta_clamb`) that recognises the head of the redex as a lifted key
argument, so that the indexed reduct is typed by substitution from the key
argument (`copy_beta_clam_typed`) instead of being rechecked. The closed gate is
unchanged. Restrictions pinned by rejected tests (`kidx_clam_app_*`,
`kidx_clam_illtyped_*`, `kidx_clam_pi_*`, `kidx_clam_redex_*`,
`kidx_lam_*`, `kidx_cap_lam_*`): one binder of closed type, index arguments
universe-free and in the `mvp_infer` fragment, redex argument a capture (a
Π-bound one is refused as a function field into the block). G7c-2a is done
(2026-11-10): in the capture mode the β-redex argument may also be an earlier
field of the container constructor
(`pbox (P : nat -> Type) := pb (n : nat) (p : P n)` used as
`node (b : pbox (fun _ => Tree))`, also `pbox (fun k => T k)` and
`pbox (fun _ => T n)` over an indexed block; tests `pbox_lam_*`,
`kidx_pbox_*`, `pbox2_lam_*`). The β-field check carries the list of the
key-specialised types of the earlier fixed, non-β fields of the container
constructor (`mvp_beta_fdom`, accumulator of `mvp_beta_fieldsb`; `None` in the
closed gate, which is unchanged), and the capture-mode correspondence of
container fields (`tfield_link`) carries the membership of fixed field values.
Restrictions pinned by rejected tests (`pboxd_lam_*`, `pboxr_lam_*`,
`pboxb_lam_*`): the earlier field is fixed, not a β-field, and its type is
syntactically the closed domain of the lambda. G7c-2b is done (2026-11-10):
in the capture mode a lambda key may be an argument of an indexed container
(`pall (P : nat -> Type) : nat -> Type` with
`pallS (n : nat) (p : P n) (r : pall P n) : pall P (S n)`, tests `pall_lam_*`,
`kidx_pall_*`), provided the indices of recursive fields and of the result
mention only fields before the first β-field (`mvp_blead_okb`; rejected pins
`pallbad_lam_*`, `pallres_lam_*`); the closed gate is unchanged. G7c-3 is
done (2026-11-10): in the capture mode a container parameter of type
`A1 -> .. -> An -> Type` may be instantiated with a lambda telescope
`fun x1 .. xn => T idx` over the block (tests `p2fbox_lam_*`, and the
`ctx_inst` shape `c3box_lam_*` with a 3-binder key over a captured index);
the copy field `(fun x1 .. xn => T idx) a1 .. an` is reduced by one
simultaneous substitution (`mvp_beta` over application spines). First-version
restrictions, pinned by rejected tests: the telescope is non-dependent with
closed checked domains (`pdbox_lam_*`), sort annotations are compared
syntactically (`p2box_lam_*`, hand-annotated with `Sort.type1`), a function
field into the block stays refused (`pf2fbox_lam_*`, `mrfbox_*`), and the
closed gate stays single-redex and has no multi-binder keys (`mrbox_rejected`,
`c3box_lam_rejected`). Invariance on previously accepted blocks is proved by
the `..1` lemmas (`mvp_fields_okb1_spec`, `mvp_beta_or_valid1`,
`mvp_beta_fieldsb_eq1`, `mvp_beta_fieldsb_closed1`); see "G7c-3 DONE" in
`NESTED_MODEL_HANDOFF.md`. On the PCUIC typing block this is the first stage
where fields unlock: the `ctx_inst` fields of `type_Ind`, `type_Construct`,
`type_Proj` and the `primitive_typing_hyps` field of `type_Prim` are now
recognised; the block itself is still rejected (the copies of these two keys
need the index telescopes of G7d).

G7d-0 is done (2026-11-10): `NestedMvpReannot.v` is an untrusted, total
re-annotation pass (`mvp_reannot_tm`, `mvp_reannot_block`, `mvp_reannot_env`)
that recomputes the sort and type annotations of `tProd`/`tLambda`/`tApp`/
`tLetIn` nodes, `decl_sort` and `ind_type_sort` from the components. It is a
preprocessing step outside the gate and outside every final statement; the
gate re-checks everything. `annot_erase` forgets exactly the slots the pass
may write, and `mvp_reannot_block_erase`/`mvp_reannot_env_erase` prove that
the pass changes nothing else. On the PCUIC typing block
(`NestedMvpReannotTests.v`) the placeholder annotations written by the native
translation go from 734 inconsistent slots to 2, and every sort check that
failed on placeholders now holds; the capture sort check, which held
vacuously on `Type0` placeholders, now fails on the real sorts (blocker B13
in the handoff). Never read back the re-annotated environment with
`Eval vm_compute` (minutes, tens of gigabytes); compute booleans on it.

G7d-1 is done (2026-11-10): `mvp_infer_app` (inference with a `tApp` case)
and `mvp_poly_inst` (constraint-free polymorphic instances) exist with
soundness, and the capture gate reads the result indices of a block with
them (`mvp_indexed_capb`); the closed gate is unchanged. Measured on the
re-annotated typing block this unlocks one constructor only: the real
obstacle is the implicit cumulativity of the quoted source (blocker B14 in
the handoff), which needs a decision.

G7d-2 is done (2026-11-10): the copy-side lead and index-context checks and
the source-side order checks (late fields, index arguments of original
occurrences) exist in two forms selected by a boolean; the closed gate keeps
the old form definitionally, the capture gate and the soundness proofs use
the form with applications and constraint-free polymorphic instances. New
accepted capture-mode shapes: a container indexed over a polymorphic
inductive with applied index arguments (`pvtree_*`), a late recursive field
with an applied index. On the re-annotated typing block the gate still
fails; the remaining obstacles (B3, B6, B13, B14, U1) are listed in the
handoff's G7e design pass, which is stopped for a decision.

G7e-1 is done (2026-11-10, decision E3): key telescopes, lambda domains and
capture types of capture-mode copies may mention declared monomorphic
universe levels. The universe-free test is kept as the first alternative;
the second is a declared-levels test against the non-variable levels of the
source block and of the container (computed from declarations, so the gate
and the final theorems keep their statements). New accepted shape:
`ubox (P : Type@{u} -> Type@{u+1})` with the key `fun _ : Type@{u} => Tree`
(`ue3_*` tests); the same shape over `Prop` stays rejected. On the
re-annotated typing block the key-argument check of `ctx_inst` now passes.

G7e-2 is done (2026-11-10, decision E4): a capture may live at a sort that
is not the sort of the container. The capture sort test is no longer a gate
condition; it is the compiler's switch. When it passes, the compiled target
is literally the previous one (`mvp_compile_ref_eq`,
`mvp_compile_g7e1_unchanged`); otherwise the copy is compiled at the `sup`
of the container sort and the capture sorts, and the sort annotations naming
it follow. Every inequality needed comes from `sup` and from the source's
own `check_ind_sorts`; nothing is decided against the constraint graph.
New accepted shape: `e4_lifted_accepted` (`sbox`/`stree_in` tests).

Item 6 of the G7e design is done (2026-11-10, scoped version): the index
context of a container may mention the container's parameters, provided the
context instantiated at the key is closed and well formed in the empty
context (`mvp_copy_indices_keyb`, the old body-level check being the first
alternative). The original-side index check of the capture gate carries the
key (`mvp_order_capb`); the previous capture gate is kept as
`mvp_nested_cap_g7e2_okb` and implies the new one. The compiler is not
edited. New accepted shapes: an `All`-like container at a closed type
(`allv_*`, `cvec_closed_*` tests). Restriction: after instantiation no index
type may mention a block parameter, a capture or the block
(`cvec_cap_rejected`, `item6_key_restriction`).

Status after item 6: on the re-annotated typing block the remaining failures
are implicit cumulativity (B14, decision E2 pending) and βδι normalisation
(E1, decided: untrusted normaliser producing traces that the gate checks);
the per-conjunct table is in the handoff and item 6 does not move it.

The E1 design is written in the handoff ("E1 design"): conversion
certificates checked by structural recursion on a trace, in two tiers
(checks up to conversion; compiling a normalised view), with one open
sub-decision (E5: how externally produced certificates reach the gate).
E2 is decided by the user (the `tUp`s come from an elaborator following the
direct Template checker); it is recorded in the handoff and not implemented.

The smallest instance of that design is implemented (`NestedMvpConv.v`):
head-δ conversion certificates (`mvp_cstep`, checker `mvp_conv_trb`, sound
for typed conversion at a sort) used at one comparison site, the result
indices of the block's own constructors (`mvp_res_inst_cvb` in
`mvp_indexed_capb`, capture mode). A result index of type `natalias`, with
`natalias : Type0 := nat`, is accepted where the family is indexed by `nat`.
The trace comes from an untrusted generator that is structural on the
declaration list (no fuel); only the checker is trusted. The check is
`old || new` per comparison, the previous gate is kept literally as
`mvp_nested_cap_i6_okb` with a lemma into the present gate, and the compiler
is unchanged. Restrictions: head position only, the constant's declared
type must be literally the comparison sort, no β/ι. The real typing block
does not move (its result-index failures are inference failures of the
index term, not abbreviation mismatches).

E1 step 1: the conversion oracle is also consulted at the comparison sites
inside the inference (`mvp_infer_cv`: argument and function type of an
application, arguments of inductive and constructor nodes, each at the sort
recorded in the syntax), so `T (S n)` with `n : natalias` is accepted. The
old inference result is preserved (`mvp_infer_cv_of_app`), the previous gate
is `mvp_nested_cap_e1a_okb` with a lemma into the present one, and the
oracle of the gate is the single definition `mvp_gate_cv` (every check is
stated over an arbitrary oracle and is monotone in it).

E1 step 2: traces have congruence steps under inductive and application
nodes (`cs_ind`, `cs_app`), checked by `mvp_conv_trb` and sound by
`conv_Ind` / `conv_App`; the gate oracle is `mvp_cv_cong` (head unfolding or
a generated congruence trace). `list natalias` is accepted where `list nat`
is expected, and an abbreviation of `list nat` where `list natalias` is.
The previous gate is `mvp_nested_cap_e1b_okb`.

E1 step 3: the remaining telescope checks of capture mode are up to
conversion as well (`NestedMvpCvLead.v`): the index arguments inside a
container (`mvp_copy_lead_cvb`), the index context of a container
(`mvp_copy_indices_cvb`, old check or the conversion-aware
`mvp_ctx_check_cv`) and the index arguments of an occurrence of an indexed
container in the block (`mvp_orig_inst_cvb` in `mvp_order_capb`). The copy
side uses the oracle `mvp_copy_cv` (same trace checker over the earlier
declarations). `node (n : natalias) (v : vec Tree n)` is accepted, as is a
container whose own indices are stated with an abbreviation. The previous
gate is `mvp_nested_cap_e1c_okb`; the closed gate is unchanged. On the real
typing block these checks still fail first on a missing universe lift
(`tUp`), which is E2.

E2 stage 1 (design: `design/E2_TUP_DESIGN.md`): universe lifts are explicit
terms `tUp s s' A`, and the capture gate now has a case for them. The gate
takes two untrusted inputs, grouped in the class `mvp_orc`
(`NestedMvpInfer.v`): a lift oracle `mvp_upb : sort -> sort -> bool` and an
external table of conversion traces `mvp_tbl`. The inference
(`mvp_infer_app`, `mvp_infer_cv`) types `tUp s s' A` at `tSort s'` when `A`
is inferred at `tSort s` and the oracle accepts the pair; soundness asks
only that the oracle implies `leq_sort` on the global constraints
(`mvp_up_sound`). The existing gate `mvp_env_okb` and the existing final
theorems are unchanged: they are the gate at the inputs that refuse every
lift (`mvp_orc_none`). Beside them, `mvp_env_okb_x` (any inputs) and
`mvp_env_okb_u Σ pairs tbl` (lifts decided by `leq0_universe_check` on the
constraints of `Σ`, once per candidate pair) accept everything the old gate
accepts, and `checked_*_x` / `checked_*_u` in `NestedEnvConsistency.v` are
the corresponding final theorems. Accepted so far with a lift: a lifted
type as index argument of a constructor result, and (stage 1b) a closed key
argument containing lifts, as in `pair (tUp Set Type1 nat) Tree`, checked by
the closed inference extended with the lift case (`mvp_check_up`); and
(stage 2) an argument whose type equals the expected type once the outer
lifts of both are stripped (`mvp_cv_lift`, by `type_Raise` / `type_Lower`),
at the positions the gate compares up to conversion; and (stage 3) a lambda
key whose body is the block under outer lifts, as in
`box (fun n => tUp Set Type1 U)`: the copy of the container at that key is
taken at the bare occurrence, the lifted field of the container becomes a
field of the copy at the sort of the block member, and the oracle must
accept each lift (`mvp_clamn_mb`, `mvp_beta_src`, `mvp_up_chain`). The
previous recogniser and compiler are kept (`mvp_iocc_s2`,
`mvp_compile_s2`) and `mvp_k1_invariance` proves that a block accepted
before has the same keys and the same compiled target.

E2 stage 4 is done (2026-11-10): `NestedMvpElab.v` is the untrusted
elaborator that inserts these lifts in a block translated from Rocq
(`mvp_elab_tm`, `mvp_elab_block`, `mvp_elab_env`). It is the re-annotation
pass with a coercion step at the positions where an expected type is known
(application arguments, arguments of `tInd`/`tConstruct` nodes, constructor
result indices): `tUp b a t` when a `tSort b` is used at `tSort a`, never
from a sort to itself. It is total, structural, outside the gate and outside
every final statement. `mvp_pin_erase` forgets the annotation slots and the
lifts, and `mvp_elab_block_pin`/`mvp_elab_env_pin` prove that the pass
changes nothing else (`mvp_pin_blockb` is the boolean form used by the
tests); `mvp_block_ups` collects the lifts of a block, the candidate pairs
of `mvp_env_okb_u`. `NestedMvpElabTests.v`: the hand-built blocks of the
previous stages written without their lifts are refused, and their
elaborations are accepted; on the PCUIC typing block the pass inserts 517
lifts (36 distinct pairs) and 2515 in its environment, is idempotent and
pinned. The typing block itself is still rejected. The classified table of
every false gate line on the elaborated block is in "E2 measurement on the
real block elaborated by `NestedMvpElab.v`" of `NESTED_MODEL_HANDOFF.md`:
of 28 false field-level lines, 20 are field shapes unsupported before E2
(`All_local_env`/`All` with an applied key, beta-redex fields, the fields
of `type_Case`, `convSpec0`), and the others need conversion steps the gate
does not have (delta of a constant declared at another sort, lifts at the
argument positions of an inductive), a lambda case in the conversion-aware
inference, a head normalisation in the elaborator, or cumulativity for
inductive types. Lifts under a binder (function-typed arguments) are not
supported and turned out not to be needed by any of these lines. Container
universe instances that differ (`list@{s} X` against `list@{u} (tUp ..)`)
need cumulativity for inductive types, which is separate work and is not
part of this development.

Gate gaps after E2, step 1a (2026-11-10): the conversion-aware inference
`mvp_infer_cv` has a lambda case (domain and codomain at their annotated
sorts, body at the codomain, sound by `type_Lambda`), and the conversion
oracle has a comparison insensitive to binder names (`mvp_alpha_eqb`,
`mvp_cv_alpha`: products and lambdas with equal sorts and relevance, sound
by `alpha_convSpec0_closed`). Both are guarded by a mode flag `mvp_extb` of
the external inputs, off in `mvp_orc_none`, so `mvp_env_okb` is unchanged
and only `mvp_env_okb_x` / `mvp_env_okb_u` accept more. On the PCUIC typing
block the ten gate conjuncts are unchanged; the copy leads of
`prim_int_hyps`, `prim_float_hyps`, `prim_string_hyps` now fail one step
later, on a beta-redex in a telescope entry (see RESUME HERE in
`NESTED_MODEL_HANDOFF.md`).

Gate gaps after E2, step 1a2 (2026-11-10): the conversion oracle has one
beta step (`mvp_cv_beta`: the expected type is a beta-redex whose reduct is
the inferred type; sound by `conv_beta`), guarded by the same mode flag.
On the PCUIC typing block the ten gate conjuncts are unchanged. The
measurement found that the elaborator leaves the bodies of constants
unelaborated, which is what now blocks the copy leads that need an
unfolding (`context`, `prim_val`); see RESUME HERE in
`NESTED_MODEL_HANDOFF.md`.

Gate gaps after E2, step 1b (2026-11-10): a block parameter variable is
accepted as key argument (`mvp_par_arg_okb`: the variable is a block
parameter whose declared type is syntactically the closed type of the
container parameter), guarded by the same mode flag. On the PCUIC typing
block the key arguments of both keys now pass (`primitive_typing_hyps`
passes the block parameter `H`); the ten gate conjuncts are unchanged. See
RESUME HERE in `NESTED_MODEL_HANDOFF.md`.

Gate gaps after E2, step 2a (2026-11-10): the untrusted elaborator has a
variant `mvp_elab_env_b` that also elaborates the bodies of constants
(`mvp_elab_env` is kept), with the same pin facts. Over that environment
the copy leads of `ctx_inst_nil`, `ctx_inst_ass`, `ctx_inst_def` of the
PCUIC typing block pass; the ten gate conjuncts are unchanged. The copy
leads of `prim_*_hyps` need three more conversion steps (see RESUME HERE
in `NESTED_MODEL_HANDOFF.md`).

Gate gaps after E2, step 1c, index side (2026-11-10): the lead check of an
indexed β key (`mvp_beta_idx_okb`) accepts, in capture mode and with the
flag `mvp_extb` on, a lead that agrees only up to the trace-checked
conversion (`mvp_blead_cvb`); the previous text is `mvp_beta_idx_okb_e2`.
On the real block the index side of the key `ctx_inst` is now true; its β
key still fails on a closed constant used as domain annotation (next
step). Ten conjuncts unchanged.

Gate gaps after E2, step 1c (c1) (2026-11-10): the domain annotation of a
β-field redex may be a closed constant (`mvp_wfc`, capture mode, flag
`mvp_extb` on; previous text `mvp_beta_fieldb_e2`). On the real block the
key `ctx_inst` now passes its whole container check
(`mvp_container_capb_at`); the key `primitive_typing_hyps` does not (copy
leads of the scalar primitives, stacked lifts and open redex arguments of
`prim_array_hyps`). Ten conjuncts unchanged.

Gate gaps after E2, step 2b (2026-11-10): the conversion oracle has a sixth
disjunct `mvp_cv_xcv`, read only with the flag `mvp_extb` on: a trace-free
structural comparison `mvp_xcv` (one δβ step at the head of the expected
type, congruence under an inductive at the same universe instance and under
a lambda, the stacked lift `tUp s s'' A` against `tUp s' s'' (tUp s s' A)`),
sound by `mvp_xcv_sound`; previous oracle `mvp_cv_ext_s4`. On the real block
the copy leads of `prim_int/float/string/array_hyps` are now true, so all
seven copy leads are; the key `primitive_typing_hyps` fails only at the β
key of `prim_array_hyps` fields 2, 3 (open redex arguments, not started).
Ten conjuncts unchanged.

Gate gaps after E2, item 3 (2026-11-10): the first shape gap (the
`lift_typing` premises: 8 `All_local_env` fields, 4 β-redex fields) is
measured and designed in the handoff, NOT coded: the block is reached only
through constants (`lift_typing0`, `lift_sorting`, `option_default`), so a
δβι normalization of fields is needed, and where it lives is a decision
(untrusted elaborator, the modelled block then has unfolded premises; or
the gate, with membership of open block-free terms on the semantic side).

Gate gaps after E2, item 3, decision and step 0 (2026-11-10): the decision
is the gate (N-B): the untrusted elaborator only inserts lifts, any change
of the declared block up to conversion is done in the gate and justified
semantically. A scratch measurement shows that normalization alone accepts
none of the 20 refused fields of the PCUIC typing block: behind it sit a
lift around a container occurrence, key arguments and key lambda bodies
that are container occurrences (copies of copies), and, for the 8
`All_local_env` fields and 2 `type_Case` fields, an opaque key whose body
is stuck on a bound variable. All 20 fields are positive for the upstream
lazy closure up to let-ins. The design of the normalizing gate arm (typed
conversion with boundary per certified step, a normalized block run through
the existing capture step, transport of the model to the declared block) is
in the handoff; no code yet. Ten conjuncts unchanged.

Gate gaps after E2, item 3, N-B part (i) first stage (2026-11-10):
`NestedMvpNorm.v` has reduction certificates (beta, delta, iota, zeta and
congruences), replayed without fuel, proved to give a typed conversion from
the typing of the term alone; `ModelNestedNorm.v` reads it in a realized
model (equal denotations, membership). Not wired to the gate. On the PCUIC
typing block 11 of the 20 refused fields normalize completely with certified
steps; the other 8 that need it stop on elaboration defects of the quoted
data (a constructor node at an unlifted container parameter, a missing
eta-expanded lift). Ten conjuncts unchanged.

Gate gaps after E2, item 3, run 6 stage A (2026-11-10): documentation only.
Rulings recorded (the constructor-side instance mismatch is class (c), out
of scope; the lift of a function-typed key is undecided). Probe on the real
block: the copy fields of `All_local_env` at the real key are refused first
on that undecided beta step, then (forcing it in scratch) on the class (c)
iota step, so the 8 `All_local_env` fields are behind both rulings whatever
the gate does. Design notes for the opaque key (normalize, compile one
level, iterate along a certificate tree) and for the normalizing gate arm
are in the handoff. Progress is now measured on a synthetic environment.
Ten conjuncts unchanged.

Gate gaps after E2, item 3, run 6 stage B (2026-11-10): `theories/Nested/ModelNestedNormBlock.v` (leaf, not wired
to the gate) proves the block-level semantic transport of option N-B: a realized model of
`(kn, md') :: rest` is one of `(kn, md) :: rest` when `md'` differs from `md` only in constructor argument
types that denote the same sets (`nb_env_model_cons`, `nb_env_model_cons_tele`). Restrictions: monomorphic,
universe-closed, no projections, changed fields are not recursive arguments. See the handoff, "Item 3, run 6
stage B DONE".

Gate gaps after E2, item 3, run 7 stage A (2026-11-10): the normalizing gate exists. New gate
`mvp_env_okb_n ncs` (and `mvp_env_okb_nu` at the memo oracle) = the alternatives of `mvp_env_okb_x`, or: the
block, with its constructor argument types replaced by the reducts of replayed certificates (`ncs`, untrusted),
passes the cap gate. New theorems `checked_model_n`, `checked_{sprop_consistency,prop_consistency,
empty_inductive}_n` and `_nu`; the existing gates, interpretations and statements are untouched
(`mvp_env_okb_x -> mvp_env_okb_n`, `genv_checked_n = genv_checked` on environments the old gate accepts). The
model of the declared block is obtained from the model of the normalized one by semantic transport; the
normalized block is well formed at a trivial positivity criterion (ruling 5). M0 passes: a block
`ListTree := lnode : wrap ListTree -> ListTree` with `wrap := fun X => list X` is accepted with the certificate
"unfold, then beta" and refused by every earlier gate. See the handoff, "Item 3, run 7 stage A DONE".

Gate gaps after E2, item 3, run 7 stage B (2026-11-10): no code change. Measured on synthetic blocks that
(K) (`list (list T)`) and (L) (`pbox (fun _ => list T)`) are both refused at the field recogniser
`mvp_fields_okb` only, and surveyed the τ files for step 4 of the (G) iteration (the transfer generic in how the
target model is obtained): the plain interpretation `block_step` of the target enters through five section
`Let`s and four unfolding lemmas; open point, `wf` of the target is asked at the production criterion. M1, M2,
M3 all need that iteration and are not reached. Full chain and tool tests run once: all green except the known
last check of `tools/test-nested-positivity.py`. See `NESTED_MODEL_HANDOFF.md`, "run 7 stage B".

Gate gaps after E2, item 3, run 7 stage C (2026-11-10): internal refactor, no gate change. The τ transfer
(`tau_env_model_cons` and the sections below it) no longer asks the compiled target environment to be well
formed: it uses any well-formed environment with the same universes (the tail `rest`). This removes the open
point of stage B for the (G) iteration. See `NESTED_MODEL_HANDOFF.md`, "run 7 stage C".

Gate gaps after E2, item 3, run 7 stage D (2026-11-10): additive only. `ModelNestedTauGenv.v` gains the
readings over an arbitrary interpretation of the target (`nested_tau_step_at`, `tau_target_genv_at`,
`genv_target_of`); the τ sections are not switched to them yet (recipe in the handoff, "run 7 stage D").

Gate gaps after E2, item 3, run 8 stage A (2026-11-10): internal refactor, no gate change. The τ transfer
(`tau_env_model_cons` and the sections `Central`, `CopyCert`, `KeyFit`, `TContainer`, `NewInd`) is now generic
in the interpretation `gt` of the compiled target (step 4 of the (G) design). Measured: the iteration "compile
one level, gate the compiled target as a source block" is blocked, because the per-level transfer requires a
plain compiled target (`tau_block_okb` is false on the intermediate target of `list (list T)`); copies of
copies (`list (list T)`, `pbox (fun _ => list T)`, M1 to M3) are still refused. A design decision is pending
(options O1 to O4 in `NESTED_MODEL_HANDOFF.md`, "run 8 stage A").

Gate gaps after E2, item 3, run 8 stage B (2026-11-10): no code change. Measured on the real `typing` block:
the normalizing pass refuses it with any certificate table, because of the two block-free let-in fields of
`type_Case` (the pass refuses every let-in constructor argument); the ten gate conjuncts are unchanged. See
`NESTED_MODEL_HANDOFF.md`, "run 8 stage B".

Gate gaps after E2, item 3, run 9 stage 0 (2026-11-10): no code change. Option O2 chosen for copies of copies
(a key argument that is a container occurrence is compiled to a reference to an earlier copy; keys ordered
inner first; one tau; plain final target). Design and staging in `NESTED_MODEL_HANDOFF.md`, "run 9 stage 0".

Gate gaps after E2, item 3, run 9 stage 1 (2026-11-10): flat multi-level compile in. `mvp_iocc` recognises a
container occurrence as key argument (`mvp_inner_occ`, depth 2, capture-free, index-free); `mvp_keys` lists
inner keys first; `T := node : list (list T) -> T` compiles to the target of the hand un-nested mutual block
(test `r9_K_target_hand`). Previous recogniser and compiler frozen as `mvp_iocc_r9`, `mvp_compile_r9`
(`mvp_compile_eq_r9`). The gate still refuses that block, only at `mvp_copy_capb` (test `r9_K_refused_stage1`);
accepting it is stage 2. Handoff: "run 9 stage 1 DONE".

Gate gaps after E2, item 3, run 9 stage 2 (2026-11-11): `T := node : list (list T) -> T` is ACCEPTED by the
gate (`mvp_nested_cap_okb`, `mvp_env_okb_x`, `mvp_env_okb_n`; tests `r9_K_accepted`, `r9_K_shared`), through one
new key-argument class `mvp_copyref_arg_mb` (reference to an earlier capture-free, index-free copy); previous
check frozen as `mvp_arg_r9_capb` / `mvp_args_r9_capb`. Still refused: depth 3, `list (pbox (fun _ => T))`,
`pbox (fun _ => list T)` (`r9_refused_neighbours`). Handoff: "run 9 stage 2 DONE".

Gate gaps after E2, item 3, run 9 stage 3 (2026-11-11): `T := lnode : pbox (fun _ : nat => list T) -> T` (ML1) is
ACCEPTED by the capture-mode gates (`r9_ML1_accepted`), with the target of the hand un-nested block: a key
argument may be one lambda over a capture-free inner occurrence (`mvp_lam_inner_occ`), its key holds the lambda
over the reference to the copy (`mvp_lamcopyref_arg_mb`), and the beta-reduced field of the copy may end in a
copy reference (`mvp_beta_copyb`). Still refused (`r9_ML1_refused`, `r9_refused_neighbours`): three levels,
`list (pbox (fun _ => list T))` (ML2), `list (list (list T))`, `pbox (fun _ => list (list T))`; they need the
enumeration of keys redesigned (options D1, D2, D3 in the handoff). Handoff: "run 9 stage 3 DONE".

Gate gaps after E2, item 3, run 9 stage 4 (2026-11-11): general-depth key enumeration (option D1, append-only
traversal, inner keys first, bases never move, no measure) and a recursive inner-occurrence recogniser.
ACCEPTED with the target of the hand un-nested block: ML2 `list (pbox (fun _ => list T))`, `list (list (list T))`,
`pbox (fun _ => list (list T))` (`r9_ML2_accepted`, `r9_D3_accepted`, `r9_PL2_accepted`); neighbours refused
(`r9_s4_refused`); stage 2/3 inner keys unchanged (`r9_s4_prev`, `mvp_inner_keys_eq_s3`). Still refused:
inner occurrences with captures (next step). Handoff: "run 9 stage 4 DONE".

Gate gaps after E2, item 3, run 10 (2026-11-11): captures below the first level, C2 class. An inner occurrence
reached without a lambda may capture earlier fields: its copy takes them as indices, the reference carries
`mvp_ref_idx`, new gate class `mvp_ccopyref_arg_mb`. `kidx: node (n) (l : list (list (T n))) : T (S n)` ACCEPTED
with the target of the hand block (`r10_C2_accepted`); C1/C3/C4 still refused (`r10_captures_refused`); previous
targets unchanged (`mvp_inner_keys_eq_s4`, `mvp_key_caps_eq_r10a`, run 9 tests). Handoff: "run 10 stages 2-3 DONE".

Gate gaps after E2, item 3, run 11 stage 1 (2026-11-11): C1 class. The arguments of an inner occurrence may be
any key argument (lambda over a direct occurrence, variable): `node (n) (l : list (ctxbox (fun _ => T) n))`
ACCEPTED with the hand block's shape (`r11_C1_accepted`); `list (pbox (fun _ => T))` and two neighbours now
accepted (`r11_s4_neighbours_accepted`). Old recogniser frozen as `mvp_inner_occ_r10` (`mvp_inner_occ_of_r10`,
`mvp_inner_occ_eq_r10`). C4 (capture below a lambda) and C3 still refused. Handoff: "run 11 stage 1 DONE".

Gate gaps after E2, item 3, run 11 stage 2 (2026-11-11): C4 class. A lambda argument of an inner occurrence may
capture earlier fields (`pbox (fun _ => ctxbox (fun _ => T) n)`), never its own variable (C3, still refused).
New gate classes `mvp_lamccopyref_arg_mb` (argument) and `mvp_beta_ccopyb` (β-field), each `old || new` with
old frozen (`mvp_arg_r10_capb`, `mvp_beta_alt_r10`); typing `mvp_beta_redcc_typed`, `copy_arg_tgt`; tau
`tau_inner_arg` lambda case. Handoff: "run 11 stage 2 DONE".

Item 3, run 11 stage 3 (2026-11-11), measurement only: a β/δβ-redex field normalizing to a C1/C4 nested
occurrence is accepted by `_n`; still refused: (U) a lift around a container occurrence, and a new piece (D),
containers with a dependent parameter telescope (`sigT (A) (P : A -> Type)`), because each key argument is
checked against the raw (closed) parameter type. M1-M3 all need (D) and (U). Handoff: "run 11 stage 3".

Item 3, run 15 stages 1-2 (2026-11-11): (K') done through option (a). `mvp_infer_x`/`mvp_check_x`
(NestedMvpInferX.v) add tLambda and tCase, are sound in any context and use no fuel. Restrictions: assumption-only
contexts, one head β on branch types and the result. The new gate arm `mvp_hole_arg_mb` types an opaque key with a
hole for the direct reference. The opaque-key M2 now passes `mvp_copy_capb`, and `mvp_copies_validb` is still
false (ι in the copy field, decision 3). Handoff: "run 15 stage 2".
Run 15 stage 3 (docs only): decision 3 hook must act after a successful β (M2 field is β-recognised, then needs ι); ruling needed. Handoff: "run 15 stage 3".
Run 16 (2026-11-11): decision 3 option (i) done. The copy-field certificate table (`mvp_ftab`, empty by default; the
`_n` table `ncs` doubles as it) is consulted only when `mvp_beta` fails. The typing side transports along conversion
(`NestedMvpNctConv.v`); the model side replays the certificate under a hole (`mvp_tbl_okb`, `tau_nok_sound`). The new
`_n` arm is `mvp_nested_tbl_okb`; run 15 versions are frozen as `_r15`. Opaque-key M2 is accepted with the entry and
refused without (`r16_M2_*`). Handoff: "run 16".
Run 16 stage 5 (probes): synthetic M3a (`All`-like container, key `fun d => odt (fun _ => T) 0 d`) passes the cap gate with a
table entry, but `mvp_tbl_okb` refuses because the copy field is open in an earlier field. M3b (parameter-open key) is refused by
`mvp_keys`/`mvp_fields_okb`. Design in handoff "run 16 stage 5".
Run 17 (2026-11-11): M3a done. The copy-field replay is a per-field gate (`mvp_tbl_fok`, under the earlier fields;
old `mvp_tbl_okb` implies it); `_n` arm `mvp_nested_tbl_okb := mvp_tbl_fok && cap`, run 16 frozen as `_r16`
(tests `r17_M3a_*`). Let-in (ii) blocked upstream: `mvp_source_shapeb` refuses let-in fields (decision needed).
M3b stage 1: parameter-open opaque key recogniser `mvp_opq_arg_p` (`old || new`); M3b still refused by the hole arm
(closed keys only) and the table replay (parameter-free blocks only). Handoff: "run 17".
Run 18 (2026-11-11): M3b done: parameter-open hole arm (`mvp_hole_arg_p_mb`) and table replay with block parameters
(`mvp_tbl_dpredb`), both `old || new` (frozen `mvp_arg_r17_capb`, `mvp_nokdb_r17`); tests `r18_*`. Widening through the shared
`mvp_arg_capb`: `par_accepted`/`par_args_flag` changed (old values in comments). Real block re-measured: conjuncts unchanged,
10 false field lines (was 28), Fix 11 = arity-lift, Conv 8 = `convSpec0` not an icontainer; no certificate accepted yet.
Let-in (ii) deferred. Handoff: "run 18".
Run 19 (2026-11-11): run 18 arms behind the flag class `mvp_hxf` (default off): `mvp_env_okb` and all frozen gates back to
their pre-run-18 acceptance (`mvp_nokdb_off`, `mvp_arg_capb_off`; `par_accepted`/`par_args_flag` restored); new arms only in
`_x` (5th alternative, old frozen `_x_r18`) and `_n` (cap_x, tbl_x; old frozen `_n_r18`). Perf: lazy if-chains, caps/compile
computed once: copies_validb 813 s -> 117 s, copy_capb 686 s -> 67 s (the slowness predates run 18). δ in key args, ctx_inst,
primitive_typing_hyps measured: all stop at class (c) / universe-annotation mismatches; convSpec0 nonuniform Γ is data,
then let-in. Handoff: "run 19".
Run 20 (2026-11-11): let-in constructor fields via a ZETA arm in `_n` only. `mvp_zeta_block` (NestedMvpZeta) smashes
let-in fields away (indices and cstr_type rebuilt); `mvp_zeta_on_inductive` (NestedMvpZetaTyping) transfers
`on_inductive` at the trivial criterion; ModelNestedZetaBlock proves the telescope semantics equal and transports the model of
the zeta'd block back (`zeta_genv`, only `g_branch` at kn differs; `zb_env_model_cons`). Gate `mvp_nested_zeta_okb` (has a let,
no `tCase` on kn, no projs, no SProp body, md' closed and accepted by cap_x/tbl/tbl_x) is a 5th `_n` alternative; run 19 `_n`
frozen as `mvp_env_okb_n_r19`/`genv_checked_n_r19`, old-implies-new and model-equality lemmas. Plain gate, `_x`, frozen gates
untouched. Milestone (ModelNestedZetaTests): M3a + a closed let at positions 0/1/2 accepted by `_n`, refused by `_n_r19`/plain/`_x`.
Real block: type_Case 10/11 disappear; Case 15/16 next stop at an open block-free container key argument (postponed class);
Conv 8 needs container-zeta (not wired) plus nonuniform Γ. Ten conjuncts on zeta'd block `[T;T;T;F;F;F;T;F;T;F]` (63 s).
mkall green, PA10 60 names, `fullchain_g7.sh r20` all stages 0 (nothing rebuilt; tnp pre-existing failure). Handoff: "run 20".
Run 21 (2026-11-11): open block-free container key arguments (ruling 3) behind a second flag field `mvp_kx` of
`mvp_hxf` (moved to NestedMvpIContainer; `mvp_hx_off`/`mvp_hx_on` keep kx off, new `mvp_hkx_on`): `mvp_iocc` key
conjunct `mvp_key_args_ok` (old || kx && some key mentions the block && the rest are old-class or block-free), cap arm
`mvp_open_arg_mb` (`mvp_check_x` in params ,,, captures), `_n` 6th alternative `mvp_nested_k_okb` (old frozen
`_n_r20`). Synthetic: ModelNestedOpenKeyTests. Real block: type_Case 15/16 now recognised, cap stops on class (c)
(container universe instances in the captures). Rulings 1 (nonuniform data parameter: set-equality transport
obstruction) and 2 (container-zeta: large refactor) stopped for a decision. mkall green, PA10 60 names,
`fullchain_g7.sh r21` all stages 0 (nothing rebuilt; tnp pre-existing failure). Handoff: "run 21".
Run 22 (2026-11-13): rebased on fully-annotated-syntax `e8145d01c` (cumulative inductives, `tUpA`); adaptation
commit `6d472289b` (tUpA branches, `cst_height`, `arities_decl` variance None, `ni_var` via `ind_variance = None`
section hypotheses, moved modules, re-pinned measurements). mkall 362/362, full chain all stages 0, tnp/tus 0
(sharing fails in FAS itself), PA10 60 names (27 Z + 33 primitive). Real block unchanged (same failing fields and
conjuncts). Under FAS rules class (c) type side is derivable (`type_Raise` + `conv_up_Ind`; list/option/prod/...
are Irrelevant and movable), the ι side needs `conv_Construct_irr` then ι, the arity lift needs `tUpA` +
`conv_upA_beta`; gate/elaborator extensions awaiting a decision. Handoff: "run 22".
Run 23 (2026-11-14): three FAS steps certified, flag-gated by a new oracle field `mvp_fasb` (false in every
earlier oracle; new gate arm `mvp_nested_f_okb` = k arm at `mvp_orc_fas`; run 22 gate frozen as `_n_r22` with
old->new and model-unchanged lemmas): (1a) type-level `conv_up_Ind` (`mvp_cv_upind`), (1b) `conv_Construct_irr`
then ι (`nc_iirr`), (1c) `conv_upA_beta` (`nc_upab`); elaborator inserts `tUpA` (pin erases it), gate infers
`tUpA`. Synthetic milestones in ModelNestedUpIndTests. Real block (over `mvp_elab_env_b`): Fix 8/9/11 and CoFix 8/9
now normalize to accepted fields; Prod 7/Lam 8/LetIn 9/App 9 normalize to a top-level lifted container, refused by
the occurrence check (scope decision); conjuncts unchanged. mkall green, PA10 60 names, full chain all 0 (nothing
rebuilt), tnp/tus 0. Handoff: "run 23".
Run 24 (2026-11-14): certified step `nc_upind mi` (NestedMvpUpInd) pushes an outer lift into a movable container
via FAS `conv_up_Ind` (masked instance positions Irrelevant, empty constraints, all-sort telescope, sort coverage
checks; no DeepNormalizationIn), gated by `mvp_nirr`; run 23 gate frozen as `_n_r23` (degenerate: no `nc_upind`
in the table). Synthetic accept/off/8 refusals in ModelNestedUpIndTests. Real block: the step fires on Prod 7/Lam 8/
LetIn 9/App 9 but the fields stay refused; conjuncts unchanged. Obstructions: (a) a lift between field root and
block occurrence that FAS cannot remove (distinct levels; needs option 1), (b) open block-free args of inner
containers, (c) LetIn 9 β-redex with mismatched annotations. mkall green, PA10 60 names, full chain all 0 (nothing
rebuilt), tnp/tus 0. Handoff: "run 24".
Run 25 (2026-11-14): ruling 3 done in the untrusted elaborator (`NestedMvpElab`): `mvp_elab_tm` enters `match`
branches (the LetIn 9 redex had the `PCUICNativeTypingData` placeholder sort `Type([0])` from the unelaborated
branch of `option_default`), and a λ coerced against a product whose domain is its own domain under lifts takes the
lifted domain (only `tUp` inserted, pin kept; lift counts restated 2765 -> 2776 / 9250 -> 9358). LetIn 9 now has the
same shape as Prod 7/Lam 8/App 9; conjuncts unchanged. Rulings 1/2 not implemented: all four fields are also
refused by C3 (both arguments of the inner occurrence under sigT's λ mention the λ-bound variable), a restriction
never approved; decision needed. mkall green, PA10 60 names, full chain all 0 (nothing rebuilt), tnp/tus 0.
Handoff: "run 25".
Run 26 (2026-11-14): C3 approved; design: the λ variable is capture 0 of the inner occurrence (copy index binder =
the closed λ domain, reference = copy at the bound variable), so `mvp_abstract`/`mvp_rewrap` stay unchanged and (a)/(b)
go through the same capture set later. Done, inert at all existing instances: third `mvp_hxf` flag `mvp_cx` (new
instance `mvp_hkcx_on`, unused by gates), `mvp_cap_binders_lam`, `mvp_ref_idx`, `mvp_lam_capb`, gate arm in
`mvp_lccap_typeb`; lemmas false under `mvp_cx` restated with `mvp_cx = false`. Measured: under `mvp_hkcx_on`
`r10_C3` passes everything except the β-reduct check `mvp_beta_redccb` (index pointing at an earlier copy field);
tests `r26_*`. S1 not reached; next: β-reduct check with local binders, τ case, `_n` arm + `_r25` freeze. Real block
unchanged. Handoff: "run 26".
Run 27 (2026-11-14): C3 done end to end, milestone S1 reached. β-reduct check with local binders
(`mvp_beta_lccopyb`, restriction: an index pointing at an earlier copy field must be a redex argument whose domain is
closed, block-free and syntactically the expected index type), λ domain of a capture-0 reference required closed and
block-free (`mvp_lccap_typeb`), typing (`copy_beta_redlc_typed`), τ case (`hcx` removed from TContainer), `_c`
variants of the per-block theorems, C3 arm at `mvp_hkcx_on` as third alternative of the `_n` gate
(`mvp_nested_fc_okb`), run 25 gate frozen as `mvp_env_okb_n_r25` (old->new, models unchanged). `r10_C3` accepted
by `_n` only; neighbours refused. S2/S3/real block not started. mkall green, PA10 60 names, full chain all 0
(nothing rebuilt). RESUME HERE is the run 27 entry of the handoff. Handoff: "run 27".

Run 36 (2026-11-15): decision P (`807da7fae`): Prop leaves in a block-free open container argument are accepted when the checker flag `use_sprop` is false, read through a ninth flag-record field `mvp_px` (live instance `mvp_hkcusxwnop_on {cf} := mvp_px_set (negb use_sprop) ..`; class `mvp_open_arg_pb` / dispatcher `mvp_open_arg_wb`, sound by `mvp_levels_pb_wf` under `mvp_px_sound`). The live arms `fp` / `fr` replace `fo` / `fq`; run 35 gate frozen as `mvp_env_okb_n_r35` / `genv_checked_n_r35` (`mvp_env_okb_n_of_r35`, `genv_checked_n_r35_eq`). Public statement text and `Print Assumptions` unchanged; the elaborated statements now pass their own `cf` to the gate (under `sprop_checker_flags` the gate is the run 35 gate). D1 (generator mask `[true;true]`): measured in scratch, makes the four `prod` fields carry a lifted inner occurrence `Up(sigT ..)` that the gate does not recognise; the trusted recogniser (M1 family) is not implemented. Real block: unchanged (capture gate false, same conjuncts, keys, arguments; keys 0 / 2 argument 1 also need D2). Tests `r36_prop_leaf_*` in `ModelNestedUxTests.v`. Details: "RESUME HERE (run 36" in `NESTED_MODEL_HANDOFF.md`.

Run 38 (2026-11-15): D1 compiler milestone committed (view/rewrap/visit tUp arms, behind `mvp_lx`, still off in every instance); `ModelNestedEnv.vo` slowdown fixed by gate-level `_kxr` rewriting (`Section GateKXR`, `mvp_nested_okb_of_cap_xx`, `mvp_goal_hx_on`): 59.2 s -> 33.0 s; `mvp_rewrap_old` (decision 2). Trusted part (gate class, typing, τ), `_r36` freeze, mask and real-block measure remain. Details: "RESUME HERE (run 38" in `NESTED_MODEL_HANDOFF.md`.
Run 39 (2026-11-15): D1 trusted part: gate class `mvp_upcopy_arg_mb` (lifted copy reference, behind `mvp_lx`), typing via `type_Up`, τ soundness at `mvp_lx = true` (temporary class `mvp_lx_off` retired), live gate alternatives at `mvp_hkcusxwnopl_on` with the run 36 gate frozen as `mvp_env_okb_n_r36`/`genv_checked_n_r36`, UxTests r39 examples. Real block: conjunct 6 (copy sorts) now passes; the four `prod` keys are still refused because the compiled copy sort differs from the lift source sort (decision needed). Details: "RESUME HERE (run 39" in `NESTED_MODEL_HANDOFF.md`.
Run 40 (2026-11-15): option (a) for the copy-sort blocker stopped before implementation. Probes show the existing gate already accepts a lift from the copy sort (keys 6/7: `mvp_upb c L501` true), but the compiler cannot write the copy sort into the key texts: copy sorts depend on captures, captures are found by comparing key texts, so this is circular. No theory change. The sigT keys are refused at `P = fun s => typing ..` (lambda over an original body). Details: "RESUME HERE (run 40" in `NESTED_MODEL_HANDOFF.md`.

Run 41 (2026-11-16): route (a2) for the copy-sort blocker. A new flag `mvp_lc` makes the compiler use the local capture sort as the innermost lift source of copy references. The telescope is found by scanning the block, the flag is passed explicitly, and texts are unchanged when it is off. New live gate alternatives run at `mvp_hkcusxwnoplc_on`, the run 39 gate is frozen as `_r39`, and tests were added. Real block: keys 6/7 now pass all per-key and per-argument checks. The block stays refused because of keys 0-3 (original-body references), 5 and 9-14. Details: "RESUME HERE (run 41" in `NESTED_MODEL_HANDOFF.md`.

Run 42 (2026-11-16): the common blocker of keys 0-3 of the real block. It is not a missing argument class: the block has one original body, the `sigT` argument is a lambda over a copy reference, and the `prod` keys had lost their captures because the `tUp` arm of `mvp_inner_caps` did not search below a lifted inner occurrence of another key. A twelfth flag `mvp_li` makes that arm recursive; new live gate alternatives run at `mvp_hkcusxwnoplci_on`, the run 41 gate is frozen as `_r41`, and tests were added. Real block: `prod` keys 0/2 have their 6/7 captures and their argument 0 is accepted; keys 0/2 are left with the D2 conversions, keys 1/3 with one sort conjunct (D1 in lambda form); keys 5, 9, 10 are diagnosed. The block stays refused. Details: "RESUME HERE (run 42" in `NESTED_MODEL_HANDOFF.md`.

Run 43 (2026-11-16): diagnoses and one additive gate class. The capture `n : nat` accepted at `Up nat` goes through the lift disjunct of the certified checker (fork rule `type_Raise`): intended. `mvp_beta_key_okb` is traced on keys 1, 3, 13, 14 (D1 sort conjunct; lift-domain family; open redex arguments and the late-field restriction). A thirteenth flag `mvp_tx` adds one last argument arm, `mvp_clamn_arg_ib`: lambda telescopes and lambda domains outside the monomorphic fragment (lifts, universe-polymorphic inductives) are accepted when the conversion-aware inference gives the annotated sort in the environment without the block; new live gate alternatives run at `mvp_hkcusxwnoplcit_on`, the run 42 gate is frozen as `_r42`, and tests were added. The lambda domain is still compared literally with the parameter domain, so key 10 of the real block stays refused (D2). The generator route for D1-lambda (keys 1/3) is designed but not built: re-instantiating `sigT` closes both keys at key level in scratch, but the only certified instance move (`conv_up_Ind`) leaves an arity lift `tUpA` on the family argument, which no rule turns into a lambda, so a new `tUpA` argument class and a universe precondition on the real constraint graph are needed. Keys 11/12 are traced (lift-domain family plus key enumeration under a lambda over lifts). Real block: every table identical to run 42; the block stays refused. Details: "RESUME HERE (run 43" in `NESTED_MODEL_HANDOFF.md`.

Run 44 (2026-11-16): gate consolidation, one additive gate class, one pass step, one diagnosis. (1) The live gate drops the `fpli/frli` arm pair behind a proved superset lemma (`NestedMvpTxMono.v`), `ModelNestedEnv.vo` 36.8 s -> 20.0 s; standing rule: a new switch replaces the newest evaluated pair and comes with its superset lemma; the `li`, `lc`, `lx` superset lemmas are not proved, three older pairs stay. (2) B': a fourteenth switch `mvp_bx` accepts a β-field whose redex argument is open, typed by the certified checker in the prefix of earlier fields with closed types (`NestedMvpXOracle.v`, `NestedMvpXOracleTyp.v`, `mvp_beta_key_okb_w`, model side in `ModelNestedTauSource.v`); previous gate frozen as `mvp_env_okb_n_r44a`; tests `r44_open_arg`. On the real block fields 2 and 3 of key 14 (`prim_array_hyps`) now pass; key 14 stays refused by the late-field restriction alone. (3) η step `nc_eta` in the certified normalisation pass (`NestedMvpNorm.v`, read only at `mvp_nfl_on`), tests `r44_eta_pass`, `r44_eta_accepted`: partial, key 13 is NOT unlocked, its mismatch is a codomain sort annotation (D1), not a missing η-expansion; keys 11 and 12 likewise. The fork does have function η (`conv_η_fun`), contrary to the run 43 note. (4) On the real constraint graph the capture-type levels of the inner `prod` copies are below `EnvironmentTyping.501` (certified `leq0_universe_check`): the universe precondition of the D1-lambda route holds. (5) Real block re-measured: tables identical to run 43 except the new β columns; still refused. Public statements and `Print Assumptions` unchanged. Details: `NESTED_MODEL_HANDOFF.md`, block "RESUME HERE (run 44".

Run 45 (2026-11-16): D2, gate checks that compared literally where conversion is needed, behind one fifteenth switch `mvp_dx` (arm pair `fplitbd/frlitbd` replaces `fplitb/frlitb` with proved superset lemmas, previous gate frozen as `_r45a`). (a) The late-field check infers the field type with the conversion-aware checker. (c)+(b) New `theories/Nested/NestedMvpConvD.v`: a proved late oracle `mvp_cv_d2` (n-ary δβ on applied constants, lifts under inductive and constant arguments, `conv_up_Ind` read both ways), read by the late check and by the lead check. (d) Instance-lift entry `mvp_cv_upw` and an open-argument arm of `mvp_arg_capb` at that oracle. Tests in `tests/Nested/ModelNestedCvTests.v`. Real block: late rows refused 17 -> 1 and lead rows 7 -> 1 (both `type_Proj`, elaborator defect R-El1), keys accepted 4/15 -> 6/15 (keys 0, 2); every gate conjunct that was false is still false. Not started: the lambda-domain and codomain-sort sites of `mvp_clamn`. Details: `NESTED_MODEL_HANDOFF.md`, block "RESUME HERE (run 45".

Run 46 (2026-11-16): four follow-up items of run 45. (1) Diagnosis only: `mvp_containers_orderb` is false on the real block through one key, key 5 `All_local_env` (the field after the recursive one in `localenv_cons_abs` / `localenv_cons_def`), a real restriction with the same root as the rest of key 5 (`lift_typing0` generator); nothing built. (2) The untrusted elaborator takes one head step (δ of an applied head constant, then β) on the type of an applied function before reading its product (`NestedMvpElab.v`, test `el_hd_step`); R-El1 is gone. The two `type_Proj` rows it left are closed by one proved oracle entry behind one sixteenth switch `mvp_ex` (`mvp_cv_d2u`: lower the outer lift of the inferred type, then the run 45 oracle; arm pair `fplitbde/frlitbde` replaces `fplitbd/frlitbd` with proved superset lemmas, previous gate frozen as `_r46a`, `NestedMvpExMono.v`, tests `ModelNestedExTests.v`). (3) The order check and the comparison oracle are evaluated lazily, with definitions proved equal to the previous ones: refusal of the real block is back at run 44 cost (`mvp_order_capb` 58.8 -> 35.1 s, cap gate 256.9 -> 231.8 s). (4) The lambda-domain and codomain-sort sites of `mvp_clamn` are analysed, not built. Real block: late rows refused 1 -> 0, lead rows 1 -> 0, `mvp_order_capb` false only through key 5; every gate conjunct that was false is still false, keys accepted 6/15 as in run 45. Details: `NESTED_MODEL_HANDOFF.md`, block "RESUME HERE (run 46".

Run 47 (2026-11-16): two items. (1) The instance check of the result indices of a constructor (`mvp_res_inst_cvib` under `mvp_indexed_capb`) reads the late oracle `mvp_late_cve` behind one seventeenth switch `mvp_rx` (`mvp_indexed_dvb`, one oracle run per evaluation; its typing consumer needs only the weak transfer form of oracle soundness, which the late oracle has; arm pair `fplitbder/frlitbder` replaces `fplitbde/frlitbde` with proved superset lemmas, previous gate frozen as `_r47a`, `NestedMvpRxMono.v`, tests `ModelNestedRxTests.v`). Real block: `mvp_indexed_capb` is now true; four of the ten gate conjuncts stay false (`mvp_fields_okb`, `mvp_copies_validb`, `mvp_order_capb`, `mvp_copy_capb`), keys accepted 6/15 as before, refusal cost unchanged. (2) Key 5 (`All_local_env (lift_typing0 typing)`), generator-side specialisation: analysis only, nothing built. A specialised container in the environment is a different inductive type (not convertible to the original instance, breaks the elaboration pin, changes which environment the theorems are about); on the copy side the reduction of the two failing fields is derivable with the existing certificate language, but its result is a container occurrence born in a copy (new proof structure), the table replay refuses indexed bodies, and one of the born keys has the `sigT` shape that is refused today. A decision is needed. Details: `NESTED_MODEL_HANDOFF.md`, block "RESUME HERE (run 47".

Run 48 (2026-11-16): route G (arity-lift class for the `sigT` keys 1/3) PARTLY built, the live gate text is unchanged and the real block is still refused with tables byte-identical to run 47. Built and proved: a normaliser step `mvp_nupinda` / certificate `nc_upinda` (`NestedMvpUpIndA.v`) that pushes a lift through a movable telescope with an arity entry (`Up(sigT A P)` to `sigT A (UpA P)`, optionally keeping an identity lift), read at the normaliser switch only as `nc_eta` is; and every flag-free layer of the key-argument class "lambda over a lifted copy reference" (`NestedMvpLamUp.v`: argument reader, β-field check, shared-target twins; typing lemmas in `NestedMvpCtorTyping.v`; τ lemma in `ModelNestedTauSource.v`), read by nothing yet. Function η removes the `tUpA` node, so no `tUpA` class is needed. Not built: the compiler arm, the eighteenth switch, the gate arms and the freeze (one indivisible step). A hand emulation of the compiler arm on the real block makes every conjunct of keys 1 and 3 true. Keys 9/10 are not reachable by this class (they need key 5). See `NESTED_MODEL_HANDOFF.md`, "RESUME HERE (run 48".

Run 49 (2026-11-17): route G is complete in the live gate: the live gate text accepts keys 1 and 3 (`sigT`) of the real block `PCUICTyping.typing` with the variant D certificate, and the six keys accepted in run 48 stay accepted (8 of 21 keys; the block as a whole is still refused through `type_Conv` field 8 and the out-of-scope keys). Built and proved behind ONE eighteenth switch `mvp_gx`: a hereditary compiler recogniser for key arguments "lambda over a lift chain over an inner occurrence" with its view, visit, capture and lift re-sourcing arms (`NestedMvpIContainer.v`, `NestedMvpCompile.v`); the gate arms of `mvp_arg_capb` and `mvp_beta_alt` (`NestedMvpTarget.v`, which absorbs `NestedMvpLamUp.v`); the typing and τ consumers; the arm pair `fplitbderg/frlitbderg`, appended last behind a syntactic pretest because its superset lemma is not provable by the mono technique; the freeze `_r49a`; tests `ModelNestedGxTests.v`. Two additions were forced by the real block: the shared compiler pieces read the inner keys once (`NestedMvpShare.v`, keyed twins with equations; the key table did not finish in 900 s otherwise), and the lambda lift-source scan goes through lifts (the `sigT` occurrence is a lifted argument of `prod`). Open: the unshared readers of `NestedMvpTarget.v` are slower on the real block (cap gate 369 s against 231 s, the g arm no longer finishes in 900 s), the scan fix has no in-tree regression test, the pretest is not proved complete. Details: "RESUME HERE (run 49" in `NESTED_MODEL_HANDOFF.md`.

Run 50 (2026-11-17): no change to what the gate accepts on the real block (key table byte-identical to run 49, block still refused), four items. (1) Performance debt of run 49 paid: every reader on the evaluated gate path that recomputed `mvp_inner_keys` per key argument has a keyed twin with a proved equation (`NestedMvpShareChecks.v`: `mvp_deps_gokb_k`, `mvp_copy_sorts_okb_k`, `mvp_late_okb_d_k`, `mvp_orig_lead_dvb_k`, `mvp_caps_closedb_k`, `mvp_order_capb_k`, `mvp_s2_keys_okb_in`, `mvp_tbl_fok_in`, and the `_sh` conjuncts), and the arm pieces compute `mvp_share` once (`mvp_nested_cap_okb_sh`, `mvp_nested_cap_h_okb_eq`, `mvp_nested_tbl_h_okb_eq`); real block: cap gate 92 s (run 49: 368.7, run 48: 231.3), g arm `frlitbderg` 175 s (run 49: over 900, run 48: 580.1), h arm 68 s (81.0); no statement changed, no freeze. (2) The pretest of the lambda-over-lift pair: "arm accepted implies pretest" is false and cannot be made true without flipping the protected test `r11_C4_refused`; `mvp_gx_preb` is now literally the guard of the run 47 pair (restriction of run 49 removed, restriction of the run 30 guard `mvp_s2_preb` remains), `mvp_gx_preb_of_fplitbder` / `_of_frlitbder` proved, run 49 gate frozen as `mvp_env_okb_n_r50a` / `genv_checked_n_r50a` with the three lemmas; the superset lemma of the pair is not proved (two statements about compiled text are missing, see the handoff), the pair stays appended last. (3) Regression test of the lift-source scan fix in the new file `ModelNestedGx2Tests.v` (`r50_scan_and_pretest`), separation checked on a scratch tree without the scan arm. (4) `All` keys 17/18/19 measured only: a recursive certificate generator gives the inner `sigT` its lift but the argument then leaves the compiler class, and the argument differs from the parameter type of the monomorphic `All` in domain, codomain sort and product sort, which needs a typing lemma that does not exist; nothing built, decision needed (handoff, run 50 block).

Run 51 (2026-11-17): no change to what the gate accepts (gate text unchanged, no switch, no freeze; real-block key table byte-identical to run 50, block still refused). (1) Clean-up of the old arm pieces: measured, nothing measurable (`ModelNestedEnv.vo` 18.1 to 18.3 s before, 18.1 to 18.2 after), skipped. (2) Route E for the `All` keys 17, 18, 19 analysed and its first stage built as flag-free layers. The shape `λ x : Up A. Up(body)` is what the unchanged elaborator emits as soon as the predicate argument of `All` is a lambda in the source (run 25 lambda arm), and the unchanged certificate generator then certifies every field of the real block (verified by a simulation on the real block); today the predicate is an application and the lambda comes from `nc_eta` at the unlifted domain. Stage 1 = a lambda at a lifted domain over a lifted direct reference to a copy, the lambda variable captured at its lifted type (key 19, and the `All` level of keys 17 and 18): no compiler change; proved and committed, read by nothing on the gate path: reader `mvp_lamupx_arg_mb` with inversion and containment of the run 48 class (new `NestedMvpLamX.v`: domain test `mvp_dom_wb` instead of "universe-free and `mvp_check`", capture test without `mvp_wfct`), constructor typing `copy_arg_tgt_lamupx`, tau `tau_lamn_of_lamupx` (with `tau_inner_copy_ref` at `tau_free`), beta certificate at the class with lifts `mvp_wfu`. On the real block under the simulation the new reader accepts argument 1 of keys 17, 18 and 19. Stage 2 (class (c): keys nested three levels deep under the lambda, inner keys 4 to 9, captures through two lambdas) is not started and needs a recursive compiler view and capture table. No new hypothesis, no new semantic class; `Print Assumptions` unchanged. Decisions needed: who writes the lambda (source of `typing`, recommended, or a new certified step), stage 2 versus a source change for `on_def_type` / `on_def_body`, and whether stage 1 gets its switch alone. See the run 51 block of `NESTED_MODEL_HANDOFF.md`.

Run 52 (2026-11-17): no change to what the gate accepts (no source change, no switch, no freeze). On the real block after the upstream curried `typing` premises (15 keys; accepted 0-4, 6, 7, 8) the three curried containers, keys 5 `All_local_env_c`, 11 `All_def_type_c`, 12 `All_def_body_c`, were diagnosed: every argument passes, and the container fails for three independent causes. (1) Conversion in the constructor-index check of `mvp_copy_lead_cvb` and of the beta index side (`mvp_blead_cvb`): a two-argument delta-beta of `mfixpoint`, delta of the 0-ary `context` against `list`, and a downward (Lower) universe move for `snoc`; a probe oracle with four such arms makes these checks true (approved class, not built). (2) Key 12 only: the open beta-argument oracle `mvp_xoko` refuses because `mvp_wfu` has no `tApp` case (doms entry `mfixpoint Up t Up term`). (3) Decisive: the late-field restriction (runs 44/46): the `Box (s = s' /\ isSortRel ..)` field after the beta P-field is typed only in the leading fields, so `mvp_copy_late_fieldb` is false; for key 5 the container order check also fails (recursive field first). Fixing (1) and (2) flips no key, so per the run rule nothing was built (STOP). Decision needed: run 46 option (C) (copy typing carrying the leading fields, a model/typing change), a change of the source containers, or accepting these refusals. Baseline timings re-measured at HEAD. See the run 52 block of `NESTED_MODEL_HANDOFF.md`.

Run 53 (2026-11-17): run 52 fixes 1 and 2 built. (1) A 19th switch `mvp_yx` (live record `mvp_hkcusxwnoplcitbdergy_on`) lets the constructor-index instance check of the copies (`mvp_lead_yb`) and the beta index side (`mvp_beta_idx_okb_y`) fall back to the proved run 45 delta-beta oracle `mvp_cv_d2` (`mvp_copy_cvy`) when `mvp_copy_cv` refuses; the consumers are restated at that oracle. (2) The open-argument oracle `mvp_xoko` retries with `mvp_wfu` extended by the `tApp` case and with `mvp_cv_d2` (a proved widening, no gate-text change). Newest arm pair replaced (superset lemmas), previous gate frozen as `mvp_env_okb_n_r53a` / `genv_checked_n_r53a`; tests `ModelNestedYxTests.v`. On the real block, keys 5, 11, 12 now pass the lead and beta-index checks (key 12 also the open fields) but stay refused by the late-field restriction (and key 5 by the order check); accepted keys unchanged. PA identical; h arm refusal +6.7%, everything else within 3%. See the run 53 block of `NESTED_MODEL_HANDOFF.md`.

Run 57 (2026-11-17): decision F stage 2: `NestedMvpBorn.v` over a key table with capture telescopes (born occurrences mentioning earlier copy fields / parent captures, also under lambda), caps computed once via the keyed twins; superset lemmas re-proved; still not read by the gate. Real block: born `All` and `ctx_inst` (2 captures each), closure true in 0.07 s. PA identical. See the run 57 block of `NESTED_MODEL_HANDOFF.md`.

Run 60 (2026-11-18): decision F stage 3 step 1 (partial): CtorTyping `Env` is generic in the copy list `cps` (arity agreement `hcpsa`, `hcps0`); old statements recovered in `Section EnvOld` (consumers unchanged). Copy section/born fields/τ/gate not done; no switch, no freeze. PA identical; CtorTyping +2.9%. See the run 60 block of `NESTED_MODEL_HANDOFF.md`.
Run 61 (2026-11-18): decision F stage 3 step 1 done: CtorTyping `Section Copy` generic (captures `kc`, base, view `vc`, `mvp_ico`, lookup `hcpb`, `mvp_cap_sort`); old statements in `Section CopyOld` (byte-identical, consumers unchanged). Born-field typing (step 2) designed, needs a decision (born index-instance check); τ/gate not done; no switch, no freeze. PA identical; CtorTyping +1.8%. See the run 61 block of `NESTED_MODEL_HANDOFF.md`.
Run 63 (2026-11-18): decision F stage 3 step 2 continued (partial): born sort check `mvp_born_sortb`, captured-field check `mvp_born_capb` (free of `C`, not born, generic reduct, closed), all-born-fields check `mvp_born_allb` (all narrow only the ungated born acceptance; run 59 tests unchanged), born case of the field induction `copy_fields_typed_gb`, capture typing, `born_field_typed`, born-key copy fields as generic fields with a born override `mvp_copy_field_b_gb`. Constructor-level instantiation, item 4, τ, gate not done; decisions needed on born fields in the lead and on certificate reducts. PA identical. See the run 63 block of `NESTED_MODEL_HANDOFF.md`.

Run 64 (2026-11-18): decision F stage 3 (partial): born lead shortened at the first born field (`mvp_born_leadb`) and born-reduct check (`mvp_born_redb`), as the conjunct `mvp_born_ctorsb` of `mvp_born_okb_bsh` (run 59/64 tests unchanged); `copy_ncc_typed_gen`; constructor-level typing `born_ctor_typed` for new keys (`NestedMvpBornCtor.v`). Item 4 blocked: `hargs` reads `mvp_compile`, which born-only copies are missing from; decision needed. τ not started. PA identical. See the run 64 block of `NESTED_MODEL_HANDOFF.md`.
Run 66 (2026-11-18): decision F stage 3, continued. New born-only decidable checks `mvp_born_consb` and `mvp_born_keyb` inside `mvp_born_okb_bsh` (no gate reads them; no test verdict changed). `mvp_bshare_hkey` (`NestedMvpBornCons.v`) and `mvp_bshare_ctor_typed` (`NestedMvpBornAll.v`) show that `mvp_born_okb_bsh` at `mvp_bshare` types every constructor of every born-table copy. τ for born keys is stated against the model (`mvp_born_key_den`), and normalisation preserving the denotation is proved (`mvp_born_norm_den`, `NestedMvpBornDen.v`). Open: the per-key model lemma at the born block. No switch. PA identical. See the run 66 block of `NESTED_MODEL_HANDOFF.md`.
Run 69 (2026-11-18): item 2.1 done up to the functor step: born body checks, itargetb, params validity and the wf extended environment at the fresh name (`mvp_born_bodies_check`, `mvp_born_target_environment`, `nested_target_step_born_env`; `NestedMvpBornIdx.v`, `NestedMvpBornBody.v`, `ModelNestedBornStep.v`). Born-only conjunct `mvp_origs_validb_bsh` added. Items 2.2–2.4 and item 3 are open. PA identical. See the run 69 block of `NESTED_MODEL_HANDOFF.md`.
Run 70 (2026-11-18): item 2.4 inventory of Section NewInd and generalisation plan (generic block mt, key table, per-key realization hypothesis replacing certs). Items 2.2/2.3 blocked: born fixed fields that cycle to other keys' copies make the per-key nok certificate circular; a joint born copy-realization theorem is proposed (decision needed). No code change. PA identical. See the run 70 block of `NESTED_MODEL_HANDOFF.md`.
Run 71 (2026-11-18): item 2.4 done: generic TContainerG/NewIndG (new files ModelNestedTauSourceG.v, ModelNestedTauNewIndG.v) over block equations, per-key facts and per-copy realization kx_real. The old instance discharges them, and the restated theorems are syntactically equal to the old ones. Old files untouched, gate unchanged. PA identical. See the run 71 block of `NESTED_MODEL_HANDOFF.md`.
Run 72 (2026-11-18): born-block instance of the generic syntactic hypotheses (ModelNestedBornInst.v), BornTau rebased on TauNewIndG, forward half of the joint born copy realization proved (ModelNestedBornReal.v: born_copy_fwd, born_copy_img_fwd). Backward half blocked (needs nested leastness; decision pending). Gate unchanged, PA identical. See the run 72 block of `NESTED_MODEL_HANDOFF.md`.
Run 74 (2026-11-18): V2 stage 1, translated environment Σ' (NestedMvpMutualize.v: mvp_mutualize, alias/lookup/freshness lemmas; NestedMvpMutualizeWf.v: wf steps; NestedMvpMutualizeTests.v: ListTree, Rose over Box, Rose over list, all nested-step checks pass over Σ'). Staged V2 plan in `NESTED_MODEL_HANDOFF.md` (run 74 block). Gate unchanged, PA identical.
Run 75 (2026-11-18): constants design + real-env scan (only `term` and `convSpec0` are non-plain; strict D2 would hit 89 constants and the typing block's own indices; design K = replace only containers, constants kept verbatim, real env replaces only convSpec0). Stage 2a built: NestedMvpMutualizePos.v (permissive positivity). Findings needing decisions: arity-only transport not provable without CR/strengthening (routes R1-R3), and the real block's born keys come from plain containers. Gate unchanged, PA identical.
Run 76 (2026-11-18): design K built: NestedMvpMutualizeK.v (`mvp_mutualize_k`: replace only non-plain containers, constants verbatim, decidable R_K `mvp_k_condb`, alias/lookup/freshness lemmas, constants fixed under R_K), NestedMvpMutualizeKWf.v (wf steps; obligations OBL-C/OBL-B), NestedMvpMutualizeKTests.v (toys), NestedMvpMutualizeKScan.v (real env: exactly convSpec0 replaced, R_K holds). Strengthening form STR-K recorded for S2; new obstruction O-POS (production positivity needs single-body containers). Gate unchanged, PA identical.
Run 77 (2026-11-18): O-POS rule (i) decidable (NestedMvpMutualizeKLast.v `mvp_k_okb`; real env passes), OBL-B at the permissive criterion, S1 model steps (NestedMvpMutualizeKModel.v), STR-K (b) setmodel side (NestedMvpMutualizeKRename.v), STR-K (c) guard part proved (NestedMvpMutualizeKGuard.v), R1 iso terms guard-checked on a toy (NestedMvpMutualizeKIsoTests.v). Finding: R1 does not preserve iota (from (to b) not convertible to b); proposed R1' (re-check kept blocks over Σ′), decision needed. Gate unchanged, PA identical.
Run 78 (2026-11-18): R1′ OBL-B checker built and proved: `mvp_k_keptb` (NestedMvpMutualizeKCheck.v, gate inference mvp_infer_cv + mvp_inst_check_cvi, typing rebuilt via on_ind_body_arity/cstr_canonical_typing) and `mvp_k_wf_kept_chk` (NestedMvpMutualizeKKept.v: wf of Σ′ for a kept block); toys in NestedMvpMutualizeKKeptTests.v. Real typing block over real Σ′: 18/19 constructors pass, type_Case refused (cv lacks Prod-domain delta). OBL-C open (decision needed). Gate unchanged, PA identical.
Run 79 (2026-11-18): OBL-C stopped (arity_relevant has a tFix/tCase body; mvp_infer_cv has no such rules; options a/b/c in handoff). type_Case: untrusted elaborator variant NestedMvpElabD.v (lambda adopts the head-delta reduct of its domain) gives 19/19 constructors under the permissive oracle (NestedMvpElabDTests.v), but changes a real binder domain (pin differs): decision D79-1. No cheap sound lift oracle on the real env (4991 constraints). Gate unchanged, PA identical.
Run 80 (2026-11-18): D79-1 done: product-domain delta in the conversion (NestedMvpConvP.v, typed-conversion soundness; KKeptP.v); real typing block passes 19/19 constructors under the permissive oracle. OBL-C solved by the insertion layout Σ′ = [ρ typing; arity_relevant; convSpec0; tg; Σ1] (NestedMvpMutualizeKK.v): per-step wf by weakening plus re-checking the top; R_K dropped, only the decidable mvp_kk_lastb kept (true on the real env). Model of the layout not built yet. Gate unchanged, PA identical.
Run 81 (2026-11-18): model steps of the insertion layout (NestedMvpMutualizeKKModel.v): new_ind_model transport across the fresh tg (new_ind_model_insert), mvp_kk_model_const/kept/repl. Whole-env fold not built yet (planned under mvp_kk_lastb). Gate unchanged, PA identical.
Run 82 (2026-11-18): whole-env fold of the insertion layout built (NestedMvpMutualizeKKEnv.v, mvp_kk_env_model under mvp_kk_lastb and the decidable mvp_kk_envb). On the real env the top step's check is false: the renamed typing fails the tau cap checks (fields/copies_valid/order, even after zeta) for the run 55 reasons; decision D82-1 needed. Gate unchanged, PA identical.
Run 83 (2026-11-19): option (e) first layer built (ModelNestedKKBorn.v: Σ″ with the top born-compiled under a fresh name, mvp_kkb_step via nested_target_step_born_env + G.realized_cons_block, mvp_kkb_env_model). On the real env the born closure of the renamed typing fails (mvp_born_closedb false: duplicate keys and capture growth on the compiled convSpec0 block, keys 9/10); decision D83-1 needed. Gate unchanged, PA identical.

Run 84 (2026-11-19): INDICES approach for born keys (NestedMvpBornIx.v, ModelNestedBornIxTests.v): non-recursive varying container arguments move to capture binders (leading copy indices), captures in canonical first-occurrence order. Real env: 24 entries / 23 keys, every step stable (run 83 growth gone); closure fails only on one δ-duplicate telescope (mfixpoint vs list def), decision D84-1 needed. Toys: nonuniform N closes, neighbour N2 stays refused, run 56/57 tables unchanged. Gate unchanged, PA identical.
Run 85 (2026-11-19): D84-1 key-only born dedup + capture conversion check (NestedMvpBornIxK.v, mvp_bixk_capsb sound via mvp_cv_d2) and born compile over it (mvp_bix_compile). Real env: born closure TRUE (23/23, capsb T); consb/caps/recb T; allb/leadb/capb F (containers with indices = D84-2, syntactic born sort check = D85-1), validb/origs F (run 82 norm pass), keyb timeout. Gate unchanged, PA identical.
Run 88 (2026-11-19): D87-1 (a) as an instance of the existing certified ft hook (born compile parametric in ft, certificates replayed by mvp_nred): untrusted copy-field generator NestedMvpNormGenCopy.v (mvp_ngen_copy_ft, mvp_bshare_bixk_n). Real env: 54 certificates, born table 30 -> 36 keys, but copies validity F (49 fields), ctorsb/copy_capb F: reducts keep lifts (lifted target occurrences; lift of the monomorphic All_local_env_c, which no conversion can push in). Decisions D88-1/D88-2. Gate unchanged, PA identical.
Run 89 (2026-11-19): D88-1 (B1, NestedMvpBornStrip.v) and D88-2 (a) (B2, NestedMvpBornStripC.v): born compile/table walk reading a lifted target or container occurrence at its body (strip + source sort; generic strip/raise typing lemmas; _false refl equations back to mvp_bshare_bixk_u/_n). Real env: copies validity still F, 49 -> 42 failing fields (38 with a lambda-or-tUpA certificate filter); rest = constant-headed fields without certificates + [30;7] on 4 new born copies. Decision D89-1 (generator coverage). Gate unchanged, PA identical.
Run 90 (2026-11-19): D89-1 whitelist generator NestedMvpNormGenWl.v (untrusted; lambda/tUpA/tCase/whitelisted-constant heads, certificates replayed by mvp_nred). Real env: copies validity still F, 38 -> 15 failing fields (11 [10;3] + 4 [30;7]), 1085 s / 2.3 GB. Remaining failures need D90-1 (beta/iota modulo lifts), D90-2 (nonuniform All2i container, G5), D90-3 (born walk fixpoint for sigT-in-sigT keys). Gate unchanged, PA identical.

Run 91 (2026-11-19): D90-3 iterated born walk NestedMvpBornFix.v (structural on env copy, extension/equality lemmas to mvp_btab_bixk_s2). Real env: table closed (closedb T), existT [30;7] failures gone, copies validity still F with 15 [10;3] fields (1075 s / 2.3 GB). D90-1 (beta/iota modulo lifts) and D90-2 (nonuniform All2i) analysed and stopped: need new Chain context-retyping metatheory / case-params step, and model-side nonuniform copies (D91-1, D91-2). Gate unchanged, PA identical.

Run 92 (2026-11-20): D91-1 oracle beta step modulo lifts (NestedMvpBetaChain.v: context retyping, sort-tracked chains, mvp_lrel/mvp_nbeta2 sound), nc2 certificates with fold/constructor-arg iota alignment (NestedMvpNorm2.v), born route b3 (NestedMvpBornBeta2.v) and untrusted generator (NestedMvpNormGen2.v); D91-2 nonuniform data parameters as copy indices (NestedMvpBornNu.v: mvp_icontainer_nu + spec, route n3). Real env: run 91 15 failing fields all fixed; new copies expose 2-4 pair fields [10;3] (beta redex with annotations differing by delta: context vs list context_decl), D92-1 proposed (delta leaf in mvp_lrel). 1328 s / 2.4 GB. Gate unchanged, PA identical.

Run 93 (2026-11-20): D92-1 lambda/product annotation certificates nc2_ldom/nc2_lcod/nc2_pdom in NestedMvpNorm2.v (sound via conv_Lambda/conv_Prod, statements unchanged) and untrusted delta-annotation generator NestedMvpNormGen3.v (route n3, ft2nfr 8 rounds). Real env: born copies validity TRUE (82 copies, origs T, closedb T), 1484 s / 2.5 GB. copy_capb_bsh and born_ctorsb still F (old ft/icontainer-only checkers; diagnosis in handoff). Gate unchanged, PA identical.

Run 94 (2026-11-20): new NestedMvpBornChecksN3.v. It adds n3 lead/reduct/container/key/field checks generic over the born walk (equalities to the old checks), plus certified reducts mvp_red_certb with soundness mvp_red_certb_typed. Real env: born_ctorsb reduct side TRUE and n3 rec-field check TRUE. Still F: lead (4 keys), args_capb_mt (71 entries), consb/allb_n3 (universe level set), keyb order/s2 (14 keys); decisions D94-1..3 in handoff. Gate unchanged, PA identical.
Run 95 (2026-11-20): new NestedMvpBornLevels.v (table-wide level set, consb_t, ue_ok, n3 checks at L; whole-syntax universe test mvp_levels_all/mvp_ufreeb_all with wf soundness) and NestedMvpBornIxAll.v (born index check over it, same soundness statement, old-implies-new). Real env: consb at table set fails only key 41 (was 16); cap binders pass; allb unchanged at the table set, remaining universe failures purely structural. Arg-arm and lead gaps diagnosed; decisions D95-1..3 in handoff. Gate unchanged, PA identical.
Run 96 (2026-11-20): new NestedMvpArgUp.v. It adds a general lift-stripping argument arm `mvp_upg_arg_mb` (upc then the whole classifier), args_capb_n4 (old implies new) and the soundness lemma copy_subslet_tgt_n4 via a parameter-free twin. It is not wired into Section Copy (D96-1). Real env: allb_n3a at the table set fails on 15 keys (was 39). Classes: inst mismatch 15/18/39/62/63/69/71, sortb 26-30, Box levels 64-67. The n4 arm gains 0 container entries, because the lifted args fail on sort equality (6/7/55-57, upc None 41/72-77) and the copy indices are correctly passed as pars. Decisions D96-1..3 in handoff. Gate unchanged, PA identical.

Run 87 (2026-11-19): D86-1 (b) born-only oracle cap sort + born compile/typing over it (NestedMvpBornIxW.v: mvp_cap_sort_u, mvp_bshare_bixk_u, born_copy_ref_typed_cv wiring mvp_born_ixcvb into copy-reference typing, mvp_born_fieldb_cv); D86-2 untrusted fuel-free norm certificate generator (NestedMvpNormGen.v, mvp_born_pre_env via the gate pass mvp_norm_block_g). Real env: field check T except target 26, origs validity T after pre-pass; copies validity/ctorsb/copy_capb F from beta-redexes created by the born compile (decision D87-1). Gate unchanged, PA identical.
Run 86 (2026-11-19): D85-2 born index check NestedMvpBornIxC.v (mvp_born_ixcvb: whole bixk idx vs copy captures++indices telescope up to a sound cv oracle, mvp_born_ixcvb_sound). Real env with mvp_cv_d2: passes on every indexed born field except target field 26 (x2, tUp through delta). keyb timeout located in mvp_beta_key_okb_wyl (keys 0..11); G3 sorts printed (cap_sort = sigma sup capture sorts). D85-1/D83-2 need decisions (tUp view or oracle cap-sort; norm certificate table). Gate unchanged, PA identical.

Run 68 (2026-11-18): item 2.1 started. The born block's arity layer is proved (`mvp_born_target_arities_wf(_pc)`, `mvp_born_arities_check`, `mvp_bshare_cps0/cpsa`, `mvp_born_parameters`; `NestedMvpBornArity.v`). The born body checks, born cert and switch are open. Finding: born-accepted blocks fail `mvp_fields_okb`, so the originals of the block need a born validity check. PA identical. See the run 68 block of `NESTED_MODEL_HANDOFF.md`.

Run 67 (2026-11-18): decision F, τ for born keys, proved generically in the target block under per-key hypotheses (`born_tau_key`, `born_tau_norm`, `ModelNestedBornTau.v`; `mvp_born_norm_den_in`, `NestedMvpBornDenIn.v`). Gate consumers (born target-step model, born certificate) are open. No switch. PA identical. See the run 67 block of `NESTED_MODEL_HANDOFF.md`.

Run 65 (2026-11-18): decision F stage 3, continued. Option (i): the Copy section's `hargs` reads any block `mt0` (`mvp_args_capb_mt`, new `NestedMvpArgsMt.v`); old statements are byte-identical. Born `hkey` now has a per-key `ue`, and the gate discharges its args/ix parts (`mvp_bshare_hkey_gate`, `NestedMvpBornKey.v`). Old keys of the born table are typed through the `mvp_copy_field_m_sh` bridge (`born_ctor_old_typed`, `born_ctor_any_typed`, `NestedMvpBornOld.v`). Open: `consistent_instance_ext`/`wf_sort` for born keys, and τ. No switch. PA identical. See the run 65 block of `NESTED_MODEL_HANDOFF.md`.
Run 62 (2026-11-18): decision F stage 3 step 2 (partial): born index-instance check `mvp_born_ixb` (born container without indices; narrows only the ungated born acceptance; run 59 tests unchanged), `copy_ref_typed_g`, closed-table lemmas `mvp_born_closed_field`/`_noix`, born copy lookup `mvp_block_T_body`, born-field reference typing `born_field_ref_typed` (new `NestedMvpBornTyping.v`). Capture typing, third `hrec` case, born-key fields, τ, gate not done; two decisions needed (born sort check, captured earlier fields free of `C`). PA identical. See the run 62 block of `NESTED_MODEL_HANDOFF.md`.
Run 59 (2026-11-17): decision F stage 3 layer 1: `NestedMvpBornChecks.v` (shared born record, born-aware cap checks `mvp_born_okb_bsh`, superset lemmas), tests `ModelNestedBornChecksTests.v` (Rose/Box, Rose2, W2 accepted; Ebad, W3, W4 refused). Not yet read by the gate (consumers missing; no switch, no freeze). Real block: born All/ctx_inst args contain non-target β-redexes; key 14 β fixpoints still read field 4 raw. PA identical. See the run 59 block of `NESTED_MODEL_HANDOFF.md`.

Run 58 (2026-11-17): late-field model change (option (C), β source): 21st switch `mvp_fx`, a late fixed field of a container copy may be typed in the parameters plus the leading fixed fields (`mvp_copy_late_field1b`, `copy_late1_typed`); arm pair `fplitbdergyaf/frlitbdergyaf` replaces the run 55 pair, previous gate frozen as `_r58a`, tests `ModelNestedFxTests.v`. Real block: nothing flips (key 14's late field 4 is not typable by `mvp_check`: applications/lambda). PA identical. See the run 58 block of `NESTED_MODEL_HANDOFF.md`.

Run 56 (2026-11-17): decision F design (repeated specialization, PLDI 2026 §3.1) and stage 1: `NestedMvpBorn.v` (born keys, fuel-free worklist structural on the environment, decidable closure check, compiler arm `mvp_compile_born` with superset lemmas), not yet read by the gate (no switch); tests `ModelNestedBornTests.v`. Real block: 0 born keys at stage 1. PA identical. See the run 56 block of `NESTED_MODEL_HANDOFF.md`.

Run 55 (2026-11-17): key 13 (`All` over guard obligations) passes the container cap on the real block (12/15 keys). The 20th switch `mvp_ax` adds an argument arm for the run 51 route E stage 1 reader (lambda over a lift, no captures). The β domain test is widened flag-free to `mvp_wfu`. New arm pair `fplitbdergya/frlitbdergya` (superset proved), freeze `_r55a`, tests `ModelNestedAxTests.v`. Keys 9, 10, 14 and `type_Conv` 8 are classified as needing decision F, a model change or a `typing` change (class (b) proposals in the handoff). PA identical. See the run 55 block of `NESTED_MODEL_HANDOFF.md`.

Run 54 (2026-11-17): after the upstream field reorder of the curried containers, keys 5, 11, 12 (`All_local_env_c`, `All_def_type_c`, `All_def_body_c`) pass the container cap on the real block. Key 11 (constructor index with `Sort.t` unfolded under a stacked lift) needed a proved internal widening of `mvp_ycv` (`mvp_ycv_upd`/`_updr`: `conv_up_up` + one delta step under the lift). No gate-text change, so no new switch or freeze; tests `ModelNestedYcvTests.v`. The remaining real-block refusals are out of scope (keys 9, 10, 13, 14, type_Conv field 8). PA identical; timings within 1%. See the run 54 block of `NESTED_MODEL_HANDOFF.md`.

Run 37 (2026-11-15): D1 (mask route), recogniser milestone: tenth flag field `mvp_lx` (off in every instance, live gate unchanged), flag-free recogniser `mvp_up_inner_u` / `mvp_keys_ul` read by `mvp_key_args_ok` behind `mvp_lx` (lifted inner occurrence `C (.. Up^m (inner occ) ..)` recognised by `mvp_iocc`); OxMono two-record lemmas proved by generated `_kxr` rewriting lemmas (11.4 s -> 5.7 s). The compiler milestone is written (scratch patch) but not committed: it slows `ModelNestedEnv.vo` to 487 s. Gate class, typing, τ, mask change and real-block measure remain. Tests `r37_up_inner_*` in `ModelNestedUxTests.v`. Details: "RESUME HERE (run 37" in `NESTED_MODEL_HANDOFF.md`.

Run 35 (2026-11-15): three capture-gate argument classes widened behind one new flag-record field `mvp_ox` (new instance `mvp_hkcusxwno_on`), each read as `if old then true else if mvp_ox then new else false`. Item 1 (elaborator, `d7e91a2bb`): `mvp_elab_coerce` lifts a type used at a lifted sort (real block key 6 argument 0). Item 2 (`7aac65b7f`): S2 leaf with index arguments checked by the lift-aware `mvp_inst_check_cvi` with the copy-side oracle (`mvp_clam0_ib`, `clamn_leaf_w`, `copy_iind_src_w`; keys 0, 2, 7 argument 0, key 4 arguments 0, 1); the live arms `fo` / `fq` (run 33 / run 34 arms at the new instance) replace `fa` / `fe` in the evaluated gate, with monotonicity proofs in the new proof-only `theories/Nested/NestedMvpOxMono.v`; run 34 gate frozen as `mvp_env_okb_n_r34` / `genv_checked_n_r34` (`mvp_env_okb_n_of_r34`, `genv_checked_n_r34_eq`). Item 3 (`d90331161`): block-free open container argument over captures at the lift-aware inference (`mvp_open_arg_ib`, `mvp_levels_xb`, `copy_arg_tgt_open_i`, `tau_open_i_typed`; real block key 9 argument 11 -- its delta is in the existing copy oracle -- and key 10 argument 10). Real block through the live path: capture gate still false (conjuncts 3, 4, 5, 6, 7, 9; 234.6 s), key 4 now accepted, failing key arguments 21 -> 14; not fixed: keys 0, 2 argument 1 (Prop leaves, decision P, plus D2 conversions), key 14 beta (model change, decision B'). Tests `r35_*` in `ModelNestedUxTests.v` and `ModelNestedPassTests.v`. `Print Assumptions` unchanged. Details: "RESUME HERE (run 35" in `NESTED_MODEL_HANDOFF.md`.

Run 34 (2026-11-15): decision E done -- the live `_n` gate computes the normalised block itself. New `theories/Nested/NestedMvpNormPassOn.v`: the block normalisation pass with the reduction-flag class as an explicit first argument (`mvp_norm_block_g nfl ..`; the old pass is its `mvp_nfl_off` instance by `reflexivity`, `mvp_norm_block_g_off`), with the soundness and transport lemmas for an input block well formed at any stable positivity criterion. Eighth alternative `mvp_nested_fe_okb` of the gate (explicit `else` after the seven older ones; refused at once without certificates): certified zeta pass when a constructor has a let-in field (let-in route (a)), pass replayed at `mvp_nfl_on` with the supplied certificates, then the run 33 capture alternatives at `mvp_hkcusxwn_on` on the normalised block; model step `nested_e_step` = capture model of the normalised block transported back by `nb_env_model_cons_tele` and `zb_env_model_cons` (composition of existing lemmas). Run 33 gate frozen by name as `mvp_env_okb_n_r33` / `genv_checked_n_r33` with `mvp_env_okb_n_of_r33` and `genv_checked_n_r33_eq`. Tests `r34_*` in the new `tests/Nested/ModelNestedPassTests.v` (accepted live, refused by `_r33`; let-in variants; refused neighbours). Real `typing` block through the live path with the run 33 certificate table: zeta `Some`, pass `Some`, output equal to the zeta of the run 33 probe block (the probe block is no longer hypothetical); the capture gate still refuses it (false, 234 s): conjuncts 0 (source shape) and 8 (deps) are now true, conjuncts 3, 4, 5, 6, 7, 9 unchanged; inlining the two let-ins of `type_Case` turns key 9 argument 11 into an open block-free compound argument and adds one failing argument of the same class (key 10 argument 10). `Print Assumptions` on the 17 public theorems unchanged (60 names). Details, tables and decisions: "RESUME HERE (run 34" in `NESTED_MODEL_HANDOFF.md`.

Run 33 (2026-11-15): one check widened behind a new switch `mvp_nx` (seventh record field, instance `mvp_hkcusxwn_on`, read by checks only), offered as a seventh alternative `mvp_nested_fa_okb` of the `_n` gate (same pretest as the fifth and sixth); run 32 gate frozen by name as `mvp_env_okb_n_r32` / `genv_checked_n_r32` with `mvp_env_okb_n_of_r32` (old accepts => new accepts) and `genv_checked_n_r32_eq` (same generated environment on an old-accepted environment). N4 at the argument side: the type of a dependent container parameter, instantiated at the earlier key arguments, gets the lift-aware alternative (`mvp_dtype_wb`: `mvp_levels_wb` + `mvp_infer_app` at `mvp_poly_inst`; soundness `copy_dtype_ok`); on the real block this removes 13 refused parameter types (keys 9, 10, 11, 12, 13). Traced first: key 9 argument 11 is NOT an N4 row -- it is the capture of the let-bound field `predctx` of `type_Case`, refused by the syntactic `mvp_cap_arg_okb` up to delta (class `type_Case` 10 / 11); the other three argument-side sites refuse no real-block row and were not widened. Tests `r33_N4_*` in `ModelNestedUxTests.v` (accepted live, refused by `_r32`, three refused neighbours). Probe generator: the certified normalisation pass `mvp_norm_block` returns `None` on the real block (certificates replayed at `mvp_nfl_off`, two let-in fields), so the standard scratch probe block `md_s` is built by the text of the pass at `mvp_nfl_on` keeping the let-ins (equal to run 32's `md_n2`; recipe in the handoff); the 6 `lift_sorting` levels are declared in the global universe set of the elaborated environment (membership test). N2 (nested occurrence inside a copy): designed against two real-block probes, not implemented -- three mechanisms (M1 lifted inner occurrence under lambdas as a key argument, existing proof structure, size of C3; M2 key enumeration closed under copy fields, new architecture; M3 arity lift through the fixed-field table, feeds M2); no mechanism alone clears a real row. Real `typing` block re-measured at the new instance on `md_s`: still refused, every conjunct value and per-key part as in run 32, whole capture gate false in 233.3 s (238.2 s). Remaining rows: D1, D2, N2 (M1/M2/M3), N3, S2 leaf, lift placement, `type_Conv` 8, `type_Case` (now including key 9 argument 11), `type_Proj`. Clean build 608 s (607 s), files edited or downstream within 1.3% apart from the new tests (`ModelNestedUxTests.vo` +1.65 s; old sentences unchanged per sentence); PA10 60 names, identical output. RESUME HERE is the run 33 entry of the handoff. Handoff: "run 33".

Run 32 (2026-11-14): three local widenings of checks behind one new switch `mvp_wx` (sixth record field, instance `mvp_hkcusxw_on`, read by checks only, never by the compiler), offered as a sixth alternative `mvp_nested_fw_okb` of the `_n` gate (`if .. then true else ..`, same pretest as the fifth); run 31 gate frozen by name as `mvp_env_okb_n_r31` / `genv_checked_n_r31` with `mvp_env_okb_n_of_r31` (old accepts => new accepts) and `genv_checked_n_r31_eq` (same generated environment on an old-accepted environment). D4: capture lists of two occurrences of one key are compared up to the binder name (`mvp_binder_eqwb`: relevance, sort and type still compared; `mvp_caps_eqb`, `mvp_binders_sim`, `mvp_caps_okb_spec` now concludes equal sorts and types). N4: the capture telescope and the key-index clause get a lift-aware alternative (`mvp_levels_wb`, an oracle-free level test with application and lift cases, and `mvp_check_app` / `mvp_ctx_check_cv` at `mvp_poly_inst`; `mvp_cap_binder_wb`, `mvp_cap_tel_wb`, `mvp_copy_ix_wb`, `mvp_copy_indices_wb`). N1: no check changed; the 6 extra levels of the normalized `typing` block come from the unfolding of `lift_sorting` in 8 fields, and the 54-against-48 mismatch was an artifact of the probe block, whose `cstr_type`s were stale; the certified pass `mvp_norm_ctor` rebuilds `cstr_type` from the normalized arguments, and with in-step constructor types the level set covers every key instance, key argument and capture binder. Tests `r32_D4_*`, `r32_N4_*`, `r32_N1_in_step` in `ModelNestedUxTests.v` (accepted live, refused by `_r31`, refused neighbours). Real `typing` block re-measured at the new instance: still refused; `mvp_caps_okb` now true, key-index clause true for keys 11, 12, 13, no capture binder fails; whole capture gate false in 236.1 s on the run 31 object (235.9 s before). Remaining rows: D1, D2, N2, N3, S2 leaf, lift placement, one N4-like argument site (key 9 argument 11), `type_Conv` 8, `type_Case`, `type_Proj`. Clean build 607 s (610 s), pre-existing files within 3% in the clean build or when re-timed alone, apart from added sentences (`NestedMvpInfer.vo` +0.3 s alone, 0.2 s of it the new sentences; `ModelNestedUxTests.vo` +3.9 s of new tests); PA10 60 names, identical output. RESUME HERE is the run 32 entry of the handoff. Handoff: "run 32".

Run 31 (2026-11-14): D3 done by option (ii), no rule widened, no compiler or elaborator change. New `theories/Nested/NestedMvpShare.v`: shared variants of the compiler pieces (originals and copies) that take the keys and a per-key captures table as values (`mvp_caps_tbl`, `mvp_caps_of`, `mvp_*_sh`, record `mvp_shared`, `mvp_share` computing keys, captures, originals, copies and the compiled block once), each proved EQUAL to the existing definition, which stays textually unchanged (`mvp_share_keys`, `mvp_share_caps`, `mvp_share_origs`, `mvp_share_cps`, `mvp_share_mt`, `mvp_share_caps_okb`). `NestedMvpTarget.v`: `_mt` twins of the 22 capture / beta checks that read the compiled block, equal to the originals by reflexivity. New `theories/Nested/NestedMvpShareChecks.v`: `mvp_container_capb_sh`, `mvp_copies_recb_sh`, `mvp_copy_capb_sh`, `mvp_copies_validb_sh` with `X_sh (mvp_share ..) = X`. Gate: `mvp_nested_cap_okb` evaluates through `mvp_share`; `mvp_nested_cap_okb_r30_eq : mvp_nested_cap_okb rest kn md = mvp_nested_cap_okb_r30 rest kn md`; the run 30 gate is frozen as a 46-definition `_r30` tower with `mvp_env_okb_n_r30_eq` and `genv_checked_n_r30_eq`; no statement of an existing lemma changed, proofs rewrite with the equation first. `Print Assumptions` unchanged (17 theorems, 60 names). Timings: clean tree 610 s (645), `ModelNestedEnvTests.vo` 296 -> 116 s, `ModelNestedUxTests.vo` 56 -> 13 s, `ModelNestedZetaTests.vo` 25 -> 12 s, `ModelNestedEnv.vo` +0.9%, `NestedMvpTarget.vo` +0.8%. Real `typing` block (`md_n`, `mvp_hkcusx_on`): every conjunct answers; `mvp_copies_validb` 3405 -> 164 s, `mvp_copies_recb` 1652 -> 158 s, `mvp_copy_capb` no answer in 5400 s -> 171 s, whole gate `false` in 236 s; the block is still refused (conjuncts 0, 3, 4, 5, 6, 7, 8, 9; in conjunct 7 only key 8 of 15 passes). Diagnosis only: all 7 invalid copy constructors have one cause (a fixed copy field that is a nested occurrence of another container on the block, N2); the level set of the normalized block misses levels of its constructor arguments (N1); open compound terms as key / beta arguments (N3); capture-binder and key-index checks use the pre-lift level test and inference (N4); D1 also blocks keys 1, 3, 6, 7; D4: no lemma uses the name of a capture binder. Awaiting decisions D1, D2, D4, N1-N4. Handoff: RESUME HERE at the top.

Run 30 (2026-11-14): S2 done end to end behind a fifth flag `mvp_sx` (instance `mvp_hkcusx_on`, switch `mvp_ssw := if mvp_sw then mvp_sx else false`, so every earlier instance keeps its text). A fixed copy field whose key-specialised type is a lift of an occurrence of the target is compiled to its body at the lift source sort (`mvp_up_ref`, `mvp_s2b`, `mvp_fix_red_b`); gate: third alternative `mvp_s2_arg_mb` of `mvp_arg_capb` and key-level check `mvp_s2_keys_okb` (sort chain, relevance, index-free container, late fields); typing and model of the stripped field; fifth alternative `mvp_nested_fs_okb` of `mvp_env_okb_n`, evaluated only when the first four refuse and behind the syntactic pretest `mvp_s2_preb`; run 29 gate frozen (`mvp_env_okb_n_r29`, `mvp_env_okb_n_of_r29`, `genv_checked_n_r29_eq`). Run 29 loose end closed (`mvp_sw = false` and dispatcher = old recogniser at the four other instances). Tests in `ModelNestedUxTests.v`: seven shapes such as `prod up_nat (Up T)` accepted, refused by the run 29 and run 27 gates and with the switch off; six neighbours refused. Compile times within +2.2% of run 29 for every file except `ModelNestedUxTests.vo` (+9.6%, the new tests). Measured, not fixed: D2 (the late check never reads the conversion table, so all 13 delta refusals remain; with a conversion-aware late check 11 of 13 would still remain: applied-constant delta and lifts under `list`), D3 (`mvp_key_caps`, a whole-block scan of 7-12 s, is re-evaluated 163 times where 15 would do; about 25 min for the copies). Real block: vector unchanged; the new key-level check holds for all 15 keys and S2 makes four copy constructors valid (`pair` of the `prod` copies of keys 0, 2, 4, 7: 12 of 23 valid before, 16 after); new findings: `mvp_caps_okb` fails on one capture binder name (`sA` vs `s1`), 7 of 23 copy constructors are still not valid, and the S2 arm of the capture check is stopped at the leaf by the index arguments of the occurrence. Handoff: RESUME HERE at the top.

Run 29 (2026-11-14): S3 done under the switch `mvp_ux` (decision (b)). Flag-free widened recogniser (`mvp_up_direct`, `mvp_ux_arg`, `mvp_inner_occ_u`, `mvp_keys_up`) reached by the compiler through boolean dispatchers at `mvp_sw := mvp_kx && mvp_ux`; fourth alternative `mvp_nested_fu_okb` of `mvp_env_okb_n` at `mvp_hkcux_on`, evaluated only when the first three refuse; run 27 gate frozen (`mvp_env_okb_n_r27`, `mvp_env_okb_n_of_r27`, `genv_checked_n_r27_eq`). Tests in `ModelNestedUxTests.v`: `sigT nat (fun k => prod (T k) (ctxbox .. k))`, the swapped product and the closed index are accepted, refused by the run 27 gate and with the switch off; three neighbours refused. S2 (lifted direct occurrence) is recognised but still refused: the compiler/gate arms stripping the lift are not written. Compile times within +4.2% of the `8af2b8fdf` baseline for every file (`ModelNestedEnv.vo` 105 s -> 53 s). Real block: only `type_Conv` 8 fails at field level; remaining refusals are the literal copy-sort test on four `prod` fields, the conversion-free late check on premises after an occurrence, the old `ctx_inst`/`All` leads, and compile time (about 30 min for the copies of the 15-key block). Handoff: RESUME HERE at the top.

Run 28 (2026-11-14): stage 1 of S2, an inert flag `mvp_ux` (fourth field of `mvp_hxf`, false in every existing instance, new unused instance `mvp_hkcux_on`); no gate change. S2/S3 measured in a scratch copy with a widened recogniser: S3 (open block-free argument of an inner container under the λ) is a recogniser-only gap; S2 (lifted direct occurrence) additionally needs a `tUp`-strip in the compiler and a gate arm for a lifted target reference. On the real normalized block the widened recogniser leaves only `type_Conv` 8 at field level. Handoff: "run 28".

Item 3, run 14 stage 3 (2026-11-11), investigation only: option (b) for (K') (typing key arguments from the source
`on_cargs`) needs typing strengthening from `params ,,, earlier fields` to `params ,,, captures`, and the fork has no
strengthening lemma. Without it, (b) only covers a container field that is the first argument (synthetic M2, not M3,
not the real block). Waiting on a decision between (a) `mvp_infer` with tLambda/tCase, (b0) the restricted form, and
proving strengthening. Handoff: "run 14 stage 3".

Item 3, run 14 stage 2 (2026-11-11): (K) recognizer done. The opaque lambda key `mvp_opq_arg` is part of
`mvp_key_arg_x`; the old form is frozen as `_r13`. Opaque M2 now fails only at `mvp_copies_validb`, which
needs ι-normalization, and at `mvp_args_capb`, which is blocker (K'): no checker can type a lambda/`match`
key. Waiting on a decision between extending `mvp_infer` and source typing. Handoff: "run 14 stage 2".

Item 3, run 14 stage 1 (2026-11-11): (X) done. A β copy field may have a closed argument, checked by the oracle
`mvp_xokb` (closed, universe-free, `mvp_check` against a domain inferred to be a sort). The oracle is cap-gate
only; the old forms are frozen as `mvp_beta_*_r13`. On the model side, `tau_icopies_certb` takes `xok`, and
`tau_xok_mem` proves membership. β-M2 (`zbox (fun _ => T)`) is accepted (tests `r14_X_key`, `r14_X_M2beta`).
Handoff: "run 14 stage 1".

Item 3, run 14 stage 0 (2026-11-11), measurement only: synthetic M2 (`zbox P := zb : P O`) is blocked by
(K) the key recognizer refusing an opaque lambda key and (X) `xok` hardwired to false (β argument `O`), and
copy-field normalization also needs new arms in the model certificate checkers. Waiting on a scope decision.
Handoff: "run 14 stage 0".

Item 3, run 13 stage 2 (2026-11-11): M1 passes under `_n` (β-redex to `tUp (m_prod nat (m_sigT nat (fun _ => T)))`,
norm then strip, test `r13_M1`). M2/M3 need copy-field normalization in the compiler (not started); side item
(ii) not started. Handoff: "run 13 stage 2".

Item 3, run 13 stage 1 (2026-11-11): (U) DONE under `_n`/`_nu`: a lift `tUp s s' X` around a container
occurrence is dropped by a pass after normalization (`NestedMvpStripPass.v`), field compiled at sort `s`; new
gate arm `mvp_nested_strip_okb`, previous targets proved unchanged (`genv_checked_n_r12_eq`). Handoff: "run 13 stage 1".

Item 3, run 12 stage 2 (2026-11-11): full chain green on `e700e90f4` (known stale positivity-test check only);
(U) not started, obstruction (no lift constructor in `nested_field_view`) and decision recorded. Handoff: "run 12 stage 2".

Item 3, run 12 stage 1 (2026-11-11): (D) DONE. Dependent container telescopes (`m_sigT nat (fun _ => T)`, also
nested inside another container) are accepted: each key argument is checked against the parameter type
instantiated by the earlier arguments (`mvp_dargs_capb`, gate `old || new`). Restriction: an earlier argument
occurring in a later parameter type must be closed and block-free. Handoff: "run 12 stage 1".

`ModelRealizedEnvironment.v` proves typing/conversion soundness and conditional
consistency for an explicit semantic environment satisfying the full model
contract. Successful emission reading constructs that contract for the ordinary
target and yields target consistency. Constructing it for arbitrary nested
**source** environments, or proving a source typing translation, remains open;
the public `only_supported` source-consistency boundary is unchanged.

`ModelNestedPolynomialRealization.v` generalizes the completed-copy equality
from List to ordinary singleton, monomorphic containers with one Type0 parameter
and arbitrary constructor lists of parameter/self fields. Source closure and
leastness follow from the ordinary source model; target leastness and parameter
smallness follow from the completed mutual model. Constructor and case
coherence are also proved. Its entry point constructs the target model from
actual emissions. A four-constructor branching regression exercises repeated
recursive fields and parameters after recursive fields through automatic
catalog extraction and actual compilation. General composition through nested
source recipes and earlier nested-environment realization remain open.

`ModelNestedFiniteAlgebra.v` now derives the constructor algebra, induction and
least fixed point of actual completed target families from the ordinary model.
It also proves leastness for selected copies while freezing the other families
at their completed interpretations. `ModelNestedMutualListTests.v` applies this
to the emitted Tree/List target and proves that its List copy equals original
List applied to completed Tree. The final theorem constructs the target model
from actual emissions over an ordinary modeled List environment. Constructor
and branch coherence, node beta and nested induction are proved. Automatic
source correspondence for arbitrary catalogs and realization of earlier nested
containers remain open.

`NestedFiniteTarget.v` and `NestedFiniteTargetReading.v` now turn successfully
read compiler output into an ordinary checked mutual block, with general
proofs of typing and supported/plain membership. The backend covers relevant,
direct nullary family fields in monomorphic Type0 families, without parameters
or indices. Reading preserves exact constructor annotations, labels, family
numbers and every emission; failed outputs are rejected rather than discarded.
`ModelNestedFiniteTarget.v` derives target wf/`env_model` and completed-family
smallness. Actual automatic Rose/Box and recursive List emissions exercise this
path, replacing handwritten target-checking obligations. General source
realization and broader target syntax remain open; source acceptance is unchanged.

`ModelNestedCompletedMutual.v` supplies the generic completed-copy fixed-point
bridge following Appendix E. `ModelNestedMutualRealization.v` derives universe
membership of completed informative families from the ordinary target model
and supplies unary-container realization lemmas. `NestedMutualBoxTests.v`,
`ModelNestedMutualBoxTests.v`, and `ModelNestedMutualGuardRepairTests.v` validate
target checking, original-container equality, computation, induction and
recovery of the exact value excluded by the old interpretation. The generic
bridge retains an explicit original-container equation at completed Main;
it does not yet derive all such equations from the automatic catalog.

The observation-based continuation avoids treating syntactic context
strengthening as a prerequisite for every mutual encoding.
The current generalization also retains source result-index constraints when
sharing observed fibres. `ModelNestedExpandedSource.v` proves that original
checked constructor observations factor into material field membership and a
computed result guard; `ModelNestedExpandedGuards.v` derives the guard's
recursive-interpretation independence from finite generic positivity.
`ModelNestedGuardedSignature.v` uses constrained reachable W-bounds, whose
injectivity obligation applies only to admissible source nodes. These results
avoid context strengthening and arbitrary choice of tree representatives.
`ModelNestedUniformCandidates.v` additionally derives soundness for uniform
prefix restrictions of bounded candidates and connects source abstraction to
constructor observations. Its locality theorem uses staged comparisons; the
older completed-environment opening witness still needs a transport theorem.
These developments do **not** yet extract the complete signature or its
obligations from arbitrary eligible blocks. The current proof boundaries and regression scope
are recorded in [the continuation handoff](NESTED_MODEL_HANDOFF.md).

`NestedObservationMutual.v` proves fixed-point transport and nested/mutual
correspondence along a possibly noninjective, nonsurjective observation map.
`ModelNestedObservedCapture.v` derives a bounded recursive model for the
primitive-projection capture shape. `ModelNestedProjectionMutual.v` connects
it to the actual capsule/family/outer/tree metadata: the original tree
constructor denotation has a small fixed point with the observed mutual
values, and induction follows the original recursive payload. The direct
`Box (f 0 * Source)` encoding in `NestedObservedEncodingTests.v` has both
kernel-checked round trips. These are a reusable semantic bridge and a
completed projection-case calculation, **not** a general eligible-block
model extension. See [the current handoff](NESTED_MODEL_HANDOFF.md#observation-based-mutualization-current-continuation)
for the remaining source-derived signature and global-model obligations.


`NestedCompositionalOpening.v` additionally preserves nested source fields such
as `Box self`. It builds source operators over previously certified containers,
while keeping self references active and recursively specializing structured
actuals. Source preservation, binder transport and a sufficient registered-view
exposure theorem are proved with ordinary guard checking. Rose-over-Box tests
reopen the original source expansion, expose arbitrary-depth Rose towers with
exactly two copies per layer, and emit the previously checked three-family
metadata; the actual emitted observations inherit its covariance. The staged
catalogs are explicit, and this owner-closed, single-uniform-parameter interface
does not yet derive the general dependent source translation or model bounds.

`NestedSourceExtraction.v` derives the compositional source certificates from
original constructor metadata for the monomorphic, unindexed, one-parameter
fragment. It recognizes parameter, uniform self and unary nested fields,
proves source abstraction and instantiation, and preserves the recorded count.
Box/List/Rose regressions cover extraction; automatically extracted Rose emits
the same checked mutual target and inherits its observation covariance.
Unsupported shapes return `None` from this reader without changing production
acceptance. Automatic catalog construction for this fragment is described
below; broader dependent sources remain open.

`ModelNestedExtractedFixedPoint.v` connects extracted source observations to
actual recursive `blockΨ` for every candidate, then to its invariant and
ordinary predicate least-prefixed points. The recursive `ind_of` theorem
retains the value-universe guard. It is instantiated for List and Rose,
including `Box self`, without assuming an existing nested-source model.
The predicate bridge uses candidate extensionality and valuation invariance;
it does not assume monotonicity or assert arbitrary-operator unfolding.
This still retains the source parameter/index family. Identifying that
operator with the finite emitted mutual operator, proving general target
bounds/typing and extending consistency remain unfinished.

`NestedEnvironmentCatalog.v` now derives metadata and stages automatically from
the source environment and recorded counts for that fragment. New operators
close over the strictly earlier catalog. `NestedCompositionalShape.v`,
`NestedCatalogShape.v`, and `NestedCatalogCompilation.v` prove nullary field
shape through opening, numbering, descendant copies and actual emission,
under explicit empty-capture/count-one compilation conditions.
`ModelNestedCatalogCompilation.v` derives joint covariance and actual block
monotonicity from that shape, without a second positivity check.
`ModelNestedSourceExtraction.v` separately preserves actual source constructor
membership as extracted observations under a fresh-marker alias, without
assuming a model of the nested source. These are still separate from the
whole-block source/mutual fixed-point equivalence, bounds and model-extension
theorem; that central integration remains unfinished.

The `nested-inductive-set-model` development follows the specialization encoding
of Lamiaux, Forster, Sozeau, and Tabareau, *Nested Inductive Types: Justified and
Usable Nested Inductive Types in Lean and Rocq*, §3.1
([DOI](https://doi.org/10.1145/3808322),
[author manuscript](https://hal.science/hal-05366368v2/document)).
It provides a semantic foundation and a concrete rose-tree model; the existing
PCUIC consistency theorem's supported fragment has **not** been extended yet.

The [continuation plan and handoff](NESTED_MODEL_HANDOFF.md) identifies the next
proof obligation, completion gates, source entry points, and verification setup.

For a main constructor operator `F` and a container constructor operator `G`,
the nested interpretation is

```
Container(X) = μ Y. G(X, Y)
Nested       = μ X. F(X, Container(X))
```

Specialization makes the container a second mutual component:

```
(Main, Specialized) = μ (X, Y). (F(X, Y), G(X, Y))
```

[`NestedFixedPoint.v`](theories/Nested/NestedFixedPoint.v) proves that
`Nested = Main` and `Container(Nested) = Specialized` pointwise, together with
simultaneous induction. Both operators must be monotone; this obligation is
explicit. The proof uses SProp-valued predicates and introduces no axioms.
Indices of both components are arbitrary fixed sets, so they can represent the
nonrecursive variables captured by a nesting parameter as well as ordinary
container indices. This does not permit indices whose types depend on the new
recursive family.

[`ModelNested.v`](theories/Nested/ModelNested.v) realizes the equivalence as equality of
indexed sets under a closed, universe-small mutual bound. Such a bound is the
interface to the existing mutual W-type construction; the module does not assume
that every syntactic nested declaration supplies one.
[`ModelNestedFamilies.v`](theories/Nested/ModelNestedFamilies.v) proves that the indexed
predicate representation agrees with the existing `ModelRecursive.lfp_fam`.

[`ModelNestedSupportedSlices.v`](theories/Nested/ModelNestedLawfulSlices.v) derives
lawful uniform-prefix specialization for existing supported/plain singleton
containers, discharging monotonicity and fibre-bound premises from checked
metadata and the existing relevant-block model. Its Box regression derives the
source certificate from checked constructor typing. Staged certificates remain
explicit in the general theorem; simultaneous signature extraction for arbitrary
new nested blocks and the consistency-fragment extension remain unfinished.

[`ModelNestedRose.v`](theories/Nested/ModelNestedRose.v) proves the paper's rose-tree/list
example concretely. For any label set `A ∈ 𝕍 n`, `rose_set_model` constructs tree
and list sets in **the same** `𝕍 n`. Their memberships agree with the nested and
mutual fixed points, and the list set is the ordinary semantic list construction
applied to the resulting tree set. List copies preserve the existing local
constructor tags and encoded argument tuples. `rose_induction` provides the
nested induction rule; the empty node and a node with two leaves are checked
examples. A small bound is constructed from finite pairing stages, using the
existing countable-union lemma factored into
[`ModelCountable.v`](theories/Core/ModelCountable.v). `ModelW` reuses that lemma.
No excluded middle, choice, or additional set-theoretic assumption is introduced.

[`ModelNestedSignature.v`](theories/Nested/ModelNestedConstructorErasure.v) now derives the small
mutual bound from `ModelW.W_bound_gen`. Its signature describes constructor
kinds, nonrecursive data, dependent child domains and indices, and the existing
constructor-value function. The usual smallness, extensionality, and
within-family injectivity obligations remain explicit; monotonicity and the
closed bound are proved. `specialized_signature_set_model` constructs both
families in the requested universe, proves constructor closure, and identifies
the container family with the original container operator applied to the new
main **sets**. Only family names are tagged to separate the mutual components;
constructor values are unchanged by this semantic signature construction. This supports signatures after specialization,
not a theorem that arbitrary PCUIC positivity certificates supply such signatures.

[`ModelNestedPaths.v`](theories/Nested/ModelNestedPaths.v),
[`ModelNestedPathBound.v`](theories/Nested/ModelNestedFibres.v), and
[`ModelNestedFibres.v`](theories/Nested/ModelNestedFibres.v) remove the global-small-kind
requirement for finite indexed signatures. A path stores constructor/position
tags and small local data, and decodes its family index separately. The decoded
index can be an arbitrarily large set. Reachable paths at each depth are small;
`ModelW.W_bound_nat` then supplies a closed bound for each path. Intersecting these
bounds through least-fixed-point induction proves that each valid family fibre
is small, without choosing a bound function over all root indices.

The resulting family satisfies its full constructor equation and induction
principle. Local data/domain smallness, value smallness/extensionality,
within-fibre injectivity, and preservation of a valid-index predicate remain
explicit signature obligations. `nested_fibre_guard_irrelevant` proves that
restricting the bound construction to this invariant predicate does not change
the **unrestricted** least fixed point at valid indices. This permits separate
bounds for reachable small copies without bounding unrelated larger families.
Constructor values are supplied by the signature, so administrative indices do
not have to be encoded in values. These results provide semantic bounds; they do
not derive the signature or its obligations from arbitrary PCUIC declarations.

[`ModelNestedFibresTests.v`](tests/Nested/ModelNestedTelescopeTests.v) checks a recursive
family whose administrative index changes to its powerset at every edge, even
starting above the value universe. It also constructs all captured-type box
fibres in one universe and characterizes their values exactly as the tagged
single-field tuples. The latter uses only smallness of each captured type, not
smallness of the collection of all possible captured types.

[`ModelNestedStratified.v`](theories/Nested/ModelNestedStratified.v) connects the
reachable-fibre bounds to nested/mutual specialization when original and copy
families have different value-universe levels. Original and container indices
may have different Rocq types; their encodings as sets need not be small. Each
family supplies its universe level and validity at that cutoff. Local signature
obligations must hold at each cutoff, and validity must be preserved along
recursive children. No universe level is decoded from a semantic set index.

The construction gives explicit main/container sets, constructor closure, and
simultaneous induction. The main sets realize the nested least fixed point;
the container sets realize the ordinary container least fixed point instantiated
at those **actual main sets**. Their smallness bounds use each family's own
level. Pointwise uniqueness shows that choosing different valid bounds does not
change those source equations' realization, without function extensionality.
This is still a semantic-signature theorem: extracting its operators and local
obligations from arbitrary checked PCUIC declarations remains open.

[`ModelNestedStratifiedTests.v`](tests/Nested/ModelNestedTelescopeTests.v) supplies
all obligations for two alternating recursive families with a captured small
type and an unrestricted administrative key. Each edge replaces the key by its
powerset. The model places the main family in `𝕍 (S n)` and the container family
in `𝕍 n`, identifies the ordinary container at the main sets, and checks a leaf
and calls in both recursive directions. The bounds need not be minimal; the
local validity and value-smallness premises justify every recursive edge.

[`ModelNestedTelescopeSignature.v`](theories/Nested/ModelNestedTelescopeSignature.v)
extracts finite signature data from PCUIC constructor-field telescopes. It uses
the existing `ModelRelBlock` decomposition into nonrecursive data and recursive
children: `tset` supplies data, `domw` recursive domains, `cargw`/`cbw` child
indices, and `merge` the original field tuple. Captured parameters remain in the
family assignment and are not encoded as constructor fields. Local smallness,
child validity, extensionality, and within-family injectivity are derived from
positive field shapes, semantic local typing, the trivial recursive base
interpretation, and constructor-tag injectivity within each family.

A guard restricts data to constructors of the current family. Its smallness
proof bounds only admissible telescopes; it does not assume that other
families' data are small at this cutoff, decide the guard, or select a bound.
`telescope_checked_local_typing` derives the local typing premise from checked
field-sort judgments, sort bounds, and typing/conversion soundness in the
arities environment, with explicit bottom-value and recursive-index validity
premises. `telescope_source_constructor_step` uses recursive-field independence
and source telescope satisfaction to construct a signature step with the
**same source constructor value**.

Result-index constraints are retained as a predicate on the reconstructed
actual fields. The unconstrained signature is only a universe bound.
`stratified_suboperator_set_model` and `telescope_selected_nested_set_model`
realize the constrained operators, including the ordinary container fixed
point at the actual main sets. The forward source-step theorem includes this
result predicate.

[`ModelNestedTelescopeReconstruction.v`](theories/Nested/ModelNestedTelescopeReconstruction.v)
proves the converse under explicit semantic reconstruction premises.
`telescope_recompose` rebuilds a source-satisfying telescope from signature data
and recursive children, handling lets and recursive-field independence.
`telescope_source_selected_equation` identifies the source and selected
constructor operators, including their result predicates and unchanged values.
Recursive children must belong to the source's bounded recursive fibres.
For function fields, codomain values must stay within the annotated product
universe; the whole codomain fibre need not itself belong to that universe.
Propositional product annotations instead require the empty proof value in
each codomain. `recursive_rebuild_typed` derives readiness for relevant spines
from typing/conversion soundness and satisfied contexts.

[`ModelNestedTypedReconstruction.v`](theories/Nested/ModelNestedTypedReconstruction.v)
derives readiness for typed recursive fields ending in informative families,
including propositional product annotations. This case uses the semantic
incompatibility between a universe and the universe of propositions, followed
by product semantics; it never evaluates a proof body. The informative-family
premise follows from a well-formed environment and the existing `rel_block`
condition. `recursive_checked_telescope_ready` derives the telescope readiness
certificate from checked field sorts and the existing recursive-field shape
condition. `telescope_checked_selected_source_step` consequently obtains the
reverse source step without a separate reconstruction-readiness premise.
`telescope_checked_source_selected_equation` combines this with forward
decomposition to identify the two constructor operators, retaining their
result constraints and constructor values.
Typing/conversion soundness for the candidate-family interpretation and
recursive-child correspondence remain inputs to this result.

[`ModelNestedTypedReduction.v`](theories/Nested/ModelNestedTypedReduction.v),
[`ModelNestedMarker.v`](theories/Nested/ModelNestedTypedReduction.v), and
[`ModelNestedAbstraction.v`](theories/Nested/ModelNestedTypedReduction.v) give semantics
for the fresh-marker abstraction itself. Positivity reductions are justified
through typed conversion, using the existing well-formedness and
normal/neutral injectivity premises. The marker interpretation restores the
fixed parameter prefix, preserves the residual arguments, and matches the
exact inductive and universe instance. Lifting formal parameters under binders
preserves their enclosing values; newly bound values do not become captures.
`nested_abstraction_interpretation` handles the complete abstraction tree,
including products, lambdas, foreign applications, and reductions. Only the
original source is required to be typed. The symbolic target is interpreted in
the alias environment, not assumed to be a declared inductive. The modeled
wrapper derives conversion soundness from the existing environment model.

[`ModelNestedInstantiation.v`](theories/Nested/ModelNestedTypedReduction.v) carries
this equality through universe instantiation and actual-argument substitution.
It obtains instantiated source typing from the original checked declaration
and a consistent instance. Actual arguments must omit the fresh marker, and
their semantic substitution must satisfy the source parameter context.
`nested_declared_abstraction_instantiated` then equates the fully instantiated
source and abstracted constructor in the corresponding alias interpretation.
Tests cover changed residual arguments, exact name/instance matching, binder
capture avoidance, and a checked box source before and after instantiation.
[`ModelNestedConstructorObservation.v`](theories/Nested/ModelNestedConstructorObservation.v)
observes constructor fields and result arguments directly: assumptions consume
values and check membership, definitions extend the assignment without consuming
values, and conclusions compare the interpreted result arguments. Its telescope
equation is exactly field count, `tsat`, and result matching; its source equation
uses the existing `ctor_fits`. Substitution and constructor-shaped positivity
reduction preserve these observations.

[`ModelNestedConstructorAbstraction.v`](theories/Nested/ModelNestedConstructorAbstraction.v)
proves that fresh-marker abstraction preserves those witnesses, removes exactly
the fixed parameter prefix from results, and keeps residual parameters and
indices. It derives domain interpretation from typed source abstraction and
transports alias assignments under binders. The symbolic output is not assumed
typed. Modeled, actual-substitution, and consistent-universe-instance versions
are provided. For assumption-only source parameters,
`nested_constructor_abstraction_fits` identifies actual `ctor_fits` with the
abstracted observation; `nested_abstraction_container_observation` lifts this
through all constructor alternatives to existing `ind_sem` membership. It
preserves constructor numbering and `ctor_val`, including propositional values.
The latter theorem carries source typing/abstraction evidence for each original
constructor and retains the satisfying-valuation/context premises.

Eleven regressions cover a defined field, rejection of an extra argument,
result matching, zeta, telescope semantics, checked box abstraction, fixed and
residual parameters, actual instantiation, and existing container membership.
The instantiated bridge also covers parameter definitions; the supplied-residual
and modeled-opening results below compose it with the actual container
interpretation. Recursive-family realization and generic opening across an
entire checked block remain separate; these results do not extend the production
model.

[`ModelNestedGenericObservation.v`](theories/Nested/ModelNestedGenericObservation.v)
relates generic constructor observations to fully instantiated source
constructors. Residual parameter values are consumed by the generic telescope,
checked against their domains, and retained in result matching, while `ctor_val`
encodes only the original fields. Residual telescope satisfaction follows from
the instantiated smashed source context, using source typing and marker
freshness to transport it into the alias interpretation. Thus
`nested_generic_container_source` gives an equivalence with actual `ind_sem`
membership, including parameter definitions, without a separate residual
satisfaction premise. `nested_source_parameters_fit` derives the model's
`pars_fit`, and `nested_modeled_generic_application` reaches membership in the
interpretation of the actual `tInd` application.

[`ModelNestedModeledOpening.v`](theories/Nested/ModelNestedModeledOpening.v) derives the
source scope, parameter-count metadata, and original-constructor typing needed
by that equation from a well-formed modeled declaration. Its
`nested_modeled_generic_opening` retains declaration lookup, informative-body
metadata, consistent universes, marker freshness, source abstraction witnesses,
actual-argument count/absence, and valuation/context satisfaction. It assumes no
target typing. `nested_typed_generic_opening` instead takes ordinary typing of
the original parameter arguments, including parameter definitions. It derives
argument counts, fresh-marker absence, and satisfaction of the instantiated
smashed context using typing soundness and parameter-let semantics.
`nested_typed_application_opening` starts with typing of the complete source
inductive application: inversion supplies universe-instance consistency and the
typed parameter prefix, while the remaining arguments stay as result indices.
Only satisfaction of the caller's ordinary source context remains. Six
regressions exercise fixed/residual parameter-alias opening, typed parameter and
complete-application entry points, and concrete constructor values.

`nested_modeled_opening_operator` and `nested_modeled_opening_lfp` transport this
equation when the local assignment depends on a recursive predicate. Source
parameter-context satisfaction is retained as an admissibility guard on both
operators; proving that guard uniformly for a newly constructed recursive family
is a surrounding-block obligation. These are pointwise and least-fixed-point
equalities, not a claim that arbitrary generic operators are monotone or that
`only_supported` has been extended.

[`ModelNestedRecursiveOpening.v`](theories/Nested/ModelNestedRecursiveOpening.v)
connects generic opening to `gAr`, the interpretation used while constructing a
recursive block. The old modeled prefix determines every existing container;
agreement on its declared names transports parameter fitting and constructor
semantics into the changed interpretation. The new recursive family is not
assumed to satisfy an environment-model equation. Its universe invariance and
small fibres supply the existing arities typing/conversion theorem, with
structural guard obligations derived from kernel checks. Source declaration
checking also constructs the well-formed modeled arities-only stage through
`nested_recursive_stage_model`.

`nested_recursive_generic_opening` accepts typed original parameter arguments,
including definitions; `nested_recursive_application_opening` obtains those
arguments and universe consistency from typing of the entire application.
Both preserve constructor values, residual parameter observations, and result
indices. Six regressions change the recursive fibre between empty and singleton,
open an existing parameter-alias container at the new recursive type, and
transport an actual constructor value. The proofs require the smallness and
invariance obligations of the candidate recursive family; they do not derive
those obligations for arbitrary compiled blocks, nor replace the production
positivity criterion or extend `only_supported`.

[`NestedUniformTelescope.v`](theories/Nested/ModelNestedUniformTelescope.v) and
[`ModelNestedUniformTelescope.v`](theories/Nested/ModelNestedUniformTelescope.v) connect
partial parameter instantiation to source constructor semantics. Supplying the
residual actuals recovers the fully instantiated field context and result terms,
including dependencies and local definitions. Field satisfaction, result-index
matching, and the constructor's field tuple are preserved. The theorem
`nested_uniform_model_constructor_fits` uses the existing `ctor_fits` predicate;
`nested_uniform_container_membership` identifies the corresponding generic
constructor relation with membership in `ind_sem`, retaining `ctor_val` for both
propositional and ordinary constructors. It assumes a universe-respecting global
interpretation, scoped source parameters/fields/indices, and the stated parameter
substitution. Reversed actuals give that substitution for assumption-only
parameter contexts; `nested_uniform_parameter_substitution` also constructs it
for smashed contexts. The parameter-let extension below connects this to original parameter definitions.
Constructor-field lets are covered directly.

`nested_uniform_existing_container_lfp` lifts this pointwise equation to the
least fixed point of the existing container operator. These results use the same
global interpretation on both sides. The fresh-marker abstraction equations
above supply a separate interpretation change; their composition with these
constructor-fitting and fixed-point equations remains to be proved.
The regressions cover dependent fields/results, a field definition, changed
residual values, zero/full uniform prefixes, rejected result-index mismatches,
and membership in the existing constructor-set model.

[`NestedParameterLetInstantiation.v`](theories/Nested/NestedParameterLetInstantiation.v)
and [`ModelNestedParameterLets.v`](theories/Nested/ModelNestedParameterLets.v) remove
the assumption-only-parameter restriction from that bridge. They prove that
expanding parameter definitions commutes with field/result substitution and
with constructor-telescope decomposition. The resulting generic relation agrees
with the original parameter environment, `ctor_fits`, and `ind_sem`; defined
parameters and defined fields remain absent from the encoded argument tuple.
`nested_parameter_lets_computed_membership` computes the expanded substitution
using the kernel's `mk_ctx_subst`, requiring only the declared parameter count
and actual-argument count, alongside interpretation/scope premises.
`nested_parameter_lets_container_lfp` transports the existing container least
fixed point with those same premises, without a separately supplied substitution.
Regressions exercise parameter aliases in result indices, field definitions,
fixed and residual parameters separated by a definition, and membership in the
existing set interpretation. This is still a same-global-interpretation theorem:
semantic transport through fresh-marker abstraction remains separate.

[`NestedFixedPointTransport.v`](theories/Nested/NestedFixedPoint.v) transports
pointwise operator correspondence to least fixed points, nested main families,
and containers at the actual main values, without equality of predicate
functions or extensionality. Existing membership predicates can therefore be
reused when both source operator equations have been established.
[`ModelNestedTelescopeReconstructionTests.v`](tests/Nested/ModelNestedTelescopeReconstructionTests.v)
checks exact list-operator correspondence, constructor satisfaction,
higher-order reconstruction (including a universe-bounded recursive fibre),
and the obstruction from a propositional annotation with an empty codomain.
Transport through generic expansion and discharge of these typing, readiness,
and child-correspondence premises for arbitrary checked nested source blocks
remain open; these results do not extend `only_supported`.

[`ModelNestedTelescopeSignatureTests.v`](tests/Nested/ModelNestedTelescopeTests.v)
discharges all signature obligations for a list telescope with a captured small
type. It checks recursive placeholders, recovery of child parameters,
constructor values without the captured type, small nested main/container sets
with arbitrary result constraints, and rejection by a false result constraint
even though the broader bound admits the nullary constructor. It also checks
that inadmissible data can be empty and small without bounding the original
telescope's data.

[`NestedCapturedParameters.v`](theories/Nested/NestedCopyCaptures.v) handles the
extra indices needed for captured nonrecursive arguments. Recursive calls in a
container keep the capture fixed. The global fixed point over capture/index
pairs agrees with the original container at each individual capture, including
after noninjective substitution of captures. This yields nested/mutual
equivalence for source operators that instantiate containers locally. An `All`
regression verifies that `All (fun a => R (a, return_type)) args` retains the
captured `return_type`, rather than mixing instances of the predicate.
[`ModelNestedCapture.v`](theories/Nested/NestedCopyCaptures.v) connects those equations
to the existing PCUIC interpreter's term, context, and universe substitutions.
These are interpretation equations for captures; they do not yet prove the
typing of a generated specialized declaration.

[`NestedMutualSyntax.v`](theories/Nested/NestedMutualSyntax.v) compiles explicit field
and constructor views to PCUIC terms. Original families retain their body
numbers; specialized copies follow them. A nested application drops its supplied
container parameters and retains the recorded captures and indices. Validation
checks the body lookup and arity of recursive field calls, scope, and absence of
both block names from retained terms. Validated output has ordinary positivity
and therefore the production comparison-based positivity; constructor fields
satisfy `plain_tel`. A fresh target name eliminates source-block references.
Compilation commutes with substitution, including beneath product binders.

[`ModelNestedSyntax.v`](theories/Nested/NestedMvpBornUp.v) derives the existing
`mpos_arg` and `postel` certificates and monotonicity of the compiled field's
actual PCUIC interpretation. [`NestedMutualSyntaxTests.v`](tests/Nested/NestedMutualSyntaxTests.v)
checks mutual rose/list constructor types and a captured `All` constructor,
including the shifted return-type index after several binders. The latter also
satisfies `rec_args_ok`; a recursive type cannot be retained as a capture.
The fixtures check output positivity and substitution, not environment typing.

[`NestedMutualDeclarations.v`](theories/Nested/NestedMutualDeclarations.v) assembles
complete mutual-block records from body views, keeping shared parameters and
placing captures before the old indices. It recomputes constructor product-sort
annotations and proves the stored arity/type-sort equations, constructor arity,
constructor-type reconstruction, closedness, and production positivity under
explicit view certificates. The constructor reconstruction also checks the
uniform parameter prefix before splitting off stored indices. Parameter and
index telescopes currently contain assumptions; source lets must be expanded
before view construction. The declared universe context is retained, while
elimination/relevance data is supplied by the view and still requires checking.

Binder validation additionally checks scope and absence of both block names in
capture/index **types**. This is syntactic nonrecursion, not a typing derivation.
The model telescope certificate now applies to the actual stored constructor
fields and conclusion. [`NestedMutualDeclarationsTests.v`](tests/Nested/NestedMutualDeclarationsTests.v)
checks generated rose/list, captured-`All`, and parameterized-box declarations,
including positivity of their constructor types; it rejects a recursive capture
type and an incorrect uniform parameter result. No global environment typing
is asserted by these regressions.

[`NestedMutualTyping.v`](theories/Nested/NestedMutualChecking.v) now derives typing of
assembled arities and canonical constructor types. Constructor typing is built
from local field judgments and a typed saturated result; these remain explicit
inputs, rather than assuming the assembled type is already typed. Arity typing
uses a well-formed parameter/capture/index context. The specialization theorem
derives that context by substituting typed actual parameters into the original
container's index context while retaining the capture context. It permits
repeated actual parameters. All these judgments are in one fixed environment;
the source-to-target environment correspondence is still an obligation.

[`NestedMutualTypingTests.v`](tests/Nested/NestedCapturePruningTests.v) constructs
PCUIC typing derivations for all generated rose/list arities and constructor
types, checking the latter in the arities-only staging environment. A dependent
capture example substitutes two distinct formal parameters by the same captured
type and proves typing of the assembled specialized arity. These are typing
regressions; the full declaration checks are supplied by the following layer.

[`NestedMutualChecking.v`](theories/Nested/NestedMutualChecking.v) assembles full
`on_constructor`, `on_ind_body`, and `on_inductive` certificates. It computes
constructor-universe lists from the field annotations and derives their local
sort judgments from field typing. It also proves relevance of the reconstructed
product sorts, supplies parameter and constructor reconstruction, and installs
the result in a well-formed global environment. Inputs are the existing view
validation and local typing evidence, typed result indices, and explicit
elimination/universe and body-relevance checks; output declaration checking is
not assumed. [`NestedMutualCheckingTests.v`](tests/Nested/NestedCapturePruningTests.v)
discharges these inputs for the rose/list block and the parameterized box,
including full production positivity, universe bounds, and elimination checks.
The rose/list block also satisfies `supported_decl` and `plain_decl`.

[`ModelNestedChecking.v`](theories/Nested/ModelNestedMutualRealization.v) connects these checked
views to `ModelBlocks`: when the generated block passes the existing decidable
support predicates, installing it preserves both environment well-formedness
and the environment model. [`ModelNestedCheckingTests.v`](tests/Nested/ModelNestedCompilationTests.v)
proves this for rose/list over any well-formed modeled base with a fresh target
name, then derives soundness of typing and conversion in the extended environment,
including cases and guarded recursive eliminators. These are results for the
generated mutual block. They do not yet relate evaluation or interpretation of
the original nested source to the generated block.

[`NestedPositivitySelection.v`](theories/Nested/NestedPositivitySelection.v) supplies
the first general translation pass. It extracts source selections from the
production comparison-positivity certificate, including lets and certified
reductions. `nested_select_checked_block` does this for every constructor of
an arbitrary block carrying `on_inductive`; no manually written source view is
an input. A nested leaf records its declared container, arguments, uniform
prefix, nonrecursive-index condition, and the full abstraction/opening witness
for fresh markers. Extraction traverses the finite certificate and leaves those
opening witnesses opaque. Reconstruction lemmas recover source positivity.

[`NestedPositivityMaterialization.v`](theories/Nested/NestedPositivityMaterialization.v)
connects selections to the existing mutual compiler. It collects the immediate
opening requests and states the conditions needed after assignment: original
family arities are preserved, the target name is fresh in retained syntax, and
each assigned copy has the expected arity and scoped, nonrecursive capture/index
arguments. Under those explicit construction conditions, the compiled constructor
has ordinary and production comparison positivity. Context transport here uses
only binder counts for syntactic validation; it is not a typing-conversion proof.
Materialization removes exactly `nor_uniform` parameters, retaining any later
parameters as copy indices. `NestedPositivityMaterializationTests.v` checks this
with a two-parameter container and a one-parameter specialization prefix.

[`NestedFreshMarkers.v`](theories/Nested/NestedPositivityExpansion.v) constructs a marker
absent from the environment, current active heads, supplied arguments, and
constructor sources. It uses a syntactic module-depth bound via Template erasure;
it does not evaluate any term or proof body.
[`NestedPositivityExpansion.v`](theories/Nested/NestedPositivityExpansion.v) then
structurally expands every explicit nested rule in a production certificate,
including the constructor subcertificates returned by the fresh-marker function.
`nested_expand_checked_block` produces finite opening trees for every constructor
of an arbitrary checked block. Every selected source constructor has an expanded
subtree with its abstraction/instantiation evidence. Rocq checks this recursion;
no fuel, choice, accessibility premise, or disabled guard checking is used.
This is an expansion of a successful certificate, not a termination theorem for
the checker searching for one.

[`NestedExpansionNumbering.v`](theories/Nested/NestedExpansionNumbering.v) turns these
finite trees into a numbered copy inventory. Each opening receives its own copy
number, with one counter spanning all constructors and bodies. The numbers are
unique and form a gap-free range. Explicit active references resolve through
lexical bindings to the inventory entry with the matching marker and universe
instance; sibling openings may reuse a marker without sharing a copy number.
Erasing the numbers recovers the exact expansion, including all terms and
original-family indices. `nested_number_checked_block` constructs this plan from
an arbitrary checked block and proves that numbering cannot fail on its
expansions. The executable pass can reject unbound references in arbitrary
uncertified trees. The regression suite checks marker reuse, ancestor references,
cross-constructor numbering, products, and universe-instance mismatches.
This is copy identity and reference resolution, not capture selection or
translation of residual heads inside fields classified as closed.

[`NestedCapturePruning.v`](theories/Nested/NestedCapturePruning.v) implements a general
capture-pruning pass. Starting with the full context, it tries deleting binders
newest first, retaining a deletion only when all requested terms and all retained
declarations remain supported. Checks include optional definition bodies and
all term annotations; a caller-supplied predicate protects common parameters.
The pass succeeds on every well-scoped input, preserves protected positions,
and produces a scoped compressed context. Renaming retained variables back
restores each requested term exactly. `nested_typed_capture_prune_total` derives
success from source context/term typing, without asserting output typing.

[`NestedCaptureSupport.v`](theories/Nested/NestedCaptureMinimality.v) proves intersection
of support predicates for the complete annotated syntax.
[`NestedCaptureMinimality.v`](theories/Nested/NestedCaptureMinimality.v) uses this to
prove that pruning computes the **least valid mask**: every retained variable
is required by every mask satisfying the same roots, declaration dependencies,
and protected positions. Thus if any valid mask excludes a variable, the
computed mask excludes it too. The proof uses the newest-first order and the
fact that an older declaration cannot depend on a newer one.
[`NestedCaptureNonrecursive.v`](theories/Nested/NestedCaptureMinimality.v) specializes
this result to declarations whose types and optional bodies satisfy the existing
`no_ind_occ` predicate. It either certifies the compressed context as block-free,
or proves that no valid mask for these roots and protected positions can retain
only block-free declarations. Renaming preserves this property. This is a
complete test for dependency-preserving pruning, not a new production positivity
restriction or a claim that the chosen roots are semantically minimal.

[`NestedCaptureIndependence.v`](theories/Nested/NestedCaptureIndependence.v) derives a
valid nonrecursive candidate mask from the existing `rec_args_ok` condition on
an assumption-only constructor prefix. A direct container opening satisfying
that condition therefore has nonrecursive computed captures.
[`NestedCaptureReduction.v`](theories/Nested/NestedCaptureReduction.v) proves that every
positivity reduction preserves arbitrary free-variable support, including
parameter-let expansion in declared branch contexts, fix/cofix unfolding, and
all term annotations. This extends the result to openings exposed by reduction.
The direct/beta regressions also reject a dependency on a preceding recursive
field. These results do not yet derive the independence premise for all copied
container constructors from production positivity.

[`NestedCaptureBinders.v`](theories/Nested/NestedGenericCopyCaptures.v) converts a scoped,
nonrecursive compressed assumption context into validated declaration-assembly
binders, preserving names, sorts, types, and dependency order. Its reconstructed
context is exactly the compressed context. Copy-origin recovery now proves that
all generated source contexts contain assumptions only: telescope lets are
substituted during expansion. Forward typing remains a separate obligation.

[`NestedCaptureRenaming.v`](theories/Nested/NestedCapturePruning.v) proves that pruning
induces the kernel's partial renaming on retained variables, including lifted
declaration types and optional bodies. The existing guard laws preserve fix/cofix
acceptance under this renaming. In the reverse direction, the selected context
embeds into the original context by a total renaming.
[`NestedCaptureTyping.v`](theories/Nested/NestedCapturePruning.v) uses that embedding to
restore typing and typed conversion of compressed terms to their original forms.
Variable typing and local-definition unfolding also transport forward, provided
the compressed context is well formed. These theorems do not establish that
well-formedness or general forward typing/conversion strengthening.

[`ModelCapturePruning.v`](theories/Nested/NestedCopyCaptures.v) proves that the compressed
terms have the same set interpretation under the environment selecting retained
values. This equality also preserves the captured-index container fixed point.
Dependency regressions cover transitive dependencies, removal of unused dependent
binders, definitions, annotations, protected parameters, and dangling references.
The pass deliberately retains a recursive capture needed by a requested term;
it does not establish that all recursive captures can be removed. It does not
establish typing of the compressed context or supply the global environment
translation.

[`NestedCaptureOpening.v`](theories/Nested/NestedCopyCaptures.v) chooses all actual
arguments as roots for a selected container opening. Planning succeeds when its
source context is scoped. For any abstracted constructor scoped by its formal
parameters, those roots suffice after universe/parameter instantiation:
compression preserves scope, restores the instantiated term exactly, and commutes
with instantiation using the compressed actual parameters. For constructors of a
checked container, the parameter-scope premise is derived from existing source
typing and abstraction preservation;
`nested_checked_opening_capture` supplies the resulting certificate for each
selected constructor.

[`NestedCopyCaptures.v`](theories/Nested/NestedCopyCaptures.v) connects capture pruning
to the complete numbered inventory. For each opening, including openings inside
specialized constructors, it recovers the exact source context, its scope, the
declared container, and the constructor abstraction/expansion witnesses. Scope
propagates through products, let substitution, and positivity reductions.
`nested_capture_checked_block` derives all scope premises from a well-formed base,
a fresh source block with valid universes, and its `on_inductive` certificate.
It constructs a capture mask for every numbered copy with independently protected
variables. Every instantiated abstracted constructor remains scoped after
compression, restores exactly, and commutes with instantiation using compressed
actual parameters. `nested_capture_checked_block_assessed` additionally gives
every copy either a block-free-context certificate or the proved obstruction
above. Showing that arbitrary accepted source declarations always admit the
successful branch remains open, as does typing of the compressed contexts.

[`ModelCopyCaptures.v`](theories/Nested/NestedCopyCaptures.v) proves that those instantiated
constructors have the same set interpretation under the selected local
assignments. `nested_capture_checked_block_interpreted` supplies this result for
the entire computed inventory. Both sides use the same global interpretation;
translation of symbolic heads and source-to-target environment correspondence
remain separate. Regressions cover removal of an unused dependent binder,
protected variables, capture renumbering, a captured type used in both a
constructor field and result index, and the checked rose/list block.
The minimality regressions also prove that required recursive captures cannot
be removed by any valid mask, including transitive and protected dependencies;
unused recursive binders are removed, and definition bodies are checked.

[`ModelCaptureContext.v`](theories/Nested/NestedCopyCaptures.v) connects pruning to
`ModelSound.sat_ctx`: every satisfying source assignment projects to a satisfying
assignment for the compressed context, including retained definitions. Membership
of interpreted terms in their types is preserved under this projection. This
does not assert that every compressed assignment can be extended to the source
context, nor replace the missing syntactic strengthening theorem.

A prerequisite for the general bridge is now exposed by
[`TemplateNestedNonuniformCounterexample.v`](../safechecker/theories/environment-checker/TemplateNestedNonuniformCounterexample.v).
The current raw positivity search accepts nesting a quoted, kernel-checked
container `shifting A F` at `F := fun X => X`, although its recursive calls change
`F` to `fun X => X -> bool`. Checking constructors only at the initial `F` misses
the negative occurrence at the recursive call. The file proves, without axioms,
that the resulting nested type equation cannot have constructor/case maps with
the round-trip law, and the host kernel rejects that nested declaration. This is
an executable raw-search counterexample, not yet a full `on_inductive`
counterexample. Existing consistency results still require `only_supported`.
The current actual-argument opening evidence must not be treated as proof of
positivity for arbitrary remaining parameters.

[`NestedUniformInstantiation.v`](theories/Nested/NestedUniformInstantiation.v) provides
the substitution basis for checking those parameters generically: it fixes only
the uniform prefix, retains the residual parameter telescope and variables,
and proves that supplying the residual arguments recovers the original full
instance. Both the residual context and generic instance are independent of the
chosen suffix. Wrapping the residual parameters into a constructor telescope
commutes with prefix instantiation and preserves source scope. The corresponding
tests check suffix retention, composition, and dependent residual parameter types.
**Rebase note (2026-11-06).** `fully-annotated-syntax` deleted the untyped
(raw-abstraction) nested positivity worker; only the typed checker remains.
The untyped generic worker and everything built on it
(`TemplateNestedGenericPositivitySoundness`, `TemplateNestedGenericPositivityTests`,
`TemplateNestedGenericBlock{,Tests}`, `NestedGenericFieldReadback`,
`NestedGenericReflection`, `NestedGenericBlockChecking`, including
`generic_validate_and_compile`) were therefore dropped. The paragraphs below
describing them are historical; the typed chain (`TemplateNestedPositivityTypedGeneric*`,
`NestedTypedGeneric*`) is the maintained one, and `TemplateNestedGenericPositivity.v`
now only provides the generic source adapter and search wrapper it uses.

[`TemplateNestedGenericPositivity.v`](../safechecker/theories/nested-checker/TemplateNestedGenericPositivity.v)
implements generic opening with the existing abstraction and recursive inspection
machinery. Each recursive opening uses the same generic policy. Its kernel-checked
execution regressions reject the quoted counterexample and contravariance, and
accept lists, double lists, phantom containers, and a quoted container whose data
parameter changes recursively. It therefore does not require all parameters to
be uniform. The policy adapter also accepts alternative abstraction searches.
[`TemplateNestedGenericPositivitySoundness.v`](../safechecker/theories/TemplateNestedGenericPositivitySoundness.v)
proves that every successful run produces structural certificates using this
policy at **every** recursive opening. Each abstraction witness records the
original abstraction and its generic telescope adapter, so it cannot be confused
with the older actual-only abstraction certificate.
[`NestedUniformInstantiationTemplate.v`](theories/Nested/NestedTypedGenericReflection.v)
proves that its full-substitution callback is exactly the Template translation of
the proved PCUIC generic telescope instance.
[`NestedUniformInstantiationInvariants.v`](theories/Nested/NestedTypedGenericReflection.v)
proves scope, saturated heads, and constructor-telescope shape for that instance.
[`NestedGenericFieldReadback.v`](theories/NestedGenericFieldReadback.v) reflects a
generic abstraction certificate into a PCUIC abstraction and proves exact
readback plus those three invariants. It types only the original checked
container source, without assuming the symbolic copy is typed. Its comparison
reflection uses the existing normal and neutral injectivity premises.
[`NestedGenericPositivity.v`](theories/Nested/NestedGenericPositivity.v) defines the
corresponding PCUIC argument, container, and complete-constructor certificates,
with explicit fresh markers and generic residual telescopes. Ordinary positivity
embeds into this relation; fully uniform opening reduces to the existing full
constructor instantiation.
[`NestedGenericReflection.v`](theories/NestedGenericReflection.v) reflects entire
recursive generic certificates, including every child opening. Successful generic
argument and constructor executions yield these PCUIC certificates under the
stated environment, scope, saturation, and symbolic-signature premises.
[`NestedGenericExpansion.v`](theories/Nested/NestedGenericExpansion.v) expands them
structurally into finite trees, preserving the generic residual telescopes.
[`NestedGenericNumbering.v`](theories/Nested/NestedGenericActiveRefinement.v) proves the existing
executable numbering pass total for those trees and for whole generically positive
blocks. Its numbering witnesses retain the existing exact erasure, dense unique
copy identifiers, and reference-lookup guarantees.
[`NestedGenericCopyCaptures.v`](theories/Nested/NestedGenericCopyCaptures.v) recovers
scoped assumption-only origins for every numbered generic copy and computes
capture plans for a whole generically positive block. Its checked-block wrapper
derives root scope from declaration checking. Captures use only the fixed uniform
prefix: supplied residual parameter values remain indices, rather than being
captured as constants. [`NestedGenericCaptureInstance.v`](theories/Nested/NestedGenericCopyCaptures.v)
proves scope, support, exact restoration, and commutation with compression for the
entire residual telescope. The planner either yields validated capture binders
for a fresh target or proves that no valid mask for the fixed roots and protected
positions can exclude recursive declarations; forward typing is still separate.
[`ModelGenericCopyCaptures.v`](theories/Nested/NestedCopyCaptures.v) preserves
interpretation of every generic child constructor under the projected local
assignment, keeping the same global environment. Regressions check dependent
residual parameter types and omit a supplied suffix value that all-argument
capture would unnecessarily retain.

The shared scope and instance transport lemmas live in
[`NestedCaptureSourceScope.v`](theories/Nested/NestedExpansionNumbering.v) and
[`NestedCaptureInstantiation.v`](theories/Nested/NestedCapturePruning.v); generic
capture does not depend on the legacy actual-only opening rule. Integration into
production declaration checking and source-to-model preservation are still required.

The supporting declaration-completion proof in
[`PCUICCompletion.v`](../pcuic/theories/Typing/PCUICCompletion.v) compares names
and uses declaration uniqueness from the well-formed environment, instead of
comparing proof-bearing universe sets inside whole declarations. The public
typing and conversion completion theorems retain their original assumptions.

[`NestedHeadTranslation.v`](theories/Nested/NestedCapturePruning.v) rewrites symbolic
arity heads throughout terms and their ambient annotations, inserting explicit
capture prefixes under the correct binder depth. It leaves constructor, case,
and projection metadata and their closed declaration contexts unchanged; those
operations do not belong to a symbolic arity declaration. This is a translation
of arity references, not an elimination translation.
[`NestedHeadTranslationRenaming.v`](theories/Nested/NestedCapturePruning.v)
proves commutation with arbitrary variable renaming and capture compression.
[`NestedHeadCaptureSupport.v`](theories/Nested/NestedCapturePruning.v) adds the
inserted prefixes to pruning roots, proving compressed scope and exact restoration
of the translated term. A closed source field may acquire free capture variables
when its marker is translated, so its own free variables alone are insufficient.
The finite binding table currently conservatively roots every stored prefix;
selecting only used bindings is separate. The interpretation theorem in
[`ModelHeadCaptureSupport.v`](theories/Nested/NestedCopyCaptures.v) uses the same
target global environment on both sides. None of these syntax and capture results
assumes or establishes positivity or typing of arbitrary head substitutions.

[`ModelHeadTranslation.v`](theories/Nested/NestedCopyCaptures.v) gives the corresponding
semantic head substitution: a symbolic arity denotes the target family applied
to prefix values from its outer local assignment. Interpreting a term in that
explicit alias environment equals interpreting its translation in the target
environment, including under products, lambdas, cases, and mutual fixpoints.
The proof also composes with the capture plan above. It adds no extensionality
axiom. Proving that these aliases denote the original nested declarations still
requires their fixed-point correspondence; no source environment model is
assumed to coincide with the aliases by definition.

[`NestedGenericHeadCaptures.v`](theories/Nested/NestedGenericHeadCaptures.v) combines
this translation with generic copy origins. Roots contain fixed uniform actuals
and external head prefixes. The current copy's self prefix is constructed
**after** pruning, as outermost-first references to the selected source variables;
compression maps it to the corresponding consecutive target variables. Thus
self references do not force retention of otherwise unused captures. Every child
keeps its source abstraction and expansion witness, with scope and exact
restoration of the translated constructor. The whole-block theorem preserves
numbering and assigns copy `i` to target family `original_count + i`.
Its policy-based interface remains available, while
[`NestedGenericLexicalCaptures.v`](theories/Nested/NestedGenericLexicalCaptures.v) derives
those bindings directly from the expansion tree. It starts with the original
families mapped to the same target family numbers, plans each opening before its
children, and pushes its computed self binding. Constructor and function binders
lift inherited prefixes; siblings resume the enclosing binding stack. No
external-binding policy is required by `generic_lexical_capture_block` or its
checked-block entry point. [`NestedGenericOpeningOrigin.v`](theories/Nested/NestedGenericCopyCaptures.v)
recovers the current origin before descending, and
[`NestedLexicalHeadBindings.v`](theories/Nested/NestedGenericHeadCaptures.v) proves scope
and lookup preservation for the binding operations.

[`ModelGenericHeadCaptures.v`](theories/Nested/NestedCopyCaptures.v) carries these
plans to interpretation equalities between symbolic alias environments and
compressed target constructors. Its whole-block theorem retains the same source,
numbering, and computed-mask witnesses. The nonempty box-copy regression in
[`NestedGenericHeadCapturesTests.v`](tests/Nested/NestedGenericHeadCapturesTests.v)
contains an ancestor marker in a field closed relative to the original owner:
old capture roots discard a variable needed after translation, whereas the new
plan retains it and also correctly lifts the self prefix under that field.
[`ModelGenericHeadCapturesTests.v`](tests/Nested/NestedGenericHeadCapturesTests.v)
checks interpretation of the explicit resulting constructor. These fixtures
certify syntax and semantics, not generated-declaration typing.

[`ModelGenericLexicalCaptures.v`](theories/Nested/NestedCopyCaptures.v) derives
whole-block interpretation preservation for the automatically computed bindings,
retaining source expansions, numbering, masks, and per-constructor witnesses.
[`NestedGenericLexicalCapturesTests.v`](tests/Nested/NestedGenericHeadCapturesTests.v)
computes a nonempty parent/child plan under a function binder and checks capture
masks, shifted ancestor prefixes, original/copy target numbers, and popping a
reused marker before a sibling. These computations work with an abstract proof
of base well-formedness; scope proofs are not inspected to choose captures.
The source-to-alias fixed-point correspondence and generated typing remain open.

[`NestedNumberedCompilation.v`](theories/Nested/NestedNumberedCompilation.v) now emits
constructor candidates from numbered trees and computed capture plans. Explicit
openings become their numbered target-family calls with selected captures and
the nonuniform suffix; recursive results and residual symbolic heads use the
lexical bindings. Copy constructor bodies are compressed under their source
capture contexts. The pass preserves original family tags and copy identifiers,
and its call table covers every descendant opening.
[`NestedGenericCompilation.v`](theories/Nested/NestedGenericCompilation.v) composes
expansion, numbering, lexical planning, and emission into a total pipeline from
scoped generic-positive blocks, retaining the actual computation equations and
source witnesses. Its checked-block entry derives the initial scope from
`on_inductive`; this low-level entry takes a generic positivity certificate.
[`NestedGenericBlockChecking.v`](theories/NestedGenericBlockChecking.v) now derives
that certificate from completed execution of an additional validation pass over
all stored constructor types. `generic_validate_and_compile` connects this pass
to candidate emission under the existing kernel resources, with no separately
supplied generic-positivity, source-scope, saturation, or opening-accessibility
premise. The validator preserves mutual-body order and short-circuits rejection.
Its execution regressions cover mutual references, safe nonuniform parameters,
an unsafe specialization in a later constructor, and a mismatched result family.

The unsafe nonuniform example was reproduced at the public environment API,
not only inside raw positivity search. It is now rejected by a production
**typed generic validation pass**:

```coq
Inductive shifting (A : Set) (F : Set -> Set) : Set :=
| stop : shifting A F
| step : F A -> shifting A (fun X => X -> bool) -> shifting A F.
(* Rejected by both Rocq and the repaired public nested API: *)
Inductive bad : Set := wrap : shifting bad (fun X => X) -> bad.
```

[`TemplateNestedKernelNonuniformTests.v`](../safechecker/theories/environment-checker/TemplateNestedKernelNonuniformTests.v)
checks valid prefix acceptance, unsafe extension rejection, and acceptance of
safe changing data parameters. The axiom-free
`NonuniformContainer.no_constructor_case_roundtrip` theorem explains the unsafe
case. The native results test actual executions; they are not independent Rocq
well-formedness certificates. Run the public API suite with
`python3 tools/test-nested-positivity.py --environment-only`.

The repaired public checker preserves ordinary checking as a fast path. Nested
acceptance additionally requires typed generic validation of the checked
environment. Each opening leaves nonuniform parameters abstract and reuses the
typed classification/comparison provider, preserving SProp proof opacity. Its
acceptance theorem, ordinary acceptance preservation, and policy enforcement
are proved under the unchanged kernel resources. Earlier completeness theorems
now explicitly describe the unfiltered worker: they cannot characterize the
stronger public acceptance policy.

The raw generic block pass used by `generic_validate_and_compile` remains a
separate compiler interface; it is not silently substituted for the typed
production pass. Connecting the typed generic executions to the general model
and strengthening the declarative criterion remain outstanding. No termination
theorem for generic validation is claimed. Candidate emission still leaves
generated typing, capture feasibility, and full semantic preservation open.

Copies also record `ncompiled_erased_prefix`: the selected capture count plus
unfixed source parameters. `nested_emit_copy_erased_prefix` proves this metadata
agrees with the originating capture plan. It specifies the administrative prefix
for the semantic encoding below; it is not a proof of generated constructor typing.
[`NestedCompiledArity.v`](theories/Nested/NestedCompiledArity.v) proves the corresponding
constructor counts through source abstraction, generic instantiation, expansion,
numbering, emission, and compression. Products inside a field type do not add
constructor arguments; parameter lets and positivity reductions preserve the
original field count. After wrapping the emitted capture context, every output
constructor has exactly `ncompiled_erased_prefix + cstr_arity` assumptions, where
`cstr_arity` comes from its original checked container declaration. Saturated
argument tuples consequently split into exactly that administrative prefix and
the original number of fields, as required by constructor-value erasure. This count
holds independently of the capture-support flag and does not imply typing or
support. [`NestedCompiledArityTests.v`](tests/Nested/NestedCompiledTests.v)
checks function fields, zeta, residual versus fully uniform parameters, and the
concrete parent/child/sibling constructor counts.

[`NestedCompiledConclusion.v`](theories/Nested/NestedCompiledConclusion.v) additionally
proves that every emitted copy constructor concludes in its assigned target
family and universe instance. Its capture arguments are exactly the declaration's
outermost-first variables, lifted past all constructor fields; compression
preserves that order. The resulting `to_extended_list_k` prefix equation is
available for constructor reconstruction. Original constructors conclude in their
unchanged family positions in the target block. Both facts are exported for every
`generic_compilation_candidate`, without an additional head-layout premise.
[`NestedCompiledConclusionTests.v`](tests/Nested/NestedCompiledTests.v)
checks multiple binder shifts, rejects stale capture variables and wrong result
families, and checks the computed parent/child/sibling conclusions. These proofs
establish result shape and capture uniformity, not field positivity, result-index
typing, or canonical product-sort annotations.

[`NestedConstructorRecords.v`](theories/Nested/NestedConstructorRecords.v) turns those
spines into `constructor_body` records, keeping original constructor names and
order. Captures are explicit arguments and indices; the reconstruction theorem
uses a target block with no shared parameters. Record construction derives the
field context, result arguments, and argument count and recomputes product sort
annotations from the result sort. It proves the canonical reconstruction equation,
assigned family/instance, and correspondence of recorded arities with the source
constructor arity plus the erased prefix. Reannotation is **not** assumed to
preserve interpretation: an explicit annotation invariant proves when the input
syntax is unchanged. Newly reconstructed assumption telescopes satisfy that
invariant, but their typing remains to be proved.

The whole compilation candidate now includes these records and their computation
equations. Record emission is total for the automatically planned forest, and its
IDs, erasure counts, capture contexts, support flags, and constructor counts agree
with the preceding emitted candidates. In particular, it retains a false support
flag rather than treating record construction as certification. These are
constructor records, not yet well-formed mutual declarations.
[`NestedConstructorRecordsTests.v`](tests/Nested/ModelNestedCompilationTests.v)
checks canonical versus stale annotations, malformed spines, mismatched source
lists, concrete parent/child/sibling metadata, and the protected-child failure.

[`NestedOriginalConstructorRecords.v`](theories/Nested/NestedOriginalConstructorRecords.v)
also records the original families. Their shared source parameters become explicit
constructor fields and result indices in the parameter-free intermediate records. Names,
family positions, universe instances, and list alignment are proved; with source
checking, each recorded arity is exactly `ind_npars + cstr_arity`. This count follows
through parameter lets, generic expansion, numbering, and emission. The whole
compilation candidate now contains both original and copied constructor records,
with computation equations and exported provenance/arity guarantees.
[`NestedOriginalConstructorRecordsTests.v`](tests/Nested/NestedCapturePruningTests.v)
checks a parameterized box and computes the full certificate-to-record pipeline
for that box and a two-family rose/list block. Expansion and source-list flattening
use transparent traversals, so these computations do not depend on inspecting
opaque proof helpers. Arity records and executable emission still do not establish
generated typing or interpretation preservation.

[`NestedFamilyArity.v`](theories/Nested/NestedFamilyArity.v) constructs family arity
candidates from the same origins and capture plans. Original parameters become
indices in these intermediate candidates. Copies keep residual parameters generic, expand parameter lets in the
original index context, substitute only the fixed prefix, translate symbolic
heads, and compress the ambient variables before prepending captures. The arity
term and its stored sort are reconstructed from this context. Copy origins retain
the original saturated-argument equation; together with checked source metadata,
it proves that each arity accepts exactly its emitted captures and argument
suffix. `generic_compiled_family_arities` exposes original and copy arities in
one table, with proved consecutive, unique family positions.

Supplying the residual actuals recovers full parameter substitution in the index
context. Generic contexts are scoped from checked origins. A local substitution
theorem also derives their well-formedness from a typed fixed prefix and a
well-formed instantiated formal context. This typing result precedes symbolic-head
translation and capture compression: it does not establish typing of the final
target arity, or exclude recursive dependencies in that arity. Capture declaration
types still need their source-to-target justification.
[`NestedFamilyArityTests.v`](tests/Nested/NestedCompiledTests.v) checks dependent
residual parameters and indices, parameter lets, omitted suffix values, full
specialization, a typed partial substitution, and computed box, rose/list, and
parent/child/sibling family layouts.

[`NestedSharedParameters.v`](theories/Nested/NestedConstructorRecords.v) restores a common
outer parameter telescope when assembling family and constructor records. It
preserves the complete arity and constructor terms, removes the common telescope
from the local field/index metadata, and proves the kernel's constructor
reconstruction equation from explicit common-context and uniform-result premises.
For a copy whose capture context ends in the shared parameters, the existing
result-spine invariant supplies the required uniform prefix. The pass does not
infer that every capture plan has this common context, and its nonrecord body
assembly does not synthesize projections or variance information.

This addresses a concrete universe obstruction: moving `A : Set` from a shared
parameter into a constructor field prevents a box from retaining result sort
`Set`. [`NestedSharedParametersTests.v`](tests/Nested/ModelNestedCompilationTests.v)
checks that boundary with the host kernel and computes the full compiler output
back to a shared-parameter box with a complete `on_inductive` certificate.
[`ModelSharedParametersTests.v`](tests/Nested/ModelNestedCompilationTests.v) installs
that computed output over a well-formed modeled base with a fresh name and proves
typing/conversion soundness. The constructor-erasure model also proves that
restoring shared parameters, which ordinary constructor interpretation already
drops, commutes with erasing the remaining administrative prefix.

Restoration alone does not resolve all universes. A second host-kernel regression
accepts a nested declaration with a locally captured type and rejects its
parameter-free mutual specialization at the original auxiliary sort. Thus
unchanged-sort declaration checking of all current candidates is false, rather
than merely missing a proof. The general bridge needs a universe-correct target
representation or direct semantic universe arguments for administrative captures.
The reachable-fibre bounds above provide the latter for explicit signatures;
deriving their local obligations and source correspondence from arbitrary
declarations remains open.

Each emitted copy reports `ncompiled_capture_supported`, computed on the
materialized bodies **before** compression. A true result proves scope and exact
restoration. It is not implied merely by successful capture planning: protecting
a variable in a child can require a variable omitted by its parent's mask.
[`NestedNumberedCompilationTests.v`](tests/Nested/NestedGenericHeadCapturesTests.v)
checks concrete parent/child/sibling output, suffix retention, differing source
and target universe instances, missing-copy rejection, and this negative support
case. The compressed capture contexts still contain their source declaration
types. These are constructor candidates, not checked mutual declarations; in
particular, the earlier alias-interpretation theorems do not yet justify replacing
explicit container applications by copy-family applications.

[`ModelNestedConstructorErasure.v`](theories/Nested/ModelNestedConstructorErasure.v)
handles a constructor-value difference that ordinary declaration checking alone
does not resolve. Captures and unfixed source parameters become binders of a
copy's constructors, while the source container omits its parameters from the
encoded tuple. Even one extra capture changes that tuple. For nonpropositional
constructors, erasing the administrative prefix recovers the actual source
`ctor_sem`; `emitted_copy_source_constructor` connects this equation to the
computed prefix count in an emitted candidate. Branch decoding recovers the
source fields, and reinserting the family-determined prefix gives the generated
branch environment and interpretation.

Erasure remains injective within a family when its index determines the erased
prefix and the constructor determines the field count. The module proves this
and applies the existing W-bound and nested fixed-point theorem to derive
`erased_specialized_signature_set_model`. Its signature obligations include the
family-index equations, field smallness/extensionality, and injectivity of the
full constructor encoding; they still need to be obtained from arbitrary PCUIC
source declarations. It does not equate ordinary generated constructor values
with source values. [`ModelNestedConstructorErasureTests.v`](tests/Nested/ModelNestedCompilationTests.v)
checks the parameterized-box constructor and branch equations and discharges all
signature obligations for its universe-small erased-value model. These results
cover the representation of constructors; they do not yet prove compatibility
of every source operator with the compiled copy operator.

The repaired production checker now has a comparison-based declarative and
semantic interface. `TemplateNestedPositivityTypedGenericSoundness.v` certifies
both preferred and fallback typed abstraction searches. `NestedTypedGenericReflection.v`
and `NestedTypedGenericBlockChecking.v` reflect their executions into
`typed_generic_positive_constructor` certificates for checked source blocks.
`NestedTypedGenericEnvironment.v` derives these certificates for every inductive
at its original prefix after completed environment validation. Its public policy
theorem separates ordinary direct acceptance from the nested fallback, whose
complete environment carries the stronger certificates. These theorems retain
the existing kernel resources and do not assume checker termination.

`NestedGenericPositivity.v` and `NestedGenericExpansion.v` parameterize the
shared certificate/finite-expansion structure by its abstraction relation. The
existing reduction-based interfaces remain specializations; the typed interfaces
retain comparison evidence at each declaration's abstract universes.
`PCUICNestedPositivityComparisonInstance.v` transports those witnesses through
consistent universe instantiation using the existing typing metatheory.

`ModelNestedComparisonAbstraction.v` proves interpretation and constructor
observation preservation for this comparison abstraction, including actual
parameter substitution. Uniformity uses typed conversion soundness and hence
proof irrelevance, without reducing proof bodies. Its instantiated-container
equation preserves the original constructor values and result indices.
`ModelNestedComparisonGenericObservation.v` connects that equation to generic
residual-parameter telescopes and previously modeled containers. Original source
typing and the existing environment-model obligations remain explicit; the
abstracted source need not have an independently supplied typing derivation.
`ModelNestedComparisonRecursiveOpening.v` applies the comparison result to
actual typed container applications in the recursive arities interpretation.
The previously modeled prefix realizes the old container; the candidate new
family retains the existing invariance and smallness premises, without assuming
its own completed model equation. These are local correspondence results, not
construction of the complete new mutual-family interpretation.

The opening tree is not yet a mutual declaration. In particular, a field marked
closed with respect to the original owner can still contain active symbolic
heads. These residual occurrences must be translated using the container's own
positivity information, not passed through as constant target fields. The
general remaining work is to derive nonrecursive capture feasibility and
inter-copy support from the source for the fixed-prefix roots, prove positivity
of translated residual occurrences, and turn the
numbered copy inventory into mutual declarations with assignment conditions
proved from the source declarations. We must also derive the capture/index
types, resolve the demonstrated administrative-parameter universe obstruction,
and prove the needed typing/semantic universe guarantees across the environment translation,
discharge elimination and recursive-field-independence checks,
and relate translated constructors, cases, and recursive eliminators to the
original interpretation. The local view certificates do not themselves establish source uniformity or
semantic correspondence between a generated mutual family and its declared
container. The copy origins above record the source declarations and their
constructor abstractions, without yet establishing that correspondence.
The repository's comparison-based positivity criterion is not
assumed equivalent to the paper's structural criterion: a bridge is still
required, particularly for reduction-mediated and higher-order nesting. The
[author artifact](https://github.com/thomas-lamiaux/nested-eliminators/blob/main/formalization/Positivity_condition.v)
makes `rc_notin` conditions explicit for nested parameter instantiations and
retained binders. Its strengthening construction uses these conditions to remove
recursive preceding arguments. Our production certificate does not carry these
conditions; successful expansion alone does not establish them. The artifact is
used as a reference, not imported as a trusted proof. No such condition has been
added to the production criterion or the model's assumptions.
`SupportedSpec.plain_decl`, `only_supported`, and the consistency theorem keep
their current restrictions until that connection is proved.

### The side conditions

These are syntactic and decidable: [`theories/Mutual/Instance/SupportedDec.v`](theories/Mutual/Instance/SupportedDec.v)
gives `only_supportedb`, `axiom_freeb`, `safe_axiomsb`, `classical_safe_axiomsb`
and `choice_safe_axiomsb` with reflection lemmas.

- `only_supported` ([`theories/Mutual/Instance/SupportedSpec.v`](theories/Mutual/Instance/SupportedSpec.v)):
  every inductive block is a `variant_decl` (no constructor mentions the
  block), a `prop_block` (all types propositions, possibly
  recursive, `Finite` allowed, large elimination of singletons allowed) or a
  `rel_block` (all types in `Type`, in any universes, recursive arguments of
  the form `forall Δ, I pars idx` with block-free, possibly non-uniform
  parameters, no later argument depending on a recursive one), and satisfies
  `plain_decl`: direct recursive positivity without reduction or nested containers
  (`plain_positivity`) and, for a
  strict proposition with non-propositional elimination, only proofs as
  fields (`sprop_elim_proofs`). The kernel accepts more: these two features
  are not covered by the model.
- `axiom_free`: no constant without a body, but the quotient constants
  (`cst_quot = Some _`). It implies `safe_axioms`.
- Quotients: the four quotient constants (`Quot`, `Quot.mk`, `Quot.lift`,
  `Quot.ind`) are not axioms; the model interprets them genuinely, without
  choice. For `r : α -> α -> Prop`, two elements of `α` are equivalent when
  no subset of `α` saturated for `r` separates them, the least equivalence
  containing `r` (`qeqv` in `ModelSets.v`). `Quot α r` denotes the set of the
  classes (`quotSet`, in the universe of `α` by replacement),
  `Quot.mk α r a` the class of `a`, `Quot.lift α r β f h q` the union of the
  image of `q` under `f`, and `Quot.ind` a proof. Each value is an
  abstraction over the binders of the constant's schema (`quot_val` in
  `ModelSound.v`), so it inhabits the schema (`quot_mem` in
  `ModelBlocks.v`): the equality `h` proves, read through `eq_elim` (the
  schema's `Eq` has `eq_shape`, `quot_eq_shaped` in `ModelAxioms.v`), makes
  `f` constant on the classes, so the union is `f a` on the class of `a`.
  The two quotient reductions hold (`conv_quot_lift`, `conv_quot_ind` in
  `model_sound`). The lift reduction relies on its premise that the stored
  codomain of the node `a` of `Quot.mk r a` is not propositional: the model
  reads annotations directly and would otherwise lose `a`.
- `safe_axioms`: every constant without a body has, read in the declarations
  before it, a type of one of the shapes of `safe_axiom_type`: proof
  irrelevance, UIP, `UIP_refl`, Streicher's K, propositional extensionality,
  functional extensionality, Lean's `Quot.sound` (`quot_sound_type`:
  `forall α r a b, r a b -> Quot.mk α r a = Quot.mk α r b`, its `Quot.mk`
  the quotient constant of kind `QuotMk` and its `Eq` of `eq_shape`; valid
  since `Quot.mk` denotes the class of its argument, `quot_sound_valid` in
  `ModelAxioms.v`), and an equality between two proofs of a proposition
  under propositional hypotheses (`sprop_eq_type`: `Eq` at a type in
  `SProp`, the shape of `Quot.sound` specialised to `α : SProp`;
  `sprop_eq_valid`) (and excluded middle for
  `classical_safe_axioms` and `choice_safe_axioms`; and, for
  `choice_safe_axioms`, the forms of the axiom of choice of
  `choice_axiom_type`: `choice_type`,
  `forall (A : Sort u), Nonempty A -> A`, which is Lean's `Classical.choice`
  at a universe in `Type` or at `SProp` and Rocq's
  `forall A : Type, inhabited A -> A`; `indefinite_description_type`,
  Rocq's `constructive_indefinite_description`
  (`forall A (P : A -> Prop), (exists x, P x) -> {x : A | P x}`); and
  `epsilon_type`, Rocq's `epsilon_statement`
  (`forall A (P : A -> Prop), inhabited A -> {x : A | (exists x, P x) -> P x}`)).
  The inductive types and constants these types mention (`eq`, `and`, `iff`,
  Lean's `Iff`, `or`, `False`, `not`, Lean's `Nonempty`, Rocq's `inhabited`,
  `ex`, `sig`) are recognised by the shape of their declarations, never by
  name.
- An axiom denotes the element a choice operator picks in its type: `∅`,
  the proof of every true proposition, for the propositions, and a choice
  function for the forms of choice, which needs global choice in the set
  theory.
  The model is built over a model `Z` of `IZFU` and a `ChoiceOp Z`
  (`SetTheory.v`, not review surface), provided by `NoChoice Z` (choosing
  `∅`) for `IZFU` and `IZFU_EM`, and by `ChoiceOf Z` for `IZFU_AC`.

Fixpoints over the supported inductive types are covered, including fixpoints
into `Type` over a recursive proposition with singleton elimination (the
recursion of `Acc_rect`; the guard reads non-uniform parameters as indices).

## Trust surface

- The set theory: the module type `IZFU` of
  [`theories/Core/SetTheory.v`](theories/Core/SetTheory.v) (IZF with an ω-sequence of
  Grothendieck universes, closed under W-types), resp. `IZFU_EM` (adds
  excluded middle on membership), resp. `IZFU_AC` (`IZFU_EM` with a global
  choice operator `ZFchoice` and `ZFchoice_spec`: every inhabited set
  contains its chosen element; it holds in `V_θ` for ZFC, whose choice
  function on `V_θ \ {∅}` interprets it). These are module types, not
  global axioms; the theorems are functors over them.
- The axioms of Rocq's primitive types (`PrimInt63`, `PrimFloat`,
  `PrimString` and their specifications), which the PCUIC syntax mentions.
- The definition of the guard, `structural_guard_checker` in
  `safechecker/theories/template-typechecker/GuardChecker/PCUICStructuralGuard.v` (review surface), and the
  definitions the statements use: `wf_ext`/`wf`, `typing`, and the side
  conditions `only_supported` and `plain_decl` of `SupportedSpec.v` and
  `axiom_free` and `safe_axioms` of `ConsistencySpec.v`.

There is no `Admitted`, and no global `Axiom` or `Parameter` in this
subproject outside the module types.

### Reproducing the assumptions

[`theories/Assumptions.v`](theories/Assumptions.v), part of the build,
instantiates the axiom-free and safe-axioms theorems at an arbitrary model
`Z : IZFU`, and the classical and choice variants at `ZE : IZFU_EM` and
`ZA : IZFU_AC`. Compilation does not print their assumptions.

For an interactive audit, start Rocq with the project's load paths:

```sh
cd setmodel
rocq repl $(grep -- '^-R' _RocqProject | tr '\n' ' ')
```

Then inspect the desired theorem, for example:

```coq
From MetaRocq.SetModel Require Import Assumptions.
Print Assumptions C.sprop_consistency.
Print Assumptions K.wf_env_no_forall_P_P.
```

The corresponding modules are `CX`/`KX` for safe axioms, `CE`/`KE` for
excluded middle and `CA`/`KA` for choice. The expected assumptions are
only the model parameters and axioms (`Z.*`, `ZE.*`, `ZA.*`) and Rocq's
primitive-type axioms.

The generic worker's certificate theorem can be audited independently:

```coq
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedGenericSoundness.
Print Assumptions nested_typed_generic_block_raw_sound.
```

These results use only the existing primitive syntax operations and specifications.
They establish structural generic certificates, not full typed checker soundness.
The field readback and its completion dependency can be audited with:

```coq
From MetaRocq.PCUIC.Typing Require Import PCUICCompletion.
From MetaRocq.SetModel Require Import
  NestedTypedGenericReflection NestedGenericPositivity NestedGenericExpansion NestedGenericActiveRefinement.
Import MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedGenericNumbering.
Print Assumptions typing_complete.
Print Assumptions conv_complete.
Print Assumptions nested_uniform_callback_invariants.
Print Assumptions nested_typed_generic_field_reflect.
Print Assumptions template_nested_typed_generic_argument_reflected.
Print Assumptions template_nested_typed_generic_constructor_reflected.
Print Assumptions generic_expand_block.
Print Assumptions generic_number_block.
```

Generic capture planning and same-environment interpretation can be audited with:

```coq
From MetaRocq.SetModel Require Import NestedGenericCopyCaptures NestedCopyCaptures.
Import MetaRocq.SetModel.Nested.NestedCopyCaptures.ModelGenericCopyCaptures.
Print Assumptions generic_capture_checked_block.
Print Assumptions generic_copy_capture_binders.
Declare Module GenericCaptureSets : IZFU.
Module GenericCaptureModel := ModelGenericCopyCaptures.ModelGenericCopyCaptures GenericCaptureSets.
Print Assumptions GenericCaptureModel.generic_capture_block_interpreted.
```

The checked nested-specialization results can be audited independently:

```coq
From MetaRocq.SetModel Require Import
  NestedExpansionNumbering NestedCaptureMinimality NestedCopyCaptures NestedCaptureIndependence NestedCaptureReduction NestedGenericCopyCaptures NestedCapturePruningTests ModelNestedCompilationTests.
Import MetaRocq.SetModel.Nested.NestedCaptureMinimality.NestedCaptureNonrecursive MetaRocq.SetModel.Nested.NestedCopyCaptures.ModelCopyCaptures MetaRocq.SetModel.Nested.NestedGenericCopyCaptures.NestedCaptureBinders MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedMutualCheckingTests.
Print Assumptions capture_prune_least.
Print Assumptions capture_rec_args_reduced_opening_total.
Print Assumptions capture_support_reduction.
Print Assumptions nested_capture_binders_checked.
Print Assumptions capture_prune_nonrecursive_decision.
Print Assumptions nested_capture_checked_block_assessed.
Print Assumptions nested_capture_checked_block.
Module CP := ModelCopyCaptures.ModelCopyCaptures Z.
Print Assumptions CP.nested_capture_checked_block_interpreted.
Print Assumptions nested_number_checked_block.
Print Assumptions nested_numbered_reference_lookup.
Print Assumptions nmc_rose_checked.
Print Assumptions nmc_parameter_checked.
Module NC := NoChoice Z.
Module N := ModelNestedCompilationTests.ModelNestedCheckingTests Z NC.
Print Assumptions N.rose_environment_sound.
```

The numbering and declaration checks depend only on the primitive syntax
types. Checked-block capture planning additionally uses the existing primitive
operations and specifications through the closed-typing theorem. The model
results add the existing `IZFU` assumptions. These theorems need no propositional
proof-irrelevance, excluded-middle, or choice axiom.

To inspect the guard results in the same session:

```coq
From MetaRocq.SafeChecker.GuardChecker Require Import
  PCUICStructuralGuardCorrect PCUICFixShapeSkeletonCheck.
Print Assumptions structural_guard_checker_correct.
Print Assumptions fix_obligations_skeleton.
Print Assumptions fix_guard_premises.
```

These guard results depend only on primitive-type axioms.

## File map

| File | Content |
|---|---|
| `SetLogic.v`, `ZFLibrary.v`, `ZFNat.v`, `ZFAcc.v` | Vendored ZF library (see below), as functors over `IZFU` |
| `SetTheory.v` | The module types `IZFU`, `IZFU_EM`, `IZFU_AC` (review surface); the choice operator `ChoiceOp` of the model, `NoChoice`, `ChoiceOf` |
| `ModelSets.v` | Set-theoretic constructions: graphs, dependent and impredicative products, pairs, lists |
| `ModelPCUICLemmas.v` | PCUIC lemmas the model uses; the global guard instances |
| `ModelInterp.v` | Interpretation of raw terms |
| `ModelQuot.v` | The arities of the values of the quotient constants (the values are `quot_val` in `ModelSound.v`) |
| `ModelTelescope.v`, `ModelCase.v` | Telescopes; the contexts of a match |
| `ModelInductive.v`, `ModelRecursive.v`, `ModelW.v`, `ModelRel.v`, `ModelRelBlock.v` | Inductive types: variants, least fixed points, smallness of recursive blocks in `Type` |
| `ModelFix.v`, `ModelFixOk.v`, `ModelFixSol.v`, `ModelFixType.v` | Fixpoints: well-founded recursion, the shapes the guard accepts, their unique solutions |
| `ModelAbsSyntax.v`, `ModelAbsSem.v`, `ModelAbsTyped.v` | Replacing recursive calls by induction hypotheses |
| `ModelSound.v` | Soundness of typing and conversion in the model |
| `ModelNoInductives.v` | CIC without inductive types: with the criterion `no_positivity` (rejects every block), the trivial instance of the model records and the corollary `consistency_no_inductives` (no closed proof of `forall P : Prop, P` in an axiom-free environment); loads no Mutual/Nested file |
| `ModelGlobal.v`, `ModelAxioms.v`, `ModelBlocks.v` | Global environments, axioms, and the model of a well-formed environment |
| `Mutual/ModelRealizedEnv.v`, `Mutual/ModelGenericBlocks.v`, `Mutual/ModelGenvRename.v` | Generic mutual layer. Run 220 moved these files from `Nested/`. Since run 221 the generic model record `genv_model Sp Σ g`, the guard interface `guard_sound` and the generic block development `GM` live in `ModelGlobal.v`, with `GMRel` in `ModelRelBlock.v` and `GMB` in `ModelBlocks.v`. `env_model` and `realized_env_model` are instances of `genv_model`; since run 222 the record is split into `genv_fields` (the fields) and `genv_model` (`gm_ok` plus the coercion `gm_fields`), and `env_model` is the Definition `genv_fields (fun _ _ _ => True) Σ (genv_of ...)` (`env_gm` adds `genv_of_ok`; see `design/R222-mutual-generic.md`). `ModelRealizedEnv.v`: `realized_env_model` (a Definition) and its consequences. `ModelGenericBlocks.v`: the client names `G.*` (`G.env_model_cons`, `G.block_ok_of`, `G.realized_cons_*`) as instances of `GM`/`GMB`. `ModelGenvRename.v`: renaming of a `genv` (`GRen`, re-exported as `GR` by `Nested/ModelGenericBlockRealization.v`). See `design/R221-mutual-param.md` |
| `Nested/ModelObservations.v`, `Nested/NestedUnaryObservations.v` | Constructor/unary observation API (run 220, moved out of `Core/ModelInductive.v` and `Core/`): mixin functor `ModelObservations` over any host including `ModelInductive`, instance `ModelInductiveObservations` |
| `SupportedSpec.v` | The supported inductive types `only_supported` (review surface) |
| `ConsistencySpec.v`, `Consistency.v` | The consistency theorems and the admitted axioms (review surface) and their proofs |
| `CheckerConsistencySpec.v`, `CheckerConsistency.v` | The corollary for well-formed global environments (review surface) and its proof |
| `SupportedDec.v` | Decision procedures for the side conditions |
| `AccNExample.v`, `AxiomExamples.v` | Examples: an `Acc_rect`-style environment and the admitted axiom types satisfy the side conditions (they check the spec predicates, not `wf_ext`) |
| `Assumptions.v` | Instantiations for interactive assumption audits |

## Vendored ZF library

`SetLogic.v`, `ZFLibrary.v`, `ZFNat.v`, `ZFAcc.v` and the axioms restated in
`SetTheory.v` are taken from the formalisation accompanying Felicissimo, Leray,
Pujet, Tabareau, Tanter and Winterhalter, "Definitional Proof Irrelevance Made
Accessible" (LICS 2026), distributed under CC-BY-4.0. See [`NOTICE`](NOTICE)
for the source and the changes.

## Known limits

- Not covered: recursive mutual blocks mixing propositions and types in
  `Type`; nested containers, positivity up to reduction, and large elimination of strict
  propositions with data fields determined by indices (`plain_decl`);
  cofixpoints (the structural guard rejects them); primitive values (excluded by the
  empty-retroknowledge hypothesis); axioms outside `safe_axiom_type`, in
  particular Rocq's `eq_rect_eq` and `JMeq_eq`.
- Of the choice axioms of Rocq's standard library,
  `constructive_indefinite_description` (`IndefiniteDescription`,
  `ClassicalEpsilon`) and `epsilon_statement` (`Epsilon`) are covered;
  `constructive_definite_description` (`Description`, its premise
  `exists! x, P x` goes through the constant `unique`) and the propositional
  principles `relational_choice` (`RelationalChoice`) and
  `dependent_unique_choice` (`ClassicalUniqueChoice`) are not. All are true
  in a model of `IZFU_AC` (the last two and the definite description in
  every model of `IZFU`); only their shapes are missing.
- The choice examples of `AxiomExamples.v` follow the exporters' annotation
  rules; no exported environment with `Classical.choice` or the Rocq
  statements has been checked against the shapes.
- The theorems are about PCUIC typing at `structural_guard_checker`. The
  extracted checker runs at `accept_all_guard` (no guard condition), so its
  verdicts are not covered; a corollary for the checker's runs needs a
  structural Template guard coinciding with `structural_guard_checker` and is
  a follow-up.
- `funext_type` requires the types of `f` and `g` to carry equal annotations.
- `quot_sound_type` requires the two `Quot.mk` to be the same constant at the
  same universe instance; the annotations and the type argument of `Eq` are
  not matched.

Head translation and capture audits (with the same set-model load paths):

```coq
From MetaRocq.SetModel Require Import SetTheory NestedCapturePruning NestedCopyCaptures.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslationRenaming MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedCopyCaptures.ModelHeadTranslation.
Print Assumptions nested_translate_heads_supported.
Print Assumptions nested_translate_heads_rename.
Print Assumptions nested_head_capture_total.
Declare Module Z : IZFU.
Module H := ModelHeadTranslation.ModelHeadTranslation Z.
Print Assumptions H.nested_head_alias_interpretation.
Print Assumptions H.nested_head_alias_capture_interpretation.
```

Combined generic head/capture audit:

```coq
From MetaRocq.SetModel Require Import
  NestedGenericHeadCaptures NestedCopyCaptures NestedGenericHeadCapturesTests.
Import MetaRocq.SetModel.Nested.NestedCopyCaptures.ModelGenericHeadCaptures MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.ModelCapturesTests.
Print Assumptions nested_capture_arguments_compress.
Print Assumptions generic_head_capture_total.
Print Assumptions generic_head_capture_block.
Module GH := ModelGenericHeadCaptures.ModelGenericHeadCaptures Z.
Print Assumptions GH.generic_head_capture_block_interpreted.
Module GHT := ModelCapturesTests.ModelGenericHeadCapturesTests Z.
Print Assumptions GHT.ngh_hidden_head_interpretation.
```

The automatic lexical planner can be audited with:

```coq
From MetaRocq.SetModel Require Import NestedGenericHeadCaptures
  NestedGenericLexicalCaptures NestedGenericHeadCapturesTests
  NestedCopyCaptures.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCaptures.NestedLexicalHeadBindings MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedGenericLexicalCapturesTests MetaRocq.SetModel.Nested.NestedCopyCaptures.ModelGenericLexicalCaptures.
Print Assumptions nested_original_head_lookup.
Print Assumptions generic_lexical_capture_checked_block.
Print Assumptions ngl_sibling_pops_reused_marker.
Print Assumptions ngl_family_numbers_and_lexical_stack.
Module GL := ModelGenericLexicalCaptures.ModelGenericLexicalCaptures Z.
Print Assumptions GL.generic_lexical_capture_block_interpreted.
```

Constructor candidate compilation can be audited with:

```coq
From MetaRocq.SetModel Require Import NestedNumberedCompilation
  NestedGenericCompilation NestedGenericHeadCapturesTests.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedNumberedCompilationTests.
Print Assumptions nested_emit_planned_forest_total.
Print Assumptions nested_emit_copy_restores.
Print Assumptions nested_emit_copy_scoped.
Print Assumptions generic_compile_checked_block.
Print Assumptions generic_compiled_copy_ids_unique.
Print Assumptions nnc_nested_copy_constructors.
Print Assumptions nnc_protected_child_reports_missing_parent_capture.
```

Constructor-prefix erasure audit (continuing with `Z : IZFU`):

```coq
From MetaRocq.SetModel Require Import
  ModelNestedConstructorErasure ModelNestedCompilationTests.
Module CE := ModelNestedConstructorErasure.ModelNestedConstructorErasure Z.
Print Assumptions CE.emitted_copy_source_constructor.
Print Assumptions CE.erased_branch_interpretation.
Print Assumptions CE.erased_signature_injective.
Print Assumptions CE.erased_specialized_signature_set_model.
Module CET := ModelNestedCompilationTests.ModelNestedConstructorErasureTests Z.
Print Assumptions CET.nce_erased_box_set_model.
```

Source-to-emitted constructor counts can be audited with:

```coq
From MetaRocq.SetModel Require Import NestedCompiledArity.
Print Assumptions nested_abstraction_arity.
Print Assumptions nested_generic_instance_arity.
Print Assumptions nested_origin_child_arities.
Print Assumptions nested_emit_copy_constructor_counts.
Print Assumptions nested_emit_copy_declared_arities.
Print Assumptions nested_emit_copy_argument_split.
```

Constructor conclusion and uniform-capture certificates can be audited with:

```coq
From MetaRocq.SetModel Require Import NestedCompiledConclusion NestedGenericCompilation.
Print Assumptions nested_compiled_result_spine.
Print Assumptions nested_emit_copy_uniform_arguments.
Print Assumptions generic_compiled_original_conclusions.
Print Assumptions generic_compiled_copy_conclusions.
```

The constructor-record layer can be audited separately:

```coq
From MetaRocq.SetModel Require Import NestedConstructorRecords NestedGenericCompilation.
Print Assumptions nested_record_constructor_reconstruction.
Print Assumptions nested_record_constructor_unchanged.
Print Assumptions nested_record_constructor_annotations.
Print Assumptions nested_emit_recorded_forest_total.
Print Assumptions nested_recorded_copy_declared_arities.
Print Assumptions generic_compiled_records_metadata.
```

Original-constructor recording and executable pipeline regressions:

```coq
From MetaRocq.SetModel Require Import NestedOriginalConstructorRecords
 NestedCapturePruningTests NestedGenericCompilation.
Import MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedOriginalConstructorRecordsTests.
Print Assumptions nested_checked_original_metadata.
Print Assumptions nested_compiled_original_arities.
Print Assumptions nested_record_originals_total.
Print Assumptions generic_compiled_original_record_families.
Print Assumptions generic_compiled_original_record_arities.

From MetaRocq.SetModel Require Import
  NestedConstructorRecords ModelNestedCompilationTests.
Import MetaRocq.SetModel.Nested.NestedConstructorRecords.NestedSharedParameters MetaRocq.SetModel.Nested.ModelNestedCompilationTests.NestedSharedParametersTests.
Print Assumptions nested_restore_constructor_reconstruction.
Print Assumptions nested_record_capture_parameter_layout.
Print Assumptions nsp_pipeline_checked.
Module SharedParameterModel := ModelNestedCompilationTests.ModelSharedParametersTests Z NC.
Print Assumptions SharedParameterModel.shared_parameter_compiler_sound.

From MetaRocq.SetModel Require Import
  NestedFamilyArity NestedCompiledTests.
Print Assumptions nested_family_indices_complete.
Print Assumptions nested_family_generic_substitution.
Print Assumptions nested_family_generic_context_typed.
Print Assumptions generic_copy_family_source_scoped.
Print Assumptions generic_copy_family_call_count.
Print Assumptions generic_compiled_family_ids.
Print Assumptions nfa_partial_context_typed.

Print Assumptions nor_pipeline_records_compute.
Print Assumptions nor_mutual_pipeline_records_compute.
```

Reachable-family universe bounds and their unrestricted fixed-point agreement:

```coq
From MetaRocq.SetModel Require Import
  ModelNestedFibres ModelNestedTelescopeTests.
Module NF := ModelNestedFibres.ModelNestedFibres Z.
Print Assumptions NF.nested_paths_small.
Print Assumptions NF.nested_reachable_bound.
Print Assumptions NF.nested_fibre_set_small.
Print Assumptions NF.nested_fibre_set_equation.
Print Assumptions NF.nested_fibre_set_induction.
Print Assumptions NF.nested_fibre_guard_irrelevant.
Print Assumptions NF.nested_fibre_source_membership.
Module NFT := ModelNestedTelescopeTests.ModelNestedFibresTests Z.
Print Assumptions NFT.nfp_large_index_small_values.
Print Assumptions NFT.nfb_exact_values.
Print Assumptions NFT.nfb_unrestricted_source.
```

Nested specialization with separate universe cutoffs:

```coq
From MetaRocq.SetModel Require Import
  ModelNestedStratified ModelNestedTelescopeTests.
Module NS := ModelNestedStratified.ModelNestedStratified Z.
Print Assumptions NS.stratified_main_bound_small.
Print Assumptions NS.stratified_container_bound_small.
Print Assumptions NS.stratified_mutual_bound.
Print Assumptions NS.stratified_nested_set_model.
Print Assumptions NS.stratified_suboperator_set_model.
Print Assumptions NS.stratified_main_set_closed.
Print Assumptions NS.stratified_container_set_closed.
Print Assumptions NS.stratified_nested_induction.
Print Assumptions NS.stratified_nested_model_unique.
Module NST := ModelNestedTelescopeTests.ModelNestedStratifiedTests Z.
Print Assumptions NST.nst_nested_different_universes.
Print Assumptions NST.nst_recursive_change.
Print Assumptions NST.nst_main_leaf.
Print Assumptions NST.nst_main_calls_container.
Print Assumptions NST.nst_container_calls_main.
```

The telescope-signature adapter and its source-step correspondence can be audited
without adding choice:

```coq
From MetaRocq.SetModel Require Import
  ModelNestedTelescopeSignature ModelNestedTelescopeTests.
Module NTChoice := NoChoice Z.
Module NT := ModelNestedTelescopeSignature.ModelNestedTelescopeSignature Z NTChoice.
Print Assumptions NT.nested_guarded_small.
Print Assumptions NT.telescope_checked_local_typing.
Print Assumptions NT.telescope_value_inj.
Print Assumptions NT.telescope_source_constructor_step.
Print Assumptions NT.telescope_selected_nested_set_model.
Module NTT := ModelNestedTelescopeTests.ModelNestedTelescopeSignatureTests Z.
Print Assumptions NTT.nts_captured_list_set_model.
Print Assumptions NTT.nts_result_constraint_not_forgotten.
```


Reverse telescope reconstruction and fixed-point transport can be audited with:

```coq
From MetaRocq.SetModel Require Import NestedFixedPoint
  ModelNestedTelescopeReconstruction ModelNestedTelescopeReconstructionTests.
Import MetaRocq.SetModel.Nested.NestedFixedPoint.NestedFixedPointTransport.
Module NTR := ModelNestedTelescopeReconstruction.ModelNestedTelescopeReconstruction Z NTChoice.
Print Assumptions NTR.recursive_lam_membership.
Print Assumptions NTR.recursive_rebuild_typed.
Print Assumptions NTR.telescope_recompose.
Print Assumptions NTR.telescope_source_selected_equation.
Print Assumptions nested_realization_correspondence.
Print Assumptions specialized_container_correspondence.
Module NTRT := ModelNestedTelescopeReconstructionTests.ModelNestedTelescopeReconstructionTests Z.
Print Assumptions NTRT.ntr_exact_operator.
Print Assumptions NTRT.ntr_function_bounded_fibre.
Print Assumptions NTRT.ntr_propositional_annotation_requires_inhabitation.
```

Uniform constructor semantics and its existing-container fixed-point bridge can
be audited with:

```coq
From MetaRocq.SetModel Require Import
  SetTheory ModelNestedUniformTelescope ModelNestedTelescopeTests.
Import MetaRocq.SetModel.Nested.ModelNestedUniformTelescope.NestedUniformTelescope.
Print Assumptions nested_uniform_fields_complete.
Print Assumptions nested_uniform_result_complete.
Declare Module Z : IZFU.
Module U := ModelNestedUniformTelescope.ModelNestedUniformTelescope Z.
Print Assumptions U.nested_uniform_source_constructor_fits.
Print Assumptions U.nested_uniform_model_constructor_fits.
Print Assumptions U.nested_uniform_container_membership.
Print Assumptions U.nested_uniform_existing_container_lfp.
Module UT := ModelNestedTelescopeTests.ModelNestedUniformTelescopeTests Z.
Print Assumptions UT.nut_existing_model_membership.
```

Parameter definitions in the uniform-opening bridge can be audited with:

```coq
From MetaRocq.SetModel Require Import SetTheory NestedParameterLetInstantiation
  ModelNestedParameterLets ModelNestedSourceTests.
Import MetaRocq.SetModel.Nested.ModelNestedSourceTests.ModelNestedParameterLetsTests.
Print Assumptions nested_parameter_lets_telescope.
Print Assumptions nested_parameter_lets_fields.
Print Assumptions nested_parameter_lets_result.
Declare Module Z : IZFU.
Module PL := ModelNestedParameterLets.ModelNestedParameterLets Z.
Print Assumptions PL.nested_parameter_lets_model_fits.
Print Assumptions PL.nested_parameter_lets_computed_membership.
Print Assumptions PL.nested_parameter_lets_container_lfp.
Module PLT := ModelNestedParameterLetsTests.ModelNestedParameterLetsTests Z.
Print Assumptions PLT.npl_existing_model.
Print Assumptions PLT.npl_mixed_source.
```

Fresh-marker abstraction, typed normalization, and instantiation can be audited with:

```coq
From MetaRocq.SetModel Require Import
  SetTheory ModelNestedTypedReduction ModelNestedCompilationTests NestedGenericHeadCapturesTests.
Import MetaRocq.SetModel.Nested.ModelNestedTypedReduction.ModelNestedInstantiation MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.ModelNestedAbstractionTests.
Declare Module Z : IZFU.
Module NC := NoChoice Z.
Module Abs := ModelNestedInstantiation.ModelNestedInstantiation Z NC.
Print Assumptions Abs.nested_head_reduction_interpretation.
Print Assumptions Abs.nested_marker_under_binders_interpretation.
Print Assumptions Abs.nested_abstraction_interpretation.
Print Assumptions Abs.nested_modeled_abstraction.
Print Assumptions Abs.nested_declared_abstraction_instantiated.
Module AbsTest := ModelNestedCompilationTests.ModelNestedInstantiationTests Z.
Print Assumptions AbsTest.nmi_checked_box.
```


Constructor observations and actual container membership can be audited with:

```coq
From MetaRocq.SetModel Require Import SetTheory ModelNestedConstructorAbstraction
 ModelNestedConstructorAbstractionTests.
Declare Module Z : IZFU.
Module NC := NoChoice Z.
Module CA := ModelNestedConstructorAbstraction.ModelNestedConstructorAbstraction Z NC.
Print Assumptions CA.nested_observation_substitution.
Print Assumptions CA.nested_observation_reduction.
Print Assumptions CA.nested_observation_source_fits.
Print Assumptions CA.nested_constructor_abstraction_observation.
Print Assumptions CA.nested_declared_constructor_observation.
Print Assumptions CA.nested_constructor_abstraction_fits.
Print Assumptions CA.nested_abstraction_container_observation.
Module CAT := ModelNestedConstructorAbstractionTests.ModelNestedConstructorAbstractionTests Z.
Print Assumptions CAT.nca_existing_residual_fits.
Print Assumptions CAT.nca_instantiated_box.
Print Assumptions CAT.nca_existing_container.
```


Supplied residuals and modeled generic opening can be audited with:

```coq
From MetaRocq.SetModel Require Import
  SetTheory ModelNestedModeledOpening ModelNestedOpeningTests.
Declare Module Z : IZFU.
Module NC := NoChoice Z.
Module Opening := ModelNestedModeledOpening.ModelNestedModeledOpening Z NC.
Print Assumptions Opening.nested_residual_parameters_satisfied.
Print Assumptions Opening.nested_residual_marker_satisfied.
Print Assumptions Opening.nested_generic_container_source.
Print Assumptions Opening.nested_source_parameters_fit.
Print Assumptions Opening.nested_modeled_generic_opening.
Print Assumptions Opening.nested_typed_smashed_assignment.
Print Assumptions Opening.nested_typed_generic_opening.
Print Assumptions Opening.nested_typed_application_opening.
Print Assumptions Opening.nested_modeled_opening_operator.
Print Assumptions Opening.nested_modeled_opening_lfp.
Module OpeningTests := ModelNestedOpeningTests.ModelNestedModeledOpeningTests Z.
Print Assumptions OpeningTests.nmo_actual_constructor.
```

Recursive-arity opening can be audited without a choice operator:

```coq
From MetaRocq.SetModel Require Import
  SetTheory ModelNestedRecursiveOpening ModelNestedOpeningTests.
Declare Module Z : IZFU.
Module NC := NoChoice Z.
Module RO := ModelNestedRecursiveOpening.ModelNestedRecursiveOpening Z NC.
Print Assumptions RO.nested_realized_generic_opening.
Print Assumptions RO.nested_recursive_stage_model.
Print Assumptions RO.nested_recursive_container_realized.
Print Assumptions RO.nested_recursive_arity_sound.
Print Assumptions RO.nested_recursive_generic_opening.
Print Assumptions RO.nested_recursive_application_opening.
Module ROT := ModelNestedOpeningTests.ModelNestedRecursiveOpeningTests Z.
Print Assumptions ROT.nro_empty_family.
Print Assumptions ROT.nro_typed_application.
Print Assumptions ROT.nro_constructor_at_recursive_family.
```

The staged uniformity certificate now has a direct semantic locality adapter in
`ModelNestedStagedUniformity.v`, including opaque SProp proof leaves. A temporary
cross-branch compilation checks it against the actual recorded-count constructor
certificate; run `tools/test-staged-uniformity-capture.py --uniform-worktree PATH`
with a built uniform-parameter checkout. The primitive-capture fixture passes
that staged validation, but the newer nested core refuses the final Tree block.
Consequently this does not authorize a wholesale checker merge or establish
backwards comparison transport. See the Step 1 section of the handoff.

`ModelNestedStagedConstructorLocality.v` now carries this through original
constructor fitting and the staged `blockΨ`, deriving source scope, sorted
typing and parameter-let obligations from checked metadata. Its bounded form
uses only the existing modeled-family bounds. The completed-branch version now uses the exact global block operator:
`ModelGlobal.arities_rec_sound_source` establishes staged source soundness with
original branch interpretations, requiring branch equations only for actual
constructors. `completed_bounded_operator_locality` derives the resulting
operator equation below a modeled family.

`ModelNestedLawfulSlices.v` now carries this through the existing container's
least fixed point. It retains universe validity, abstract-instance stability and
valuation invariance, and derives a monotone specialized predicate operator whose
indices omit the fixed uniform prefix. `completed_uniform_specialization_exact`
proves equality of membership with the original global `block_lfp`; the operator
does not use that old fixed point as an oracle. The proof uses regional slicing
and guard-respecting index reconstruction, with parameter lets and SProp opacity
preserved. Staged source certificates, existing container monotonicity and
modeled-fibre bounds remain explicit prerequisites. Deriving those resources and
the coupled observed signature uniformly from checked nested declarations, then
integrating the general model extension and consistency, remains unfinished.

`ModelNestedSupportedSlices.v` derives the monotonicity and fibre bounds for
supported/plain singleton containers. `ModelNestedNonrecursiveFixedPoint.v`
identifies the direct interpretation of checked nonrecursive containers with
their block fixed point, connecting actual `ind_of` membership to uniform
specialization. The recursive case retains the global model's universe-bound
guard. The Box regression derives its staged source certificate from checking
and proves the specialization equation for actual global membership.

`NestedGenericActiveRefinement.v` exposes auxiliary calls hidden in
owner-relative closed leaves before numbering, preserving source certificates,
material terms and copy allocation. `NestedActiveCompilation.v` proves
preservation of emitted fields and constructors. `ModelNestedJointPositivity.v`
then proves covariance under simultaneous growth of explicitly listed heads,
given a joint source-shape certificate. Its constructor-observation proof now
supplies monotonicity of the actual `ctor_fits`, `ind_sem_v` and `blockΨ`
predicates. The generated rose/list regression computes the certificate for
both bodies. Deriving these certificates uniformly from arbitrary nested
expansions remains open: owner-relative closed leaves can contain negative
auxiliary occurrences, so the original expansion certificate alone does not
establish simultaneous covariance.

`ModelNestedJointCompilation.v` transports finite joint source certificates
through head translation and lexical compilation, including retained captures
lifted under binders. It derives covariance for the compiled observation family
and positivity of numbered fields exposed by active refinement. Its binding
obligations concern original lookups and capture prefixes, without an additional
positivity check on emitted syntax. Regressions cover two heads mapped into one
mutual block, constructor lets and an invalid active capture. General source
certificate extraction and transport of arbitrary zeta-based field certificates
remain open.

The planned general certificate-extraction lemma is false for the original
one-pass emitter. A checked `Rose A` with a field `Box (Rose A)`, used by `Tree`, leaves
`Box(active_head)` after opening and compilation. The source is accepted by
Rocq and the extracted public checker. The refinement, abstraction and
compilation regressions exhibit this field, and
`nested_active_has_no_joint_certificate` proves that no existing joint
certificate describes it, with or without captures. The existing conditional
results remain valid. See the
[handoff](NESTED_MODEL_HANDOFF.md#obstruction-to-the-proposed-general-extraction-lemma)
for the exact proof obligations.


`NestedRepeatedSpecialization.v` follows the repeated specialization described
in PLDI 2026 §3.1. A structurally recursive pass revisits specialized constructor
views using a source-certified reopening provider, permits new copies, and
preserves each existing opening's abstraction and recorded uniform count.
Syntax computation is independent of proof transport. A finite sequence of
passes connects to the existing numbering pipeline through
`generic_number_specialized_block`.

`NestedRepeatedSpecializationTests.v` supplies a declared-source Box provider
and revisits the checked expansion of `Rose Tree`. Two passes introduce a Box
copy and expose its link to the existing Rose copy. Actual numbering and
emission produce the expected three-family block. Its copied constructor types
equal the assembled target metadata; `NestedRepeatedCheckingTests.v` proves
full production checking and supported/plain membership.
`ModelNestedRepeatedSpecializationTests.v` proves covariance for the emitted
observations and actual block operator. The regression supplies the empty
capture prefixes and recorded one-parameter call entries explicitly.

The general reopening provider and a source-founded completion schedule remain
open, as do general capture/bounds and semantic correspondence obligations.
The active-name inspection is diagnostic, not an additional acceptance rule.
The previous numbering API remains available and production acceptance is
unchanged. See the [handoff](NESTED_MODEL_HANDOFF.md#repeated-specialization-following-pldi-2026-31).


`NestedParameterViews.v` follows the artifact's structured parameter
substitution. It preserves nested actuals through lifting, substitution,
universe instantiation, parameter lets, and constructor specialization.
Reification agrees exactly with ordinary annotated terms and
`nested_generic_constructor_instance`; these syntax views do not by themselves
assert positivity. Recorded uniform counts are preserved, including zero.

`NestedParameterViewOpening.v` consumes certified single-payload wrapper
sources and recurses structurally on their actual parameter views. It needs no
pass count. `NestedParameterViewsTests.v` derives the Box catalog from source
metadata: one revisit now reproduces the previously checked Rose/Box target.
For every depth `n`, Box towers over an active head become fully exposed with
exactly `n` copies. Actual emitted observations inherit the existing covariance
theorem. The catalog and its source-schema evidence remain explicit; general
recursive-container specialization, positivity extraction, capture/bounds and
semantic correspondence remain open. See the
[handoff](NESTED_MODEL_HANDOFF.md#structured-parameter-views-and-terminating-wrapper-opening)
for the artifact mapping and precise scope.


`NestedPolynomialOpening.v` extends this to directly recursive, multi-constructor
sources with one uniform parameter and no indices. Parameter fields specialize
their actual view; self fields reuse the allocated family. Source preservation
and an exact finite allocation formula are proved with guard checking enabled.
The prior unary-wrapper certificates embed into this interface.

`NestedPolynomialOpeningTests.v` derives List source certificates, reopens List
through the parser, and proves arbitrary-depth List towers expose all active
references with one copy per level. Actual emitted constructors match the
fully checked Tree/List block. `ModelNestedPolynomialOpeningTests.v` connects
that emission to covariance. This still requires an explicit source catalog;
nested source fields such as `Box self`, general dependent captures/indices,
and the full model correspondence remain outside this interface.
Run 97 (2026-11-20): new NestedMvpBornSortEq.v (two-sided oracle sort test mvp_seqb for the born field, sound by antisymmetry + type_Conv/conv_Sort; one-sided leq shown unsound without a compile-time tUp, D97-1) and NestedMvpBornLevelsSrc.v (table level set extended with the source block, consb_l, okb_n3s; for level CumulativitySpec.616 lost in the pre-env, key 41). Real env (Q1): sort gaps 26-30/6/7/55-57 are strict; 72-77 mis-chained; Box(and..) failure is a probe artifact (sprop flags), not a level omission. Re-measure probe timed out. Gate unchanged, PA identical.

Run 98 (2026-11-20): new NestedMvpBornPre.v (D97-2: on_inductive of the pre-env block md2 from the renamed top md0 via zeta + norm_g, extended level set global; needs the top wf at the pcuic criterion, KK gives mvp_true_pc). D97-1 (a) stopped: no lift view constructor, arg tUp circular with captures. Real env (prop flags): allb_n3e@Ls fails 7 keys (inst_check), copy_capb_n3_l fails 67/78, n4 gains 0, Ls\L empty (616 not in md0). Gate unchanged, PA identical.
Run 99 (2026-11-21): D98-2 done (NestedMvpZetaTypingG.v, NestedMvpBornPreG.v: zeta on_inductive and BornPre at any criterion, incl. mvp_true_pc). D98-1 as parallel view NestedMvpBornUp.v (nfu_plain/nfu_up, type_Up typing, n3u born checks with strict upb arm) + ModelNestedBornUp.v (interp erases tUp); consuming it in the copy block needs mpos_up in ModelRecursive and a lift-aware criterion (D99-1). Real env: copy_capb 67 failures = 64 args (29 tUp, 24 lambda, 8 other, 3 tInd) + 14 beta + 15/18 lead; key 29 sort pair equal, 26/27/28/30 strict. Gate unchanged, PA identical.
Run 100 (2026-11-21): NestedMvpArgSOpen.v: general source-environment open arg arm mvp_sopen_arg_mb (typed in arities_env Σ kn md on the kn-renamed argument, generic levels_all; swap involution transports to Σt) + n5 args_capb with old-implies-new and soundness (copy_subslet_tgt_n5), no new hypothesis. Real env copy_capb at L: 67 -> 51 failures (16 newly pass); remaining 16 lambda, 2 tUpA, 3 tApp, 3 tInd, 24 tUp args + 14 beta + 15/18 lead. n5 not yet consumed (D100-1); copy-body refs/LetIn need D100-2. Gate unchanged, PA identical.
Run 101 (2026-11-21): NestedMvpInferZ.v (let-aware inference twin mvp_infer_cvz with sound tLetIn case, old-implies-new), NestedMvpArgSOpenZ.v (sopenz arm, n6 args layer, copy_subslet_tgt_n6), NestedMvpBornN5.v (generic acb-parameterised atl/copy_capb/born_okb_gu, n5/n6 instances, old-implies-new from n3u, soundness copy_subslet_tgt_atl_n5/n6). No existing .v edited, no new hypothesis. Real env copy_capb at L: n5 = n6 = 51/78 failures (LetIn inference gains 0). Gate unchanged, PA identical.
Run 102 (2026-11-21): diagnosis only (probe P1): of the 24 failing non-tUp args of copy_capb_n6 at L, every param type is closed and infers a sort; first failures split into copy-body refs (13,24,25,56: option (b)), levels outside L (Box/eq sType levels: 26,29,39,56), delta-under-lift mismatches (10,21,49,62,63), same-skeleton comparison failures (16,20,21,22,27,28,30,50,54) and tUp chains with mismatched inner/outer sorts (64-67). Nothing built (each class needs a decision or a deeper sort-level print). Gate unchanged, PA identical.
Run 103 (2026-11-21): D99-1 done: `mpos_up` (lifted recursive argument; interp erases tUp) added to `mpos_arg` (ModelRecursive.v; pos_arg_mono/pos_arg_sub2/ModelRelBlock pos_shape_of_positive extended), new SupportedPositivityUp.v (`prod_ind_shape_u`, `plain_tel_u`) and ModelNestedPosUp.v (`mpos_of_positive_u`/`mpos_of_comparison_u` with the top-level lift rule, `postel_of_u`, `nested_constructor_view_u` over run-99 `nfu_up` fields, `specialized_constructor_model_telescope_u`). D99-2 measured, not built: of 68 lift-headed born-table key args, 31 fail arg_capb_n6; re-sourcing the innermost lift to the referenced sort fixes only 2 (entries 6/7 arg 1), the other 29 already have exact source sorts. Gate unchanged, PA identical.
Run 104 (2026-11-21): diagnosis probe + re-measure (2 probes). Built, not wired: NestedMvpRechain.v/ModelNestedRechain.v (`mvp_rechain`/`mvp_rc_arg`: lift chain resorted from the inductive core sort to the param declared sort; structural + interp invariance lemmas) -- on the real block failing table args 58->47, all-args entries 30->37, all 17 needed sort pairs valid under the real constraints (certified checker); NestedMvpEnvLevels.v (`mvp_env_levels`, `mvp_tab_levels_e` = run-97 set + env constant/inductive levels, proved global) -- the C2 levels (CumulativitySpec 616/639/.../754, from conv_branches/conv_mfixpoint bodies) are global, gain entry 41 only. Gate unchanged, PA identical.
Run 105 (2026-11-21): built, not wired: NestedMvpConvZ.v (trace-checked conversion with Prod/Up/Up-Ind/Sort congruence + delta under lift, `mvp_cv_d3_sound`), NestedMvpArgSOpenZ7.v (n7 args layer, old->new + soundness), NestedMvpRechainD.v/ModelNestedRechainD.v (rechain under binders, interp invariant). Real block (P3, upb-always-true oracle): failing table args 47->24 (L) / 21 (Le), all-args entries 37->58 / 61; 1440=526 under real constraints. Gate unchanged, PA identical.
Run 106 (2026-11-21): built, not wired: NestedMvpRechainTyping.v (rechain/rcd results eq_term/convertible to original under two-sided eqsb conditions, retyping), NestedMvpInferS.v + NestedMvpArgSOpenZ8.v (two-sided inference sort checks; no real-block gain), NestedMvpConvZT.v + NestedMvpArgSOpenZ9.v (C4 fix: trace oracle at the intrinsic sort, `mvp_cv_d4_sound`). Real block (upb-always-true): failing args 21->10, all-args entries 61->69; certified with leq0_universe_check: 19/19 rechain pairs, 25/30 two-sided pairs (5 fail, so some gains are not real-oracle valid). Gate unchanged, PA identical.
Run 107 (2026-11-21): built, not wired: NestedMvpOrcTab.v (table lift oracle `mvp_orc_tab` + restricted-constraint certification `mvp_tab_certw`/`mvp_tab_filterw`, sound via leq_sort_subset). Real block: 130 candidate sort pairs, 115 certified true, 15 false under the real constraints (full check); per-arg re-measurement not run (both probes OOM). Code 81 (copies absent from arities_decl md; needs transport lemma + hcpsa relevance = decision), Up(Ind def) (def has no variance: conv_up_Ind inapplicable, unsound), 22/0 (tUpA annotation differs only in binder annotations) diagnosed. Gate unchanged, PA identical.
Run 108 (2026-11-21): built, not wired: NestedMvpInferA.v (alpha-tolerant tUpA inference twin `mvp_infer_cva`, binder names ignored via `mvp_anb` -> eq_term -> alpha_convSpec0_closed; sound). Real block: n9 under certified table oracles: refl+ok115 67 failing args / 22 entries, adding the 15 false pairs changes nothing, true-except-15 = all-true (10/69), so the 15 false pairs never cause a failure (collector `mq` artifacts); the 57 extra failures come from n9 queries outside the collected candidate set (real count in [10,67]). 22/0: `mvp_infer_cva` succeeds where `mvp_infer_cvs` fails. Gate unchanged, PA identical.
Run 109 (2026-11-22): no theory change. upb recorder (design/upb-recorder: n9 check extracted to OCaml with the oracle as a parameter, logging closure; untrusted, reproduces P4 exactly): the check queries 164 non-reflexive pairs, of which run 107 had collected 113; 51 new, 49 certified by mvp_tab_certw (C.v, 1040 s), 2 false under the full constraints (BA.782 <= MROption.136, option instance cumulativity). Real env (P5, 1533 s, 2.96 GB, VERIFIED): refl+ok115+C49 26 failing args / 53 entries; +2 false pairs = all-true 10/69. Decision D109-1 (template option instances). PA identical.
Run 110 (2026-11-22): template polymorphism in the comparison, not wired. NestedMvpConvTmpl.v: meet-instance step mvp_cv_tmpl (T ~> Up M ~> M ~> Up M ~> B through M = tInd i w (strip args) at the parameters' level; only conv_up_Ind/type_Lower/type_Raise, no new rule; oracle queries via mvp_upw = upb or arg lift pair + syntactic inclusion), mvp_cv_d5 := d4 || tmpl, sound. Set model: no change (em_var/up_ind_sem). NestedMvpArgSOpenZ10.v: n10 arg check over d5. Real env (P6, 1539 s, 2.95 GB, VERIFIED): n9||n10 under refl+ok115+C49: 10 failing args / 69 entries all-pass (was 26/53); all 16 option args pass without the false pair. PA identical.
Run 111 (2026-11-22): not wired, no existing .v edited. NestedMvpArgCoverN10.v: n9 ⊆ n10 (S inference monotone in cv; n9 || n10 = n10). NestedMvpArgSOpenZ11.v: n11 = n10 over the alpha-tolerant mvp_infer_cva, sound (same hypotheses). NestedMvpArgCoverN11.v: n10 ⊆ n11. Real env (VERIFIED): n11 under refl+ok115+C49 10/69 (P7, 1479 s); 22/0 needed one new query PCUICCumulativitySpec.554 <= .82, certified (cert111); with it 9 failing args / 70 entries all-pass (P8, 1462 s, 2.94 GB). D107-2: BasicAst.def is not template in real Rocq (Equations disables Auto Template Polymorphism), so the quoter output is faithful; fixing needs #[universes(template)] on def plus re-quoting (D111-1). PA identical.
Run 112 (2026-11-22): diagnostics only, not wired, no .v edited, PA identical. Born route on the real block (78-entry table built under orc_f, checked under refl+ok115+C49+C111+139 newly certified pairs; 8 recorded pairs FALSE, e.g. succ-containing copy sorts). Q2 [V]: closure/copies_valid/origs/recb/ctors-red OK; allb fails 17 keys; ctors lead 9 15 18 20; consb 41; copy_capb at Le 13 entries (args D107-1/D111-1, new rechain gap 6 7, beta 14, lead_yb 15 18); gu hard-codes L (29 39 41 need Le). keyb [recorder]: 21 keys fail (beta/order/s2). Wiring plan and D112-1..6 in NESTED_MODEL_HANDOFF.md; recorder in design/upb-recorder/r112/.
Run 113 (2026-11-22): not wired, no existing .v edited, PA identical. NestedMvpCopyArity.v (generalised copy agreements mvp_cpsa_r / mvp_mt0_r with relevance+name, old hcpsa/hmt0 as instances, born instance mvp_bshare_cpsa_r), NestedMvpSrcArity.v (source arity env declaring the copy arities: rename agreement, typing transport, wf), NestedMvpArgSOpenZ12.v (n12 = n11 || source-with-copies arm, sound), NestedMvpBornN12.v (level-parametrised twin mvp_born_okb_gue, old as instance, per-entry soundness for acb n12; rechained variant without soundness, D113-1). Real env P13 [V]: Le = mvp_tab_levels_e; copy_capb at Le with n12 fails 14 15 18 26 27 28 30 only (13 24 25 56 and 6 7 fixed, raw args); rechaining adds nothing.
Run 114 (2026-11-23): no theory change, not wired, PA identical. Re-recorded and re-certified universe queries after the BasicAst re-quote (design/upb-recorder/r114): table under orc_f has 75 entries; cert2 = 289 certified pairs, 17 false (fixed point). Real env [V] P14/P15: GUE false; copies_valid now fails (All2 copies 33/43, beta-redex field, D114-1); copy_capb at Le fails 11 12 14 15 18 26-30 39 47 64 74; n12 args 26/3 27/1 28/1 30/1 still fail before the template step (Lambda/Up inference, D114-2); allb 17 keys (8 structural, rest false succ-pairs), lead 9 15 18 20, cons 41; keyb [R] beta 1 3 11-14, copy order 15 16 18, s2 19 33 43 47 48 69-74.
Run 115 (2026-11-23): not wired, no existing .v edited, PA identical. NestedMvpNormGen4.v (untrusted generator, lift-through-inductive arm; certificates replayed by mvp_nred2), NestedMvpConvCert.v (certificate-checked conversion oracles c6/c7, mvp_cv_d7 with mvp_cv_d7_sound), NestedMvpArgSOpenZ13.v (n13 = n12 || d7 arm, old-implies-new, sound), NestedMvpBornN13.v (acb n13, GUE old-implies-new, per-entry soundness). Real env [V] P16: table 78 entries (3 new prod keys 55-57), copies_valid passes (D114-1 closed); n13 args still fail 2603 2701 2801 2902 3001 4700 4701 5500 6701 7700 (only 3902 fixed); copy_capb at Le fails 11 12 14 15 18 26-30 39 47 55-57 67 77. cert4 = 302 certified pairs, 23 false (fixed point). 7 args stop at one leaf needing a raise through nested template inductives (D115-2); 3 are a Prod-level sort mismatch, not a conversion (D115-1); ddeps/dtype/cap_tel sub-checks block 27 28 29 39 55 56 57 (D115-3).
Run 116 (2026-11-23): not wired, no existing .v edited, PA identical. NestedMvpConvRup.v (decidable raise through nested template inductives: mvp_ru by conv_up_Ind + conv_Ind, oracle mvp_cv_d8 with mvp_cv_d8_sound), NestedMvpArgSOpenZ14.v / NestedMvpBornN14.v (n14 = if n13 then true else d8 arm; old-implies-new, sound down to copy_subslet_tgt_n14, mvp_born_okb_gue_n14_of_n13), NestedMvpArgSOpenD15.v / NestedMvpBornN15.v (n15: dependent pass with conversion-aware parameter-type and safety tests; copy_subslet_tgt_n15, mvp_born_okb_gue_n15_of_n14). Real env [V] P17: 78 entries, copies_valid passes; raw n14 args fail 2603 2701 2801 3001 (2902 4700 4701 5500 6701 7700 fixed); copy_capb at Le (n15) fails 11 12 14 15 18 26-30 39 55-57 (47 67 77 fixed). cert5 = 307 certified pairs, 29 false (fixed point). The four remaining args are eta-reduced predicates from convSpec0 that the elaborator leaves uncoerced: no existing rule types them, closing needs an elaborator change (D116-1). 55-57 need a conversion-aware capture-binder check (D116-2), 29 39 a stronger oracle in the index check of the per-entry cap (D116-3).
Run 117 (2026-11-23): not wired, PA identical, existing files edited with timings within 3% (handoff section 0). T1: the elaborator eta-expands a non-lambda function used at a product with lifted domains (NestedMvpElabEta.v, used by NestedMvpElab.v / NestedMvpElabD.v; pin now modulo eta, D117-1; two lift-count pins of NestedMvpElabTests.v updated). T2: capture binders accept a recorded sort equal to the inferred one for the oracle (NestedMvpCapSort.v, mvp_cap_sort_cvb_sound; additive in mvp_cap_binder_wb, NestedMvpTarget.v). T3: the index test of the born copies is parametric in a sound conversion oracle (class mvp_cvx_sound, Section Copy of NestedMvpCtorTyping.v and NestedMvpBornIxC/IxW/Typing/Idx/Ctor/Old.v generalised with the old statements as instances; NestedMvpBornGx.v / NestedMvpBornGxS.v: acceptance mvp_born_okb_guex, instance d8, consumers). Real env, Rocq probe P18 under the re-certified table (78 entries, cert7 = 320 pairs, 31 false): copies_valid, args, recb, origs, closure, ctors red, consb pass; cap with the d8 index oracle fails 11 12 15 18 (lead check) and 14 (beta key); allb fails on 21 keys, ctors lead on 9 15 18 20. Recorder only: keyb fails on 1 3 11 12 13 14 15 16 18 and takes 1343 s, all of it in six recomputations of mvp_compile (231 s each) inside mvp_beta_ccopyb / mvp_beta_lccopyb. Decisions D117-1..4 in NESTED_MODEL_HANDOFF.md.
Run 118 (2026-11-24): not wired, PA identical, existing files edited with timings in handoff section 0 (largest make-level increase +2.7%; two 4-5 s files +3.7% / +3.9% in isolation). D117-2: the lead check of the copies and the beta-lead test of the beta key are parametric in a sound conversion oracle (class mvp_cvy_le, mvp_beta_key_okb_wylx; Section Copy of NestedMvpCtorTyping.v and NestedMvpBornIdx/Ctor/Old.v generalised, old statements as instances); NestedMvpBornLx.v: acceptance mvp_born_okb_gulx with the lead oracle and the key check as parameters, certified instance mvp_born_okb_gul8 at mvp_copy_cvy8 = d2 or d8, consumers. D117-3: NestedMvpBornKeyS.v, key check reading the compiled block from the shared table (mvp_born_keyb_sh, equal to the gate's test on the real table constructor, 0.7 s instead of 1343 s in the recorder), mvp_born_keyb_shx, candidate acceptance mvp_born_okb_gul8x. Real env, Rocq probe P19 under the certified table (356 pairs, 58 false, fixed point): 78 entries; cap fails 11 14 15 18 (12 fixed); allb fails 15 18 26 34 36 37 38 39 49 50 62-67 (55 56 57 69 71 fixed); ctors lead 9 15 18 20; key check: beta 1 3 11 13 14 15 18 (12 fixed), copy order 15 16 18; closure, ctors red, cons, copies_valid, args, recb, origs pass. The acceptance is still false. Not built, decisions needed: D118-1 (moved type arguments put the copy one universe above the container: 14 allb keys need l+1 <= l), D118-2 (old copies are read in two blocks with different sorts: beta keys 1 3 13, and the arity-agreement hypothesis hcpsa is not provable for the real table), D118-3..6 (dependent late fields, tProj inference, def instance cumulativity on entry 11, late-field checker). Recorder and outputs in design/upb-recorder/r118/.
Run 119 (2026-11-24): not wired, PA identical, existing files edited with isolated timings in handoff section 0 (three 3-5 s files between +3.8% and +6.9%, under the limit; gate evaluation unchanged). T1: NestedMvpInferP.v, the annotated inference with a projection case (mvp_infer_cvp, mvp_inst_check_cvpi, sound by type_Proj). T2 / T4: the copy typing chain and the born consumers are parametric in a sound lead check lic and a sound sort check lsc for late fields (NestedMvpLateG.v, NestedMvpBornLeadX.v, NestedMvpBornLeadGx.v; Section Copy of NestedMvpCtorTyping.v and NestedMvpBornCtor/Idx/Old/All/Body/GxS/Lx.v generalised, old statements as instances); order test mvp_order_gb accepting late fields that mention the leading fields. NestedMvpBornLp.v: candidate acceptance mvp_born_okb_gul9 (lic = mvp_lic_p, lsc = mvp_lsc_p, key check mvp_born_keyb_shg), implied by gul8x, consumers. T3: beta typing chain at a reference block (NestedMvpBetaMt.v, mvp_beta_redc_typed_mt, born_ctor_typed_gb_mt). Real env, Rocq probe P20 under the r119 certified table (377 pairs, 79 false, fixed point): 78 entries; closure, ctors red, cons, copies_valid, recb, origs, args pass; allb fails 15 18 26 34 36-39 49 50 62-67 (unchanged); capb fails 11 15 18 (14 fixed); ctors lead fails 15 18 (9 20 fixed); key check fails 1 3 11 13 15 18 on beta only (order fixed on 15 16 18, 14 fixed; 11 15 18 when read in the born block); mvp_born_okb_gul9 is false. Root causes: moved type arguments (D118-1; option (A) decided during the run: first layers built, NestedMvpBornSortA.v (mvp_cap_sort_a, a sort-typed capture counts at the sort of its value, old implies new) and ModelFibreSmall.v (ind_sem_fibre_in_univ, ind_sem_forced_in_univ: the fibre of a copy lives at the sort of the container), consumed by nothing; Rocq probe P23: with that sort no copy is raised above its container, 78 keys of 78, and the sort test of the born fields fails on no key, fourteen today; build stopped at an obstacle: such a copy is refused by PCUIC check_ind_sorts, on which nested_target_step_born_env and the born environment rest, see design/D118-1-copy-sort.md); raise through list / def lacking sort equality by the oracle and lift composition in the check (15 18); wrong direction in the elaborated term (11); the native typing data has no projection bodies nor tProj annotations (conv_quot_lift / conv_quot_ind of 15 18); layout of the copies of 15 18. See NESTED_MODEL_HANDOFF.md, run 119 block, decisions D119-1 to D119-6.
Run 120 (2026-11-24): not wired, PA identical, gate evaluation unchanged (no gate file depends on an edited file); isolated timings in handoff section 0 (one 3 s file at +3.4%, under the limit). T1: NestedMvpConvRup2.v, the raise check with oracle sort equality and lift composition (mvp_cv_d9, sound), NestedMvpBornL10.v, the acceptance mvp_born_okb_gul10 over it with generic monotonicity of every conjunct in the conversion oracle. T4 (D118-1, option B): built as a mode of the born key (mvp_ftk, mvp_bixn_key_b, NestedMvpBornKb.v), in the hybrid form (a type-valued argument is kept when its locals are capturable, moved otherwise); design/D118-1-copy-sort.md section 10. T7: projection annotation, the quoted environment carries the projections of primitive records (PCUICNativeTypingData.v) and the elaborator annotates them and the tProj nodes (NestedMvpElab.v, NestedMvpElabEta.v); no pin changed. T2: NestedMvpBornMt.v, the consumer theorems at a reference block and the acceptance mvp_born_okb_gul11 with the key check read at the born block. Rocq probe P24 (mode kb, 383 certified pairs): closure, allb, ctors red, cons, copies_valid, recb, origs, args pass on all 78 entries; cap fails on 11 15 18, ctors lead on 15 18, key check on 11 15 18; gul11 false. Remaining causes (handoff section 2): entry 11 (lowering against a delta-unfolded argument), conv_iota_irrel (conclusion index through trailing lets), beta fields after a born field; hcpsa is genuine on the originals route (decision D120-4).
Run 121 (2026-11-24): not wired, PA identical, gate evaluation unchanged (no gate file edited or dependent in its computation); two existing files edited, additively: NestedMvpCtorTyping.v (three edits, +0.9%, +1.0%, +0.7% in isolation) and NestedMvpBornCtor.v (+2.7%). T0: complete inventory of the failing sub-checks of the acceptance on the real block of typing (design/R121-inventory.md): 91 rows at the start, 88 at the end, on entries 15 and 18 only (the keys on the KK-compiled convSpec0 block), in classes c2 (conv_iota_irrel conclusion index, 6 rows), c3 (beta field after a born field, 58), c6 (open beta arguments, 24, new); new class c5 (the replaced step of convSpec0 is refused by the old capture gate mvp_nested_cap_okb) is outside the acceptance. T1: NestedMvpConvD10.v, the certified delta step under a lift on either side (mvp_cv_d10, sound), NestedMvpBornL11.v, the acceptances mvp_born_okb_gul12 / gul12b / gul13 and their consumers; entry 11 now passes. T3 step (a): copy_fields_typed_gbl over an abstract field-domain list (copy_fields_typed_gb is the instance); step (b) up to the constructor: the born-aware list mvp_beta_fdl_b, copy_fields_typed_gbb, copy_ncc_typed_genl / copy_ncc_typed_genb, the born-aware fields test and key check mvp_beta_key_okb_gb and the lead check without its first conjunct mvp_born_leadb_x2 (NestedMvpBornFields.v), born_ctor_typed_gb_mtl and born_ctor_typed_gb_mtb (NestedMvpBornCtorB.v): a constructor of a born key is typed although a beta field follows a born field; on the real table the lead check without that conjunct passes on all 78 entries (recorder only); the acceptance chain above the constructor theorem is not built, so no acceptance uses the new checks yet. T2 not built: its premise is false (in the compiled container the trailing lets of conv_iota_irrel are assumptions; decision D121-1). T4 not built; hcpsa measured still false on the originals route in mode kb. T5: design/R121-after-acceptance.md, the chain from the acceptance to the gate link by link (routine part 2800-4900 lines; three non-routine items: D121-1, D121-2 = the container block, and the copy-contains-container link L6). Final Rocq probe P25 (verified; 5848 s, certified table of 384 pairs): 78 entries, closure / ctors red / cons / copies_valid / recb / origs / raw args / allb pass on all, cap and ctors lead fail on 15 18, key check fails on 15 18 at bsh_mt (and also on 1 3 13 at msh_mt), mvp_born_okb_gul12 = gul12b = gul13 = false; entry 11 passes everything.
Run 122 (2026-11-24): not wired, PA identical, gate evaluation unchanged (live gate and NestedMvpTarget.v untouched). T0 (D121-1 a, outside setmodel/ by approval): the lets of conv_iota_irrel are bound before all its premises (pcuic/theories/PCUICCumulativitySpec.v, two steps; the first step alone did not close class c2); universe table re-certified on the reordered environment, 384 true / 32 false, identical to run 121, fixed point. T1: the acceptance chain above the run-121 constructor theorem: mvp_born_ctorsb_n3x2 (NestedMvpBornLeadGx2.v), the born-aware constructor theorems at the declared block (NestedMvpBornMtB.v), the born-aware entry and key checks and the acceptance mvp_born_okb_gul14 (NestedMvpBornL12.v), implied by gul13. T2 (class c6): the open-argument oracle is a parameter of the born beta checks (NestedMvpBetaX.v; NestedMvpCtorTyping.v, NestedMvpBornFields.v, NestedMvpBornCtor.v, NestedMvpBornCtorB.v, NestedMvpBornMtB.v, NestedMvpBornL12.v edited additively, old names kept as instances at the gate's oracle); the subset-selection oracle mvp_xoko_x (NestedMvpXOracleS.v) with its soundness mvp_xoko_x_sound (NestedMvpXOracleSTyp.v); the acceptance mvp_born_okb_gul15 (NestedMvpBornL15.v), implied by gul14, with the constructor theorems born_ctor_*_lv15. T4: design/R122-L6.md (link L6: copy = container stands with the copy sorts of mode kb) and its abstract layer ModelNestedBornRealBwd.v (born_copy_realization_r, for a ranked table; the table of typing is cyclic through key 18, so the instance needs a composed layer or the born route on convSpec0). T3: design/R122-convSpec0.md: convSpec0 measured as a born top block; blocker: Γ is a non-uniform parameter (mvp_block_okb false), which needs a model-level change or declaring Γ as an index; nothing built, decision needed. T5: mvp_cap_sorts_okb_u false on entries 11 12 23 24 is a recorder artefact (13 universe pairs never asked; all 13 certified true); no theory change, the declared born block is unchanged. Final Rocq probe P26 (14250.6 s, 6.0 GB): mvp_born_okb_gul15 = true on typing through the arm gul15b (78 entries; gul13, gul14 false); the acceptance is on the present layout and under the certified universe table as oracle, nothing wired. The standalone acceptance test (D121-4) did not finish inside the time box; its sources are archived in design/upb-recorder/r122/acc/.
Run 123 (2026-11-25): not wired, PA identical, gate evaluation unchanged (live gate untouched, no existing .v edited; five new theory files, about 26 s). T1/L1: the final born acceptance as one named predicate mvp_born_okb_final (NestedMvpBornFinal.v: the arm gul15b at mvp_acb_n15, its inversions, its converse, the per-entry facts of the typing chain). L2 is NOT closed and is larger than estimated in design/R121-after-acceptance.md: the consumer theorems of the born chain (_lv15, _mtb) type the old born compile at the lifted sorts mvp_cap_sort (syntactic test), whereas the accepted table emits the n2 compile at the oracle sorts mvp_cap_sort_u; the body check of the emitted block is the named premise mvp_born_final_bodies; decision D123-1 needed (how to state the typing chain at the oracle sorts). T2/L3, L5: the born step nested_target_step_born_final (NestedMvpBornFinalStep.v) and its model layer mvp_kkb_step_final, mvp_kkb_env_model_final (ModelNestedKKBornFinal.v): no old-chain hypothesis, the final acceptance is the only decidable hypothesis on the block besides parameters-are-assumptions and mvp_born_origs_itargetb, and the only open premise is L2; L3b is void on typing (0 of 179 born fields take the lift arm, recorder). T3: the fold mvp_mutualize_kkb with the born compile at the replaced steps, its decidable check mvp_kkb_envb and the environment theorem mvp_kkb_env_model_fold over per-step certificates mvp_kkb_cert whose two non-decidable fields are L2 and L6 (ModelNestedKKBornFold.v; tests on the toy environments in ModelNestedKKBornFoldTests.v). T4 (L6 on acyclic tables) not attempted: assessment in the handoff (the consumer of kx_real is stated for the flat-key layout, decision D123-4). T5: the 397-pair table is adopted (design/upb-recorder/r123/cert/cert397.txt); setmodel/tests-long/ (outside the default build; make long-test, make -j3 long-test-par) verifies in Rocq that the final acceptance and every decidable hypothesis of the born step hold on PCUICTyping.typing, with two oracles (TypingAcceptance.v, 72 min, 3.2 GB) and with one oracle (TypingAcceptanceOne.v, 72 min, 3.2 GB; in three parallel parts 38.5 min); the preparation is 18 min of it. Finding: with the block built under the all-true oracle, as in every probe of runs 112-122, the acceptance does not check the capture sorts of the copies; built under the checking oracle, the block is refused with the 384 pairs of run 122 and is the same block, accepted, with the 397 pairs (decision D123-2: make the one-oracle statement the official one).
Run 124 (2026-11-25): not wired, PA identical, gate evaluation unchanged (ModelNestedEnvTests.v 102.4 / 103.3 s, independent of every edited file). L2a: Section Copy of NestedMvpCtorTyping.v is parametric in the capture-sort test (sub-section CopyT, abstract sorts list csl; NestedMvpCapT.v generic functions, NestedMvpCapTSound.v class mvp_cso_sound with the syntactic and oracle instances); the 17 old lemma names are instances with unchanged statements; BornBody smallness lemmas generic. L2e: orig_occ_typed_g_tb (no syntactic sort equation) and NestedMvpOrigSortU.v (oracle sort check, mvp_orig_sort_u_eq, orig_occ_resort). L2b is not a sort-only gap (recorder: 29 fixed fields where the n2 reduct also differs in the term); L2d, the L2e assembly and T4 not started. NestedMvpCtorTyping.v +5.2% (accepted, under 10%). See the run 124 block of NESTED_MODEL_HANDOFF.md.

Run 127 (2026-11-25): not wired, PA identical, public statements unchanged (NestedMvpCtorTyping.v: Section CopyA, additions only). L2 closed in Rocq modulo one named bundle: mvp_born_final_bodies_of (NestedMvpBornBodiesFinal.v) from the final acceptance plus mvp_born_final_extrab; unconditional nested_target_step_born_final_u (NestedMvpBornFinalStepU.v), mvp_kkb_step_final_u / mvp_kkb_env_model_final_u / mvp_kkb_cert_bodies_u (ModelNestedKKBornFinalU.v). New: NestedMvpBornCtorN15.v, NestedMvpUeMono.v, NestedMvpBornCtorAsm.v, NestedMvpBornOrigBx.v. The bundle is FALSE on typing ([vm] probe): mvp_orig_orderb (late part), mvp_copy_orderb on 3 keys, mvp_icontainer on 2 keys (A′), mvp_fix_leqb on 20 constructors; rest true incl. tyck_allb. See the run 127 block of NESTED_MODEL_HANDOFF.md.

Run 131 (2026-11-26): not wired, PA identical, no existing theory file edited (two new files, NestedMvpNonUniformTyping.v 3.75 s, NestedMvpNonUniformCheck.v 3.89 s). A3: on_inductive of the arities declaration of the regrouped block mvp_np_md md (mvp_np_on_inductive_arities, mvp_np_wf_arities_env). The arities-environment typing transport md -> md' is not provable under the abstract guard interface for any syntactic side condition (no GuardCheckerCorrect law relates blocks with different npars/params/indices). The replacement decidable re-check mvp_np_checkb is false on convSpec0 [recorder]: tProj of app_annot_ (conv_fix, quot_lift, quot_ind), application/let comparison (conv_Fix, conv_CoFix, conv_iota_irrel). Decision D131-1 needed. See the run 131 block of NESTED_MODEL_HANDOFF.md.

Run 133 (2026-11-26): not wired, PA identical, no existing theory file edited (5 new files: NestedMvpNormGenUpA.v, NestedMvpIContainerIx.v, NestedMvpCompileIx.v, NestedMvpShareIx.v, ModelNestedTauSourceNp.v; each about 4-5 s). G1 fixed in the untrusted certificate generator (tUpA-of-lambda push, replayed by the certified mvp_nred). G2: indexed inner recogniser twins, compiler twin mvp_arg_c_ix and computational born share twin mvp_bshare_bixk_n3_ix, all with gsw-off equalities to the old definitions. With G1+G2, convSpec0 passes every born conjunct as a top block under A' [recorder-only]: fields_bad=0, origs_valid=1, all 10 fin booleans 1, 14 keys, acyclic; Rocq vm with oracle orc_f: gul15b and every conjunct true, old share origs_valid false. The proved born chain for the twin share is far larger than estimated (decision D133-1). A4 core proved: tau_source_realization_np. See the run 133 block of NESTED_MODEL_HANDOFF.md.

Run 132 (2026-11-26): not wired, PA identical, no existing theory file edited (4 new files: NestedMvpInferAP.v, NestedMvpConvPTmpl.v, NestedMvpNonUniformCheck2.v, NestedMvpNonUniformCheck2Sound.v). D131-1 (b): the A3 re-check mvp_np_checkb2 (tProj inference, oracle d11 + new sound product-template oracle mvp_cv_ptmpl, relevance conjunct) is true on convSpec0 [Rocq vm] and proved sound (mvp_np_checkb2_sound: sorts_local_ctx / ctx_inst constructor content of md' in its arities environment). G1 as an elaborator change is a no-op on the real environment (0/961 declarations, Rocq vm), so it was reverted. The lift-of-lambda arises in the NormGen delta-beta of conv_predicate. Decision D132-1 needed (G1 in the certificate generator). G2: design note design/R132-G2.md. See the run 132 block of NESTED_MODEL_HANDOFF.md.

Run 130 (2026-11-26): not wired, PA identical, no existing theory file edited (one new file, NestedMvpNonUniform.v, 3.8 s). A′ layers A1/A2: the source transform mvp_np_md (non-uniform parameters become leading indices and leading constructor fields; identity on every block with npars <= npars_rec, so old statements are special cases), mvp_block_okb_np, mvp_compile_born_np, plus the A3 context identities (mvp_np_ctx_shift). Recorder (real definition): identical to the r129 emulation; convSpec0 as top block fails only conv_Case field 24, which is the delta-unfolded conv_predicate: a prod whose key argument is conv_ctx_inst (an INDEXED container) applied to a LIFTED lambda over the block. No recogniser covers either shape. Fixing it needs new recogniser classes with compile and model support (decision D130-1); A3 needs a new arities-environment regrouping invariance (D130-2). See the run 130 block of NESTED_MODEL_HANDOFF.md.

Run 129 (2026-11-26): not wired, PA identical, no existing theory file edited (five new files). F1 closed: new conversion oracle mvp_cv_d11 (NestedMvpConvRup3.v: a tUp-vs-tUp arm through conv_up_Ind backwards, after one δβ unfolding) with soundness, late check mvp_orig_orderb3 (NestedMvpBornOrigCv.v, mvp_fields_typed_cv), bundle mvp_born_final_extrab3, nested_target_step_born_final_u3, mvp_kkb_env_model_final_u3. On typing (vm, cert419 = cert417 + 2 Rocq-certified pairs) all 12 conjuncts of extrab3 are true; icontb (F4) false. A′ measured with the recorder: the key-graph cycle stays (keys 15/18 merge); plan in design/R129-Aprime-plan.md.

Run 128 (2026-11-26): not wired, PA identical, no existing theory file edited (six new files). Of the false conjuncts of mvp_born_final_extrab, F2 (mvp_copy_orderb: only its pi part was used, now mvp_copy_pi_prop from mvp_order_gb) and F3 (mvp_fix_leqb: now mvp_fix_leqb2, which follows tUp spine chains) are weakened; F4 (mvp_icontainer) is split off as mvp_born_final_icontb; F1 (mvp_orig_orderb, late fields 7 and 10 of type_Fix/type_CoFix) is a checker completeness gap and stays. New bundle mvp_born_final_extrab2, nested_target_step_born_final_u2, mvp_kkb_env_model_final_u2. On typing (vm, cert417) every conjunct of extrab2 is true except mvp_orig_orderb; icontb false. See design/R128-extra-false.md.

Run 126 (2026-11-25): not wired, PA identical, no existing theory file edited. Evaluable born-field check mvp_born_tyck_c (NestedMvpBornFieldCkC.v, one pass per constructor, level-set universe test mvp_lv_univb of NestedMvpUnivL.v) with soundness to the hty premise of born_ctor_typed_n2; table bundle mvp_born_tyck_allb (NestedMvpBornTyckAll.v), 78/78 keys of typing [R]. Constructor assembly, L2e, T4 stopped: the Section Copy hypothesis hargs (mvp_args_capb_mt) is false on 64/78 emitted keys [R] (decision D126-1). See the run 126 block of NESTED_MODEL_HANDOFF.md.

Run 125 (2026-11-25): not wired, PA identical, no gate definition edited. L2b done (Section CopyF of NestedMvpCtorTyping.v abstracts the fixed arm; NestedMvpFixN2.v discharges the emitted n2 arm from the decidable mvp_fix_n2b). L2d done at constructor level (NestedMvpBornCtorN2.v: born_ctor_typed_n2/_old, born_ctor_idx_n2; born fields by the decidable mvp_born_tyck, NestedMvpBornFieldCk.v). c4: hcpsa removed from the copy and born-final routes. Emitted copy body check from the final acceptance up to per-constructor hypotheses (NestedMvpBornBodyFinal.v). Not done: constructor assembly from mvp_born_okb_final, L2e originals (D124-2 equality fails on born keys [R]), T4, long tests. See the run 125 block of NESTED_MODEL_HANDOFF.md.

Run 134 (2026-11-26): not wired, PA identical, no existing theory file edited (6 new files: NestedMvpBornFinalStepIx.v, NestedMvpBodyCheckAr.v, NestedMvpBornArIx.v, NestedMvpBornCopiesG.v, ModelNestedTauSctorsNp.v, ModelNestedTauNewIndNp.v; each 3-6 s). D133-1: option (c) chosen, (d) rejected as not general. Proved: the born step for the G2 share (bodies as a premise); arities transfer between the G2 block and old originals over the G2 copies; the copies' body checks for any share whose block is old originals over its own copies. A4 (i) sctors_corr_np_of and the (ii) core tau_sem_nil_np. Rocq vm with the CERTIFIED oracle cert419: 16 of 19 born conjuncts true (gul15b included), but mvp_indexed_capb, mvp_orig_orderb3 and mvp_born_oldkeyb are FALSE (conv_Fix/CoFix result-index instance at the late oracle, independent of G2). Decisions D134-1/D134-2 needed. See the run 134 block of NESTED_MODEL_HANDOFF.md.
Run 135 (2026-11-26): not wired, PA identical, only new files (plus edits of run-135 files). D134-1 (c): `mvp_indexed_capb3` (late oracle `mvp_late_cv3`) true on convSpec0 [vm cert419], implied by capb; copy tower, originals and the old born step re-proved at capb3/`mvp_orig_orderb4` through generated generic twins (I3/I4/I5, aliases to the originals). D134-2: orderb3 fails only in its lead part at ctors 14/15/39/40; lead at cv3 true; G2 old-key twin true. A4 done (`np_new_ind_model`, `np_env_model_cons(_compile_b)`); A5 done up to `nested_target_step_born_final_np` (on_inductive of md′ from checkb2 + decidable wfub/sideb, both true [vm]). Open: G2 originals with the field-24 arm, then A6. See the run 135 block of NESTED_MODEL_HANDOFF.md.
Run 140 (2026-11-27): not wired, PA identical. Born hcorr + L6a (`born_block_env_model_cons`, hreal from `born_keys_okb`, inner key args via decidable `mvp_innerd1_ix`), L6b (`born_pass_model`), self branch of the born key oracle (keys 39/40), lifted inner views (`mvp_innerd1_ix` true on convSpec0 and typing [vm]), `born_kbx_insert` (kbx_tau from a born model of md2 when np is the identity; KM.E := ModelNestedBornPass). np fires on convSpec0 [vm]. Open: L6c composition gap (np vs zeta field counts), module-chain merge, keys 5/8 and 6/9. See NESTED_MODEL_HANDOFF run 140.

Run 141 (2026-11-27): not wired, PA identical. One linear model chain (KM.E := ModelNestedBornNp). L6c via a decidable np/pre commutation check. `born_kbx_tau` proves the kbx_tau conclusion for the kkbx block under decidable checks plus the born oracle facts. Open: hk_xok/hk_nok soundness for the born mt, keys 5/6/9 (8 needs the untyped ft2 hit), wiring into the cert. See NESTED_MODEL_HANDOFF run 141.
Run 139 (2026-11-27): not wired, PA identical. D138-2 needs no rule: np_checkb2 vm-true under cert419 + 4 true pairs (false 970<=644 queries are rescued by mvp_cv_ptmpl). hk_rd and the per-key syntactic facts discharged by decidable born_keys_okb at rdok := born_rdalt (born_fam_realization_kb); vm 10/14 keys of convSpec0 (5,8: ft2 nok; 6,9: inner normalisation). D138-1 self links proved sound (born_gselfb, born_copy_bwd_r via rm_rec). T4 (born hcorr, L6b, L6c) not started.

Run 138 (2026-11-27): not wired, PA identical. 137c explained (typing: All2i self-links; decision D138-1). np_checkb2: 6 uncertified upb queries recorded, 2 certified FALSE (List.970 <= BasicAst.644; decision D138-2). mvp_kkbx_born_okb has the R137-L6 section 4 checks (vm true on convSpec0). L6: hk_den discharged (modulo the reduct hypothesis hk_rd) in ModelNestedBornDen; sfields/sctors/sem transfer and NewIndG generalised in place over abstract views; per-key born certificate vm-true for 12/14 convSpec0 keys. See the run 138 block of NESTED_MODEL_HANDOFF.md.

Run 137 (2026-11-27): not wired, PA identical. The I4/I5 twins are deleted (CtorTyping/BornOrigCv are generic in the late oracle, in place). A6: the born fold `ModelNestedKKBornFoldIx` has the environment theorem `mvp_kkbx_env_model_fold`; its only model premise is the L6 field `kbx_tau`. On convSpec0 its decidable part is true [vm] except `mvp_np_checkb2` under cert419, which is true under `orc_f`. L6 is started: born-link rank (vm: convSpec0 maxrank 2, okb), link-generic copy correspondence and certificate (in place), ranked realization up to one denotational premise `hk_den`, and `born_tau_key_den`. See the run 137 block of NESTED_MODEL_HANDOFF.md and design/R137-L6.md.
Run 136 (2026-11-26): not wired, PA identical. ix order/side checks true on convSpec0 [vm]; `mvp_born_ix_final_bodies_g` (G2 originals with the field-24 arm + copies) and `nested_target_step_born_final_np_ix` proved. In place: CtorTyping Env and the copy tower take `mvp_indexed_asmb`; the 14 I3 twins are deleted. A6: born route makes typing's key graph acyclic (65 keys, maxrank 8) [vm]; the fold file is parked. Open: I4/I5 cv generalisation, A6 fold. See the run 136 block of NESTED_MODEL_HANDOFF.md.
Run 148 (2026-11-28): no theory change, PA identical. T1 (R148-term.md): old gate rejects term (applied-constant fields; after δβ norm, lifted inner keys missing in the old share) [vm]; on the born route term fails only np_okb (0 params) and key 16 s2 late field (poly instance of list) [vm]. New blocker: convSpec0 fails the L9 gate half mvp_kkbx_born_okb (np_checkb2 at conv_quot_lift, tau_block_okb, copies_validb_bsh) [vm]; decision needed.

Run 152 (2026-11-29): merged origin/fully-annotated-syntax (notation, natural literals tNat, reducibility hints); 6 conflicts resolved keeping both sides; pcuic/template/safechecker/setmodel repaired (tNat branches, curried wf_local, cst_abbrev). Stopped: the protected gate ModelNestedEnvTests.v lacks the new cst_abbrev field (3 records); decision needed. Several large files 2x slower after the merge (to re-time on an idle machine).
Run 154 (2026-11-29): opt-in extracted check `make check-cs-extracted` (tests-extracted/, gate copied and extracted, true in 77 s native); born certificate computed through the shared form born_arm_certb_s (copy tables and block once, not per key; born_arm_certb_s_eq), ConvSpecC2 3 h -> 11 min, long-test-cs ~33 min. PA identical.
Run 153 (2026-11-29): approved gate edit (cst_abbrev in 3 records of ModelNestedEnvTests.v); full build, PA identical; pins updated (type_Nat refused by the per-ctor check: 19/20); the run 152 slowdown was machine load (idle times at or below before); tests-long data re-certified (cs_tpos 597, 5 levels renamed, 424/424 pairs); long-test-cs passes (cs_accept, cs_consistency).
Run 151 (2026-11-28): b2 closed: poly-instance late check mvp_s2_key_okb_l (NestedMvpS2L) threaded into the born final acceptance, term passes the born route [V][vm]. Multi-block born fold ModelNestedBornFold (each inductive block by the old step or the born step over any base model, mvp_env_okb_nbf, consistency); wrapper mvp_env_okb_nb extended additively (run 150 wrapper frozen as _r150) [V]. The run 150 universe pairs are in the test table NEW421 (P150_certb kernel-checked). Long test tests-long/ConvSpec.v (make -j7 long-test-cs): the wrapper accepts the environment ending in convSpec0, with term and convSpec0 both born. PA identical.
Run 150 (2026-11-28): T1: the convSpec0 two-level redex is created by bshare instantiation, not in the source; new untrusted generator NestedMvpNormGenRu (nc2 certs for top-level redexes under lifts) and a third arm born_arm_gr in mvp_env_okb_nb (r147 wrapper frozen) [V]. T2: arg 27 needs only two universe-lift oracle pairs, certified by mvp_tab_certb on the real constraints [vm]; with them mvp_kkbx_born_okb on convSpec0 = true [vm]. T3 b1: mvp_np_okbw (npars_rec <= npars) generalised in place through the born np/tau/cert chain [V]. Open: b2 (poly late field), the multi-block born fold, T4. Run 149 (diagnosis only) recorded in the handoff. PA identical.
Run 147 (2026-11-28): PA identical. Key 6 fixed by a raw-args born table (NestedMvpBornNuU, all 14 born_key_okb true [vm]); born certificate generalised over the table (tuf selector, old names as instances); L8 born arm (ModelNestedBornEnv) and L9 wrapper gate mvp_env_okb_nb with consistency (ModelNestedBornGate). Open: old gate rejects block `term` of the convSpec0 prefix [vm]; full asel certificate [vm] Probe147c (8887 s) `born_cert_xbt (Some mvp_btabu) true true` = true and `born_wfbt` = true (`Some [1; 1]`).
Run 146 (2026-11-28): PA identical. born_pk_ar arm wired into BornCert (selector asel in born_cert_xbs/born_wfb; ModelNestedBornArgsArX, ModelNestedBornCertAr); onI premise of the PkAr chain weakened to trivial positivity. [vm] full asel=true gate on convSpec0 false only via key 6 (Probe146a). Key 6 needs a relational blink_r case (design/R146-key6.md).
Run 145 (2026-11-28): not wired, PA identical. Born chain hk_args generalised over a per-key arm Pk (ModelNestedBornPk); arities-typed arm born_pk_ar with membership and decidable check born_kargs_arb (ModelNestedBornPkAr), true on all 14 convSpec0 keys [vm]; widened check born_kargsb_ar (ModelNestedBornArgsAr). Open: threading into BornCert, key 6 (design/R145-key6.md), typing keys 39/40.

Run 144 (2026-11-28): universe-instance invariance in the model (ModelNestedBetaInst: born_icmp/born_xokc, sort params re-typed at the new instance; level-inequality route false), keys 8/9 of convSpec0 fixed (betahd2c, born_lokt), only key 6 left in born_keys_okb [vm]; certificate wf premises decidable (ModelNestedBornWf); kargs: R144-kargs design + semantic layers (ModelNestedBornKargs, ModelNestedBornAr: tau family, arities stage soundness, born_aopen_cap_mem; TauSource tau_key_pars_fit_anyg; ModelInterp genv_agree2). PA identical. See NESTED_MODEL_HANDOFF run 144.
Run 143 (2026-11-27): kbx_tau field built (ModelNestedBornCert: born_kkbx_cert_wf from the gate + decidable born_cert_xb + wf facts; born_cert_xb false on convSpec0 only via born_keys_okb/born_kargsb), PA identical. TauSource args chain generic over mt; hk_args via decidable `born_kargsb` (ModelNestedBornArgs.v), hk_caps by construction (born_caps_fn), rdalt β at any head (key 5 fixed). convSpec0: keys 6/8/9 and kargs (4/14) false [vm]. Blockers: β-arg universe-instance mismatch, sopenz semantic soundness. See NESTED_MODEL_HANDOFF run 143.

Run 142 (2026-11-27): not wired, PA identical. np chain merged into ModelNestedTauNp.v (downstream -9..-27%). TauSource oracle soundness generalised over mt; `born_kbx_tau_orc` (ModelNestedBornOrc.v) discharges hk_xok/hk_nok/hnd/hrdok/hk_decl/hk_inst/hk_free/hk_caps/hcu (born_kfactsb true on convSpec0 [vm]). Open: hokb (keys 5/6/8/9), hk_args, cert wiring. See NESTED_MODEL_HANDOFF run 142.
Run 183 (2026-12-04): no theory change. The 16/28/29 "guarded ι+HER" closure of runs 180-182 was a mirror artifact (guard env STRICT never set); truly guarded β with the certified membership closes nothing. Closure needs membership of stuck matches (16, 28) and of a fixpoint application (29), which awaits a decision (design/r183/native-notes.txt).

Run 182 (2026-12-04): born_nokx (fixed-field fallback to the certified closed teq mvp_dteq born_dl 4) in the per-key copy certificate; born_keys_okb takes Σt. Natively keys 8,17,23,37,59,60 close (keyfails {15,16,19,28,29,33,61}). 16/28/29 need only certified guarded ι+HER plus comparison up to deep up-strip and closed-ctor (prod) instance equality; the list/def NEW-C generalisation removes nothing (design/r182/native-notes.txt). PA identical.

Run 181 (2026-12-04): no theory change, PA identical. 25 universe pairs certified (tests-long PT181). Native study (design/r181/native-notes.txt): NEW-A alone closes none of 16/28/29; they also need guarded ι+HER, δ/up variable transfer and instance change for list (generalised NEW-C). A fixed-field δ comparison by the certified teq would close 8,17,23,37,59,60. Remaining-work estimate for typing: design/R181-remaining.md (≈7400-15000 lines).

Run 180 (2026-12-03): key 31 of the typing top block closes under the certified table. BornBz gains δ lookup with a round count, invariant-generic soundness, a memo context arm, mvp_dnorm/mvp_dteq. born_rdalt (now taking Σt and mt) gains a disjunct with closed δ (born_dl), a target-in-sort arm via tau_img_small (born_ar), and a final comparison up to instance change via born_icmpw (born_fin). Native exact mirror: cert keyfails = r179 baseline minus 31. See NESTED_MODEL_HANDOFF run 180.

Run 179 (2026-12-03): no theory change, PA identical. Native study of the certified β guard on the typing top block (design/r179/native-notes.txt): key 31 closes with guarded ι+hereditary development + δ teq (4 rounds) + deep up-strip/instance-irrelevant final comparison + a target-in-sort arm (tau_img_small); keys 16/28/29 additionally need NEW-A bare CASE/FIX/PROJ arguments (no sound mirror) and 23 new certified universe pairs. Constructor arm alone closes nothing, so nothing was formalised. See NESTED_MODEL_HANDOFF run 179.
