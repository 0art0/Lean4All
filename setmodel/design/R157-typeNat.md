# R157: `type_Nat` in the re-check of the real `typing` block

## Symptom

Pin `eld_typing_ctors` (NestedMvpElabDTests.v) was `(19, 20, false)`: of the 20
constructors of `PCUICTyping.typing`, only the 20th, `type_Nat` (added by the
merge of run 152), was refused by `mvp_k_ctorb` under the oracle `mvp_k_cv`.

## Diagnosis (probe r157b/probe/ProbeNat.v, scratch only)

- The arity count, the canonical `cstr_type`, the index check
  (`mvp_inst_check_cvi`) and the conclusion (`mvp_k_tyb`) all hold.
- `mvp_k_wflb` holds on every proper suffix of `pars ,,, cstr_args`, and
  fails on the last argument, `lookup_env Σ.1 key = Some (InductiveDecl md)`.
  Its relevance check holds and `mvp_infer_cv` returns `None`.
- The smallest failing subterm is `fst Σ` (`tApp` of `fst` to `tRel 6`).
  Each child infers. The argument's inferred type is `tConst global_env_ext`.
  The expected domain is `prod@{Datatypes.86, Datatypes.87} (tUp _ _ global_env)
  (tUp _ _ universes_decl)`, i.e. the template instance of `fst` with lifted
  arguments.
- `global_env_ext` is monomorphic, with body
  `tUp (Type@{Environment.8804}) _ (prod@{w} global_env universes_decl)`.

So the gap is not about `tNat` itself (`tNat` appears only as a constructor
of the syntax inductive in the conclusion). It is a conversion gap: delta
on the inferred type followed by the lifted-type fallback. `mvp_cv_d2u`
(lower a lifted inferred type, then `mvp_cv_d2`, which ends in
`conv_up_Ind`) applies to the unfolded type. But no entry of `mvp_k_cv`
unfolds first and then lowers. `mvp_cv_d2l` unfolds, then tries only
`mvp_cv_ext`/`mvp_cv_d2s`, and neither handles a top-level `tUp`.

## Fix

- `NestedMvpConvD.v`: `mvp_cv_d2ul decls Γ s T B` = `mvp_cv_d2u` after one
  `mvp_dbn` unfolding of `T` at a sort. `mvp_cv_d2u` is the case without
  unfolding.
  `mvp_cv_d2ul_sound : mvp_cv_sound Σ (mvp_cv_d2ul decls)` (`mvp_dbn_sound`,
  `type_Conv`, `mvp_cv_d2u_sound`).
- `NestedMvpMutualizeKKept.v`: `mvp_k_cv` gets the new entry as its last
  disjunct. `mvp_k_cv_sound` keeps its statement.
- Pin: `(20, 20, false)`. The third component compares the variant
  elaborator with the original and is unrelated.

## Scope

- Adding a last disjunct cannot turn an accepted check into a refusal, so
  every existing `= true` computation (including the tests-long `lt_k`/`lt_c`
  certificates) keeps its value. The ConvSpec data (`cs_find`,
  `mvp_k_replb`) does not read the oracle and does not read the pin.
- No change to ModelInterp/ModelSound, to the protected files, or to a
  public statement.
