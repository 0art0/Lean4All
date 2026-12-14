# Run 266: container fields (GenF field kind) and multi-position registration

Claims are marked [m] measured, [i] inferred, [g] guess. Artifacts: `design/r266/`.

## T1: register at every passing position (commit eb75c2112)

- `reg_all`/`reg_allx` register a container at every p1 that passes `reg_okb`;
  `cs_ofx` conses `reg_allx … ++ cs`, `cs_envx` builds the environment with
  `cont_env_app`/`cont_env_of`.
- Use sites pick the entry for which the occurrence check holds:
  `ce_lookupP P cs ind` / `ce_getP P G g cs h ind`; `contPb`, `cont_dataP`
  (replaces `cont_data`), `fAc/fBc/fGc/fA2/fB2/fG2`, `cont_case(P)`.
- `env_chk` uses `reg_allx`. New entries: `def@1`, `prod@1` [m].
- term 58/63 -> 60/63 (the two `mfixpoint` fields) [m].

## T2: a container field kind in GenF (commit 3139b6966, plus the pi_subgb commit)

- GenF takes an abstract kind `cfb CF CA CB Cg`. `kind_okF`'s free branch is
  `ft k t || cfb k t`; `FTF`/`FBF`/`FgF` get a `cfb` branch; per-field bound
  `FAF`, block bound `AU w`, block A = `AUD w := AbigA (AU w) (Dm mdecl)`.
  ContInvF's `AX`/`AY` are now `valuation -> ZFSet`, smallness guarded by `H`.
- `Record fkind_ok gb kn mdecl upc H nw kb kF kA kB kg` packages the
  obligations (acc, small, A small, agreement with `interp (gV R)`,
  vagree, wa); `fkind_none` is the empty kind.
- FamAuto: `famc_okgb … cfb`; cfb fields are skipped by the smallness check
  (`skipK`); wrappers take `cfb CF CA CB Cg hK`.
- Concrete kinds (ModelNestedAuto, Section CKind): base `bkb` (`fview` on
  `strip_up t`, arity `m`), or-combinator `okb`, lift `lkb` (a registered
  container whose p1-th argument is `lams bs b` with `b` of the inner kind;
  reuses `contb_atP`, `domsb`, `cuseb`, `co_cc`). Proofs `bk_ok`, `ok_ok`, `lk_ok`.
- Registration kind: `regkb (Some φ) = lift (or base (lift base))` (depth 2),
  `regkb None = false`; `rk_ok` supplies `fkind_ok`.
- `famqb` uses `pi_subgb`: a telescope-typed parameter may end in a
  propositional sort (inhabitants in `𝒫 oneS`, still small; `pi_sub_sub`).
  This registers `conv_prims@0`.
- Containers: 19 -> 28 [m]: + def@1, prod@1, primitive_typing_hyps@1,
  prim_model@0, array_model@0, branch@0, predicate@0, context_decl@1,
  conv_prims@0.
- Counts [m]: typing 221/229, convSpec0 655/661, term 63/63.

## Remaining failing fields [m] (P10/P11/P12/P15 probes)

typing (8):
- 4 x `((λ Σ Γ. lift_typing0 (λ t T. Up(typing…))) #a #b) (Cjudgment_0 …)`.
  After an oracle δ+β (P15): `((lift_sorting @ UpA(λ t T.Up(typing…))) @ λλ.Up(Up(typing…))) @ Cjudgment_0[…]`
  — needs a second δ (lift_sorting) and ι on option_default/j_typ/j_term.
- `case_side_conditions` (p1=1): args after p1 are not free (they mention
  the typing relation) and the inner body is neither self nor container
  (P11: l2 free = false, inner self/cont = false, domsb = true, cuseb = true).
  Not a level failure; the "(level)" label of Meas is misleading.
- `All[Up fix_obligation, λ o. Up(on_obligation …), …]` (p1=1): the inner body
  needs δ of `on_obligation` (P11: inner false, domsb = cuseb = true). Not a level failure.
- `case_branch_typing` unregistered: p1=0 is `checker_flags`; p1=1,2 fail
  `body_okF` on `All2i[Up constructor_body, Up(branch[Up term]), λλλ.Up(prod[All2[…eq_decl_upto_names…], …]), 0, ind_ctors #3, #1]`
  (family occurrences in both prod components), p1=3..11 also `pi_okgb`;
  p1=9,11 also `((wf_branches @ #2) @ #0)`.
- `convSpec0` unregistered: famc fails at every p1=0..4 on body_okF,
  cont_posb and fields_smallgb.

convSpec0 (6): conv_predicate, conv_branches, conv_mfixpoint x2,
conv_mfixpoint_up x2. Oracle δ+β (P15) leaves them failing:
- conv_predicate: `prod[conv_ctx_inst[UpA(λΓ t u T.Up(convSpec0…)),…], prod[Box…, prod[All2…, Up(convSpec0…)]]]`;
- conv_branches: `All3[…, λλλ.Up((((… @ …) @ #2) @ #1) @ #0)]`;
- conv_mfixpoint(_up): `All2[def, def, λλ.Up(prod[Up(convSpec0…), prod[Up(convSpec0…), prod[Box…]]])]`.

## Conclusion and decisions [i]

- T3 (δ with function-typed arguments + β/ι) alone accepts none of the 10
  target fields: after δ+β every one still has block occurrences in several
  positions of one container (`prod[self, prod[self, …]]`), or needs a second
  δ+ι. Not implemented this run.
- T4 is blocked: convSpec0 fails `famc_okgb` at every position (body_okF,
  cont_posb, fields_smallgb), so it cannot be registered as a container.
- The next kind would be a multi-position (product) kind: a container applied
  to the family at several parameters (r265 option b), plus the lift of the
  current kind over it. Decision needed.
- `env_chk φ tyenv`: 45 s -> 43.8 s (T1) -> 57.1 s (T2) -> 59.6 s (pi_subgb) [m];
  more containers are registered and more blocks are fully checked [i].
