# Run 265: the four remaining field classes

Base 1f1b86ac7. Tags: [m] measured, [i] inferred, [g] guess.

## Outcome

| block | run 264 | run 265 | remaining |
|---|---|---|---|
| typing | 220/229 | 220/229 | occ:app 4, case_side_conditions(level) 1, unregistered case_branch_typing 1, All(level) 1, unregistered primitive_typing_hyps 1, unregistered convSpec0 1 |
| convSpec0 | 642/661 | 654/661 | occ:app 6, unregistered conv_prims 1 |
| term | 58/63 | 58/63 | unregistered predicate 1, list(level) 1, occ:app 3 |

All counts are [m] (design/r265/Meas-T1.out.txt). There are still 19 registered containers [m], and the list is unchanged.
`env_chk φ tyenv` = `(true,false,19)` in 45.1 s, against 43 s in run 264 [m] (EnvChk-T1.out.txt, one run).
No block passes, so the env_model instance of T4 is not reached.

## T1 (landed, commit "T1 semantic beta/delta")

* `fsmall2b` gets a `tProd` case:
  * Π-sets are small (`setPi_small`, using `setPi_level`).
  * Proof-irrelevant Π-sets are below `oneS` (`propPi_small`).
  * This makes the two free `prod` fields of convSpec0 pass [m].
* `freeb` also tries `fsmall2b (betar t [] [])`.
  * `betar` is a head β of the spine. It works on the term and keeps the pending substitution.
  * Soundness is the interp inclusion `interp t ⊂ interp (betar t)`. The base fact is `app (lam A f) a ⊂ f a`, which needs no domain condition, because smallness only needs a superset.
  * This makes the ten free `lift_typing0` λ-redex fields of convSpec0 pass [m].
* `field_okb t = if field0b t then true else (one δ step)`. The δ step is `deltab`:
  * Unfold a monomorphic constant with a block-free body (`hcb`, discharged from `gm_body` via `cst_find_body`).
  * Its arguments must enter λs with `tSort s` domains (`dbody`).
  * Domain guard for free arguments: taken element-wise from the AccR membership (`dbody_guard`, `app_elem`).
  * Domain guard for block arguments: `lvl_leqcb φ s0 s` with s non-prop (`univ_in_sort`).
  * The reduct must pass the old check `field0b`. `fA/fB/fG` read the reduct (`dred`).
  * This step is sound and wired, but no field in the typing environment needs exactly one sort-domain δ step followed by an existing class [m]. The probes below show why.

## Exact remaining shapes [m] (design/r265/P8-delta-probe.out.txt, P5/P6 probes)

* typing occ:app 4: `((λ global_env_ext. λ context. lift_typing0 (λ t T. Up(typing …))) #a #b) (Cjudgment_0 …)`.
  * The head is a λ-redex, not a constant spine, so `deltab` = None.
  * After β the head is `lift_typing0` applied to a function. Its domain is `Π term. Π term. S`, not a sort, so `dbody` refuses.
  * After δ, the body is `lift_sorting` → `prod[option_default … (j_term j) unit, sigT[…, prod[…, Box]]]`. That needs ι on `option_default` / `j_typ` / `j_term` of a constructor, then a prod/sigT/prod container chain with the self in both prod components.
* typing `All[Up fix_obligation, λ o. Up(on_obligation (λ…Up typing…) #10 o), guard_obligations …]`: the self is inside a constant in the container's inner body. That needs δ (function-typed argument) inside `contb_atP`'s inner check.
* typing case_side_conditions: the arguments after p1 mention typing (second family argument `λ Σ Γ t T. Up(typing …)`), and the inner body is `Up(All_local_env_c …)`.
* typing case_branch_typing and primitive_typing_hyps are unregistered (below). typing convSpec0 is an earlier nested block (T3).
* convSpec0 occ:app 6:
  * `conv_predicate`, `conv_branches`, `conv_mfixpoint` ×2, `conv_mfixpoint_up` ×2.
  * The first argument is the relation `λ Γ t u T. Up(convSpec0 …)` with domain `Π context. Π term. Π term. Π term. S`, so `dbody` refuses: it needs a sort domain.
  * Bodies:
    * conv_branches: `All3[…, λλλ. Up(conv_branch (UpA #8) …)]`, which needs a nested δ;
    * conv_mfixpoint(_up): `All2[Up def…, …, λλ. Up(prod[#6 …, …])]`, i.e. β of the relation variable inside the container inner body;
    * conv_predicate: `prod[conv_ctx_inst…, prod[Box, prod[All2…, P …]]]`.
* convSpec0 conv_prims: unregistered.
* term:
  * `mfixpoint @ Up(t) @ term` ×2: δ succeeds (`list[def[Up(t), term]]`). That reduct fails because `def` is registered at p1 = 0 only and the self sits at parameter 1. def also passes `famc_okgb` at p1 = 1 [m] (P7: `def` → `[(0,true,[]); (1,true,[])]`).
  * `prim_val @ Up(term)`: δ gives `sigT[prim_tag, λ. prim_model[Up(Up term), #0]]`, and prim_model is unregistered.
  * `predicate[Up term]` is unregistered. `list[branch[Up term]]` fails because branch is unregistered.

## T2: why the containers do not register [m] (design/r265/P7-registration-probe.out.txt)

`famc_okgb` at each p1, with the constructor fields that fail `kind_okF`:
* branch, p1 = 0: `list[context_decl[Up(t), Up(#0)]]`. This is two-level, and context_decl would need its family at parameter 1.
* predicate, p1 = 0: `list[#0]`, `list[#1]`, `list[context_decl[Up(t), Up(#4)]]`. Even the one-level "registered container applied to the family" (`list[#0]`) is not a `kind_okF` kind.
* case_branch_typing, p1 = 0: no failing field, but `famc_okgb` is false.
  * For p1 = 1..11 it fails on `All2i[Up constructor_body, Up(branch[Up term]), λ…Up(prod…), 0, ind_ctors #3, #1]`.
  * At p1 = 9 and 11 it also fails on `wf_branches #2 #0`.
* conv_prims, p1 = 0: `All2[Up term, Up term, λλ.Up(…), array_value #4, array_value #3]`. At p1 = 1 there is no failing field but `famc_okgb` is false.
* primitive_typing_hyps, p1 = 1..3: `All[Up term, λ.Up(…), array_value #3]` plus free-field failures.
* prim_model, p1 = 0: `array_model[Up(#0)]`.
* convSpec0, p1 = 0..4: `famc_okgb` false, with 57/17/61/220/139 failing fields.

GenF (ModelContainerFam) needs a new field kind that lets a registered container (`cont_ok` entry) be applied to the family, possibly under λs and inside another container. It would affect:
* FTF/FBF/FgF;
* FTF_acc (today `A = oneS` per field, and the composite needs the inner container's `A`, as `AbigA` / `ccomp_comp` in ModelNestedGen);
* FTF_in/out, FTF_IR, TSF_small, ΘF_in/out;
* ModelContAuto's `famc_okgb` / `fam_ccompG_envg`, which would take the registered list `cs` and `cont_env`.

Estimate: several hundred lines in the two largest Mutual files [g]. NOT started.

The smaller piece is to register a container at every passing p1 rather than the first only: `reg_find` → all entries, `contPb` picks the entry whose `contb_atP` holds, `fAc` uses that entry instead of `ce_get` of the first. That gives the 2 term `mfixpoint` fields [i]. It is NOT started, because the term block would still fail on 3 fields.

## T3 [m]

convSpec0 does not pass `famc_okgb` at any parameter (see above). Its `cont_ok` entry would come from `block_ctor_mono`/`block_small` of its own nested block. That needs a `cont_ok` constructor from a nested block (ModelNestedGen `QΦ_acc` at the parameter receiving the relation), not from GenF. NOT started.

## Perf [m]

All targets are within 3% (design/r265/perf-T1.txt). The worst is ModelNestedAuto at +2.5%.
