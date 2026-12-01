# R168: SCC groups of born copies (decision (a)) -- obstruction

Status: **blocked at the model core** (stop condition of run 168). Only the
`mvp_brank` cost fix (links computed once) was done.

## The cycle

Tarjan over the `RK` link lines of run 167 (`design/r168/scc.py`, input
scratch `r167/rk.txt`) gives one nontrivial SCC of 15 keys:
k17 conv_ctx_inst, k19 convSpec0, k23 conv_ctx_inst, k24/25/26 prod,
k27 All3, k30 All2, k33 conv_prims, k41/42 All2, k43 prod, k61/62/63 prod.
Its containers are bodies of 7 different declarations; every cycle goes
through k19 (the convSpec0 copy). All other SCCs are singletons (the
existing self-link case).

## Why the joint realization does not fit the approved layers

The backward direction of the born realization (`born_copy_bwd_r`,
ModelNestedBornRealBwd.v) is a strong induction on the rank, and for one key
an `rm_rec` induction on the key's own container. For a group, the joint
version needs one induction over all containers of the group at once:

- `rm_rec` (ModelRealizedEnvironment.v, `rec_ih` in ModelFixOk.v) is the
  induction principle of ONE declared mib, with an IH only on DIRECT
  recursive fields (`tInd ind'` with `inductive_mind ind' = kn`). Nested
  occurrences are fixed fields without IH.
- The group's containers are 7 distinct mibs (conv_ctx_inst, All2, All3,
  prod, conv_prims, convSpec0's own mib, ...). An induction on convSpec0
  values that goes through `conv_ctx_inst (convSpec0 ..)` / `All2 ..`
  / `prod ..` is a NESTED recursion on convSpec0, which no `rm_rec`
  provides.
- The env fold (`mvp_env_okb_nbf_model`, ModelNestedBornFold.v) builds the
  model of `(kn,md)::(tg,mt)::base` and then drops the translated top `tg`
  (`born_top_restr` / `realized_env_model_restr`). So after a born step
  the realized env keeps neither the translated block of convSpec0 nor a
  nested recursor for it. IZF (SetTheory.v) has no membership induction to
  replace it.

Hence the SCC generalisation of `blink_r` / `born_copy_bwd_r` is provable
only when all containers of a group are bodies of one mib (then `rm_rec`
of that mib is joint), which is the singleton/self-link case already
covered. The cycle on the typing top is not of that form.

## Options (need a decision; both touch the model core)

1. Keep, for every born-accepted nested inductive, a nested recursor (or
   the born-top realization equations `born_copy_realization_r` for its
   copies) in `realized_env_model` or as an invariant of the env fold, so a
   later step can induct through nested occurrences of convSpec0.
2. Keep the translated tops in the environment (do not restrict them away)
   and use the translated block of convSpec0 as the single mutual container
   of the group: its `rm_rec` is then a joint induction over all copies.

Either is a change to `realized_env_model` / the fold invariant, outside
the classes approved for run 168.

## Done in run 168: `mvp_brank` computes links once

`NestedMvpBornRank.v`: `mvp_bdeps` (each key with the resolved owners of
its born links, computed once) and `mvp_brank_step_deps`; `mvp_brank` now
iterates `mvp_brank_step_deps mvp_bdeps`. `mvp_brank_eq` shows it equals
the old Jacobi iteration, so the table and `mvp_brank_okb_spec` are
unchanged. This is the Rocq form of the native FBR prototype
(run 167: gate 498 s -> 40.8 s natively).
