# Run 256: universe-polymorphic and multi-level containers

## T0: design

Run 255 measured that no container of the `typing` environment registers:
the container checks compared sorts *syntactically* to one closed sort
`s0` (`pi_okb`, `qsortsb`, `famc_okb`/`genc_okb` `ind_sort == s0`,
`ce_okb`, `contb_at`), and quoted containers are polymorphic (the real
`list` has parameter sort `Type@{lvar 0}` and block sort
`max(Set, lvar 0)`) or use several levels.

### What the model needs

Every container theorem is stated at one level function `nw : valuation -> nat`
(`ccomp_fam_gen`, `container_inv_gen`, `fib_lfp_small_famF`) and only
uses the sorts through `lvl w s` and `interp_sort w s`.  So the right
replacement of `s == s0` is a check that implies

    forall w, lvl w s = lvl w s0   and   is_propositional s = is_propositional s0

for EVERY valuation `w`.  This is `lvl_eqb` (ModelContOk.v): `s == s0`, or
both are `sType` and each non-`(lzero,0)` level expression of one is
present in the other (`lsubb`).  Its soundness (`lvl_eqb_spec`,
`lvl_eqb_interp`) uses only `val_ge_caract`/`val_In_le` of
common/theories/Universes.v: **no constraint-satisfaction hypothesis**.

### Why level *equality* and not a constraint-dependent `leq`

A `leq`-style check (`lvl w s <= lvl w s0` under `satisfies w φ`) was
considered and rejected for this run:

* `cc_small` (smallness of the container at its level) only transfers
  *upward* and `AccR` only *downward*; a container used at a level that
  differs from the block level needs both, i.e. equality, unless the
  container theory is made level-generic (a new `mu`/`Nest` development).
* `nested_shape`'s `ctor_mono` conjunct (ModelBlocks.v, ModelRecursive.v,
  statements we may not change) is quantified over ALL valuations, with no
  `satisfies` hypothesis; constraints from `on_global_decls`, `hval` or a
  `consistent_instance_ext` cannot be used there.

So with level equality the hypothesis needed is: none.  The constraint
route (decision for the user) would need `satisfies v (global_ext_constraints ..)`
added to `ctor_mono_below`/`nested_shape`, i.e. a change of protected
statements.

### Level data

* container entry: unchanged `ce_s0` (the block sort of the container, now
  possibly with universe variables);
* container level at a use `tInd ic uc args`: `lvl (sub uc v) ce_s0`
  (instance substitution of the valuation, as before);
* nested block (T2): the use is accepted when
  `lvl_eqb (subst_instance_sort uc ce_s0) s0`, which gives
  `lvl v s0 = lvl (sub uc v) ce_s0` for every `v`
  (`subst_instance_sort_val'`), replacing the closedness argument
  `lvl_closedu`.

## T1: level-equality sort checks (landed)

* ModelContOk.v: new `lexs`, `lsubb`, `lvl_eqb`, `lsubb_val`,
  `lvl_eqb_spec` (`lvl_eqb s s0 -> (forall v, lvl v s = lvl v s0) /\
  is_propositional s = is_propositional s0`), `lvl_eqb_interp`,
  `lvl_eqb_refl`; `qsortsb` compares by `lvl_eqb`.
* ModelContAuto.v: `pi_okb` final sort by `lvl_eqb`; `famc_okb` bodies
  `lvl_eqb ind_sort s0`; new `sortb`/`sortb_inv`; `genc_okb` parameter
  sort `sortb s0 gendP.type` and bodies `lvl_eqb ind_sort s0`.
* Test tests/Mutual/ModelContPolyTests.v: the REAL quoted `list` of
  `el_rest_b` (polymorphic, param `Type@{lvar 0}`, sort `max(Set,lvar 0)`)
  registers (`rl_cs`, `rl_cont`) and is a model container (`rl_cont_ok`).

## T2: polymorphic nested blocks (landed)

* ModelNestedAuto.v: `ce_okub` (instance-aware oracle) and
  `ce_oku_small`; `fsmall2b` uses it; `contb_at c ic uc args` checks
  `lvl_eqb (subst_instance_sort uc ce_s0) s0` (was: `closedu_sort 0 ce_s0
  && ce_s0 == s0`); `block_okb` ends with
  `subst_instance_sort (abstract_ind_instance mdecl) s0 == s0` (was:
  `closedu_sort 0 s0`).
* Instance/ModelNestedShape.v: `nested_okb` no longer requires
  `mono_univsb`; `nested_shape_auto` transports `block_small` at
  `sub u v` along `vagree_abstract` + `fib_vagree`
  (`consistent_instance_length` gives the instance length).
* Test: `prose@{u} : Type@{u}` with `pnode : list@{u} prose@{u} -> prose@{u}`
  over the real `list`: `prose_cont`, `prose_shape_auto` (nested_shape of a
  polymorphic block).
* NOT landed: generic registration of the non-recursive containers
  `option`, `prod`, `sigT`.  Their model is the `block_noocc` branch of
  `ind_of` (a comprehension over `ind_sem`, no `block_lfp`), for which no
  `ccomp` theory exists; `famc_okb`/`ccomp_fam_gen` are about `block_lfp`.
  It needs a new `ccomp` for `ind_sem` blocks (AccR through constructor
  telescopes in which the container parameter occurs strictly positively).
  It would flip no block now: every block using them also fails on other
  classes (see T3).

## T3: re-measurement (design/r256/)

See design/r256/TyMeas-summary.txt.  `list` registers; term/convSpec0/typing
still NESTED-FAIL.  Remaining classes: `occ:app`, `free-notsmall:*`,
`qbody`, `param-sorts`, unregistered containers (All family: two
independent levels; non-recursive: predicate, case_side_conditions, ...),
and in `term` the `list@{max(Set,186,801,802)}` use (level differs from
the block level 625 for some valuations; equal only under the typing
constraints, i.e. the constraint route).
