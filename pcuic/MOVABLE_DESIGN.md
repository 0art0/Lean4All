# Movable blocks: what `ind_movable` guarantees, and the constant field clause

`ind_movable i mdecl idecl` (`theories/PCUICCumulativitySpec.v`) gates the
conversion rule `conv_up_Ind`, which pushes a lift `tUp s s' (tInd i u args)`
into the node, moving the instance `u` to `u'` at the irrelevant positions of
the declared variance and letting each argument gain one lift (`up_shape`).
It also selects the variance used by the comparison (`ind_var`).

## What each consumer needs

The test reads the erasure of annotations `ea` of every declared type of the
block (parameters, indices, constructor fields and indices), so that it is a
function of what the translation to Template keeps
(`template/translation/PCUICToTemplateMovable.v`, `p_ind_movable`).  Each
entry is classified; the consumers treat each class as follows.

* sort entries / variables bound to sort entries / arities over such variables:
  the argument at that position may carry a lift; the consumers compute it
  (`el_arg`, `raise_arg`, `field_chain_var`, the arity cases).
* the block's own occurrence (`own_occurrence`): the recursive argument.
* **closed entries (`first_order k`)**: the argument needs no lift and the
  declared type is the same on both sides of the rule.  This is the class the
  change touches.  The consumers use exactly these facts about it:
  1. `first_order_subst_instance`: `e@[u] = e` (no universe dependency, in
     particular none on the irrelevant levels the rule moves);
  2. `first_order_subst_eq` (`Conversion/PCUICErasedFieldRetyping.v`):
     `subst0 (fs ++ ps) e@[u] = subst0 (fs ++ ps') e@[u']`, i.e. the entry
     mentions no parameter (only the `k` earlier fields) and no level;
  3. `no_lift_at_atom`, `core_first_order`: the declared type carries no lift,
     `ea t = t` / `up_core ty = ea ty`.  This holds because the accepted forms
     have no subterm a lift could hide in;
  4. `el_arg_atom` (`Conversion/PCUICTowerNormal.v`), `raise_arg_atom`,
     `shape_atom` (`Conversion/PCUICErasedRaise.v`): the computed lift of an
     argument at such a type is the identity, because `el_arg`/`raise_arg`
     dispatch on `tSort`/`tRel`/`tProd` only and the closed forms fall in the
     default branch;
  5. structural agreement lemmas: renaming (`first_order_rename`,
     `entry_movable_rename`, setmodel `NestedInductiveRenaming`), Template
     agreement (`p_first_order`, `p_atom_first_order`, `head_trans`).

  The set-model consumers (`NestedMvpConv*`, `NestedMvpUpInd*`,
  `NestedMvpConvTmpl.mvp_cv_tmpl`, `em_var`) never inspect `first_order`; they
  call `ind_movable` as a boolean and rely on the PCUIC soundness of
  `conv_up_Ind`, which goes through facts 1-4.

So the property the consumers need is: *a closed entry is a term with no
subterm, no parameter, and no universe variable* - its instance and parameter
substitutions are the identity, and there is nowhere a lift could sit.

## The relaxed criterion

The relaxation is for constructor fields only.  A new class is added
(`PCUICCumulativitySpec.v`):

    Definition closed_const e := match e with tConst _ uj => closedu_instance 0 uj | _ => false end.
    Definition field_atom k e := first_order k e || closed_const e.

and `field_ok` reads `field_atom k (ea ty)` where it read
`first_order k (ea ty)`.  `first_order` itself is unchanged, so the tests on
the telescope of the parameters and indices (`entry_movable`, `index_ok`),
on the argument of an arity field (`arity_field_ok`) and `own_entry` keep
their meaning.

A constant node has no argument list in this PCUIC (`tConst kn ui`), so the
field facts hold for it as for `tInd _ uj []`: the instance is closed (1,
`field_atom_subst_instance`), there is no variable (2, `field_atom_subst_eq`),
and `up_core ty = ea ty` (3, `core_field_atom`: `up_core` has no lift at its
head, so a core whose erasure is a constant is that constant).  The field case
of `fields_retype` then concludes with `chain_nil` as before
(`field_chain_field_atom`).  Nothing about the constant's body is needed: the
declared field type is the same term on both sides of the rule, so the rule
never has to unfold it.  The criterion is decidable (a boolean function of
`ea ty`).

Why not the telescope.  A first attempt added the clause to `first_order`
itself.  It breaks `walk_atoms` (`PCUICErasedFieldRetyping.v`): an entry of
the parameter/index telescope that is neither a sort nor an arity must have
a type that is a chain to an `atom` (a variable or an inductive node) in weak
head normal form; this is what makes the indices of a constructor's
conclusion literal.  A constant with a body is not in weak head normal form
and its unfolding need not be an atom, so that walk has no proof for it
without a new hypothesis.  The constructor fields do not go through this walk
(`fields_retype` only needs facts 1-3), and `fields_literal_gen` only looks at
arity fields, so the restriction to fields loses nothing for the consumers.

The old criterion implies the new one (`first_order_field_atom`; `field_ok`,
`fields_ok`, `ctor_movable`, `ind_movable` are monotone in the new disjunct),
and the definitions are generalised in place.  Renaming
(`field_atom_rename`, setmodel `field_ok_rename`) and the Template mirror
(new head `hd_const` / shape `sh_const`, `sh_field_atom`, `p_field_atom`;
`t_head` reads `T.tConst _ u` as `hd_const u`) follow.

`BasicAst.def` (fields `dname : aname`, `dtype dbody : A`, `rarg : nat`, one
sort parameter) is movable under the relaxed test, since the type of `dname`
is the constant `tConst BasicAst.aname []`.

## Not covered: closed inductives applied to closed arguments

Accepting `tInd i u args` with every argument recursively closed was
considered and is not implemented.  The test reads `ea ty`, which erases the
lifts inside the arguments: a well-typed declared type such as
`list (tUp Set s' nat)` erases to `list nat`, which would pass, while its
lift sort `s'` may be one of the block's own levels.  Then fact 3
(`ea t = t`, `up_core ty = ea ty`) fails, and fact 1 fails on the
non-erased type, so `field_chain_atom` (which concludes with `chain_nil`) has
no proof.  Supporting applied nodes needs one of:

* testing the non-erased declared type for closedness as well (the test then
  is no longer a function of `ea ty`, and `p_ind_movable` -- the agreement
  with the Template test -- has to be restated over what the translation
  drops), or
* a proof that a lift at a closed argument converts away (a recursive use of
  `conv_up_Ind` at the argument's block, i.e. a well-founded induction on the
  nesting of blocks inside the soundness of `conv_up_Ind`).

Both are design decisions beyond this change.

## Consequence in the set model: nested lifted arguments

Once `def` is template, the elaborated types of a field can mention `def` at
two instances: unfolding `mfixpoint Sort.t term` gives
`list@{l1} (def@{w'} (tUp _ _ Sort.t) term)` (the instance follows the
`sort` parameter of `mfixpoint`), while `nth_error` or `wf_fixpoint` expect
`list@{l2} (def@{w} Sort.t term)`.  Before, `def` was monomorphic and both
sides coincided.  No PCUIC rule changes: the two types are related by
`conv_up_Ind` at `def` (now movable, with irrelevant variance) under
`conv_Ind` at `list`, and then by `conv_up_Ind` at `list` read right to left
(`type_Lower`).  The set model's check gets this composite step as
`mvp_cv_upnd` (`setmodel/theories/NestedMvpConvUpN.v`, sound as
`mvp_cv_upnd_sound`), added as a last disjunct of `mvp_k_cv`.
