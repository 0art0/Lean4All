# Runs 239-240: prototypes for a direct model of nested inductives

Idea taken from ConLeche (leanprover/con-leche, `ConLeche/SetModel/Access.lean`,
`GraphRec.lean`): read a nested field with the container's own least fixed point
(no nested-to-mutual encoding, no copies, no keys) and bound the size of the
fixed point by *accessibility*: every element of `Φ X` has a support in `X`
indexed by a subset of one fixed small set `A`. This is the "semantic route" of
`R206-semantic-nested.md`; these prototypes settle its size-bound risk.

Both files compile out of tree against the built `setmodel` (`build.sh.txt`),
in plain `IZFU`: no choice, no excluded middle, no regularity; no Admitted.

## r239/R239Access.v.txt (975 lines)
Supports are canonical (`AccC n Φ A B g`: `B x`, `g x b` are functions of the
element). Proved: `AccC_mono`; `closed_of_accC` (the lfp is in the universe;
ConLeche's Brouwer trees are replaced by `ZFuniv_W` trees); `lfpP_acc` (the lfp
of an accessible joint operator is accessible in its parameter: the nested
case); `acc_const`, `acc_hole`, `acc_arr`, `acc_comp`, `acc_prod`; rose trees
`Rose_small`, `Rose_fix`, `Rose_least`.
`r239/R239AC.v.txt`: the existential-support form (`AccE`, ConLeche's own
statement) needs `IZFU_AC`. An untagged union has no canonical support;
constructor tags avoid it.

## r240/R240Ind.v.txt (537 lines; needs R239Access)
`AllC B g P x := ∀ b ∈ B x, P (g x b)` (generic lifting through a container;
equal to "every element" on lists, `AllC_list`). Proved: `T_ind` (induction for
`T := mu n F`, `F` accessible); `subC_wf`, `subT_wf`; recursor `recC_eq`,
`recC_unique` (and `recT`); rose `mapR_eq`, `mapR_unique`, `mapR_id` (recursive
call under the container, key lemma `mapL_ext`); `Rose2_ind`
(`μX. List (List X)`); `ArrRose_ind` (`μX. D ⇒ List X`).

## Not done
- Indexed / mutual version (one non-indexed family only); dependent Π, general Σ.
- Link to the tree: `rec_ih` (`Mutual/ModelFixOk.v`) gives an induction
  hypothesis only for arguments whose type is the block's own inductive; a
  nested variant adding `AllC` hypotheses is needed.
- Guard side: the `FixShape` obligations must count a call on `g x b` as a call
  on a subterm, and the structural guard must be shown to emit them.
- Deriving `AccC` from the PCUIC positivity check.
