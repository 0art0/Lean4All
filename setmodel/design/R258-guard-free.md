# R258: guard-free widening of the nested-block checks

Run 258, 2026-12-13, base f4bac498c. No universe-constraint guard anywhere:
no `satisfies`, no constraint hypothesis. Claims are marked [m] measured,
[i] inferred, [g] guess.

## What landed

- **T1, non-recursive containers** (ModelContAuto). A block with
  `block_noocc = true` is the comprehension
  `{x ϵ ind_sem g … | pars_fit ∧ projs_ok}` in `ind_of`. `noocc_heq` shows
  this comprehension is the fibre of `block_lfp` of the block operator.
  The proof: `blockΨ R` does not depend on R; the comprehension lies under
  the bound via `ΘF_shape`/`ΘF_out` with `Y = ∅`; leastness comes from
  `block_lfp_least_mono`, and closure from `block_lfp_closed`. `fam_heq`
  gives the equation for both kinds of block. So `fam_ccomp_env` and
  `fam_small_env` lose their `block_noocc = false` hypothesis, and
  `reg_okb` drops the `negb (block_noocc …)` conjunct. Results:
  - the real `option` registers [m] (tests/Mutual/ModelContNooccTests.v);
  - a polymorphic block over the real `option` gets `nested_shape` [m];
  - the real `prod` and `branch` do not register [m]. They are refused for
    their levels and field shapes, not for being non-recursive.
- **T2, composition** (ModelNestedAuto). `contb_atP inner` generalizes
  `contb_at` (`contb_at = contb_atP selfb`). `cont2b = contPb contb`
  accepts `C1 .. (λ.. C2 .. (λ.. self) ..) ..` with both containers
  registered. The data is `cc_A c1 ⨯ fAc b`, `cc_compB c1 idx (fBc b) (fGc b)`
  (`cfb_accP`, `cfb_smallP`, `cont2_acc`, `cont2_small`, `fA2_small`).
  Test [m] (tests/Mutual/ModelContCompTests.v): a polymorphic block with
  the fields `list (list T)` and `option (list T)` over the real `list` and
  `option` gets `nested_shape`.

## What did not land, and why

### Counts

Measured counts on the `typing` environment are unchanged by T1 and T2 [m]:
typing 24/229, convSpec0 28/661, term 23/63. The registered containers
are now [option; t_; list].

### Every real nested use changes level through `tUp`

In the three blocks, the self occurrence of every container use or `occ:app`
use sits under `tUp s_block -> s_slot`, with a different level name on each
side [m] (design/r258/Occ.out.txt):

| Block | Block level | Slot levels of the uses |
|---|---|---|
| typing | 118 | 530, 1856, 227, 244, 806, 1491 |
| convSpec0 | 82 | 554, 631, 632, 746, 843 |
| term | 625 | 136, 210, 345, 624 |

The only bare uses are:
- `All_local_env_c` in typing (9 fields), slot `Π context term term, Type@{118}`;
- `conv_ctx_inst` in convSpec0 (4 fields), slot level 82.

### T2: the real `term` field

`list@{max(Set,186,801,802)} (branch (tUp 625 -> PA210 term))` is not
accepted [m]. Three things block it:
- `branch` does not register: its parameter is `Type@{PA210}` and its sort
  is `max(Set,186,801,802)`;
- the outer `list` sits at `max(Set,186,801,802)`, while the block is at 625;
- the self is under `tUp 625 -> 210`.

All three are level equalities that hold only under the environment's
constraints [i].

### T3: multi-level registration is impossible without a guard

A `ccomp n` needs two things:
- (up, `cc_small`/`co_small`) `C(mk F idx) ∈ 𝕍 n` for `TSp n F`, hence
  `lvl σ ≤ n` for the container sort σ;
- (down, the third conjunct of `AccR`) for `TSp n X'`, a value rebuilt from
  `X'` lies in the container. Its family parameter must satisfy `pars_fit`,
  i.e. `Ψ X' c ∈ 𝕍 ℓ` for the slot level ℓ, hence `n ≤ ℓ`.

So `σ ≤ n ≤ ℓ`, while σ is a max that contains ℓ. Every other level in σ
must then be ≤ ℓ at the valuation. Measured containers [m]:

| Container | ℓ | σ |
|---|---|---|
| All | 78 | max(Set,77,78) |
| All_local_env_c | 118 | max(Set,186,801,802,118,126,137) |
| conv_ctx_inst | 82 | max(Set,186,801,802,82) |
| ctx_inst | 1856 | (not recorded) |

`77 ≤ 78`, `186 ≤ 118`, … are not valid at every valuation [i]. An
`lsubb` (≤) check helps only on the up side (other parameters'
sorts ≤ σ), never on the down side. The exact obligation that fails is
`forall w, lvl w σ <= lvl w ℓ`. With a guard it would be
`forall w, satisfies w φ -> …`. T3 therefore STOPs under the brief's rule.

### T4: delta through constants

T4 was not attempted. Every `occ:app` field of the three blocks [m] has the
form `K .. (λ.. tUp s_block -> s_slot self) ..`, with
`K ∈ {lift_typing0, conv_predicate, conv_branches, conv_mfixpoint(_up),
mfixpoint, prim_val}` and the slot levels listed above. After delta the
self is still under a level-changing `tUp`, so it is refused by the same
level obligation as T3 [i]. The measured gain of the delta machinery
alone would be 0 fields.

### free-notsmall

The classes free-notsmall:const/ind/app (typing 180, convSpec0 622,
term 35) are free fields whose sorts are other global levels. They need
`lvl σ_field ≤ lvl s0` at every valuation, which is the same kind of
obligation [i].

## Decision needed

Guard-free widening is exhausted on the measured environment [i]. Further
gains need either:
- the constraint-aware level check (`satisfies` in `genv_of` / the
  container record, R257 option 1), or
- an elaboration that gives the nested uses syntactically equal levels.
