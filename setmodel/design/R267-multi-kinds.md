# Run 267: perf repair; multi-occurrence kinds, unfolding and convSpec0 analysed but not landed

Base 23299f908 (run 266 docs + the MetaLean -> Rocq4All rename ccd64240b, which touched no
setmodel theory file). Claims are marked [m] measured, [i] inferred, [g] guess.

## T0: perf repair (landed, acb713525)

Run 266 left two files slow against the run-265 state (b96049737):
ModelContainerFam +7.8% and ModelNestedAuto +11.1% [m].

* ModelNestedAuto: the run-266 kind material moved verbatim into the new file
  `theories/Mutual/ModelContKind.v`. It is the functor `ModelContKind`, which Includes
  `ModelNestedAuto`, and it holds Section CKind (`bkb` .. `lk_ok`), Section RegKind (`rk_ok`)
  and the registration chain `regfs` .. `cs_env`. `Instance/ModelNestedShape` now includes
  `ModelContKind`, so unqualified names are unchanged downstream.
* ModelContainerFam: per-sentence profiling (`-time`) showed no single new lemma at fault.
  The extra time was spread over `lia`/`now` steps across Section GenF. The cause [m] is the
  five raw arrow-typed section variables `cfb CF CA CB Cg`: zify/lia scan the hypotheses and
  slow down with each arrow-typed variable over `nat`. 100x lia went from 0.21 s to 0.39 s.
  With constant-headed types (`kbT kFT kAT kBT kgT`, plain Definitions of the same arrows)
  the cost is gone.
  Side effect: lia/zify had been leaving those unused section variables in 16 proof terms, so
  those lemmas had extra anonymous arguments. They lose them now (design/r267/stmts-T0.txt).
  Three call sites in ModelContAuto were adjusted.
* Perf against run 265 (3 interleaved rounds, o=120; design/r267/perf-T0.txt) [m]:

  | File | Change |
  |---|---|
  | ModelContainerFam | +2.4% |
  | ModelNestedAuto | -1.1% |
  | ModelContAuto | +1.2% |
  | ModelNestedShape | +0.2% |
  | ModelNestedShapeC | +2.8% |
  | Nested/Born/tests | between -0.8% and +2.2% (NestedEnvConsistency re-timed over 5 rounds: +0.4%) |
  | ModelContKind (new) | 5.7 s |

* Counts unchanged [m]: typing 221/229, convSpec0 655/661, term 63/63, 28 registrations.
  `env_chk φ tyenv` = (true, false, 28) in 61.7 s (run 266: 59.6 s; within noise [i]).

## T1/T2: what the 10 occ:app fields and the 4 typing containers need

Probe Q1 (design/r267/Q1.v.txt) applies run 266's oracle δ+β (`unf`) and then splits the
inner body [m]:

* `conv_mfixpoint_up` x2: the inner body is `Up(prod[Up(convSpec0…), prod[Box…]])`.
  * The first component is `selfb` and the rest is `freeb`, so `prod[…]` *without* the outer
    `Up` would be `contb`.
  * `contPb` matches `tInd` directly and does not `strip_up`, so the All2 field fails
    `cont2b` even after oracle unfolding.
  * Needed: (a) `strip_up` in `contPb`/`cont_dataP`/`fAc..`, using `interp_strip_up0`; this is
    small. Also (b) δ with a function-typed argument, and (c) β of that argument inside the
    container's inner body.
* `conv_mfixpoint` x2: `prod[Up(self…), prod[Up(self…), Box…]]`. Self occurs in two components,
  so the field needs a two-position kind for prod: a joint `ccompG` at `mkfam2`.
  `ModelFamExt.qacc_fam2N` is the use side. `cont_ok` provides only one position
  (`co_cc` at `mkfamN ce_p1`).
* `conv_predicate`: a container occurrence (conv_ctx_inst) in one component and self in
  another, so again multi-position.
* `conv_branches`: the inner body is a constant application, so it needs δ inside an inner
  body.
* `case_branch_typing` (typing, unregistered): run 266's description is corrected here.
  * In the failing `All2i` body `prod[All2[… eq_decl_upto_names …], let …]`, the first
    component is block-free and the second is a `tLetIn` [m, P12 print].
  * From the source (PCUICCumulativitySpec.v:840) the let body is
    `wf_local_fun … × (typing … × typing …)` [i].
  * So it needs ζ, then a product with occurrences of two *family parameters*
    (wf_local_fun and typing) in three components.

### Concrete obstacle for β inside container inner bodies (T2)

After δ with an argument `R := λΓ t u T. convSpec0 …`, the body has redexes `R x y z w`
whose arguments are variables bound by the container's lambdas. Equality of interpretations
across β (prototype design/r267/G1.v.txt, `beta_eq`, after `app_lam`) leaves [m]:

    interp g w γ a ∈ interp g w γ A'

Here `a` is a container-bound variable and `A'` is the λ's domain. No syntactic check gives
this. Run 265's top-level δ avoids it because `dbody_guard` reads the domain condition off an
element of the field (`app_lam_dom`). Under a container binder the element only witnesses the
condition at the points it uses.

The route that avoids the goal [i]:
* Interpret the redex as the self occurrence restricted by an X-independent guard
  G(idx) = "the arguments lie in their domains".
* AccR is stable under restricting the family by an X-independent predicate: supports
  satisfy G, so they stay in G∩X'.
* So the container's `cc_acc` applies to the family `G ∩ X`. This needs G to be a function of
  the self index, i.e. each λ-bound variable occurs as a direct argument of the self
  occurrence; that holds for `conv_mfixpoint(_up)` and `conv_predicate`'s relation [i].
* Cost [i]: a restricted-self inner class in Section Block (`self_G` with a guard), the
  restriction lemma, the function-domain variant of `dbody` (domain a Π ending in a sort, with
  arguments λ-spines over block-free domains with a `blkb` body at level ≤ the sort, using
  lam-in-Pi), and the `strip_up` fix.

### Multi-position (T1)

`contb_atP` requires every argument after p1 to be block-free, and `cont_ok` carries one
`ccompG` per entry. A joint entry cannot be derived from two single-position entries:
`cc_B idx` depends on idx, which contains the other family value [i].

Two ways to get one [i]:
* GenF over a list of family positions. ModelContainerFam is parameterised by a single p1, so
  this is a large signature change; after T0, its cost must stay out of GenF's
  lia-heavy sections.
* For non-recursive containers (prod, sigT, option, def, branch, context_decl,
  binder_annot), an environment invariant "variant entries": `g_ind` at kn' ≡ `ind_of …`, with
  elements `⟨tag k; enc bs⟩`. The joint AccR then follows from `acc_sigma`/`acc_prod`/
  `acc_tagsum` in Core/ModelAccess. This changes `cont_env`/`centry` and the proof of
  `cont_env_of`.

## T3: convSpec0 as a container of typing

Not re-measured, because T1/T2 did not land; the run-266 failures stand: `famc_okgb` fails at
every p1 = 0..4 on body_okF, cont_posb and fields_smallgb [m, run 266].

From the block's own data [i]:
* `block_ctor_mono` and `block_small` give accessibility of convSpec0's constructor operator
  in convSpec0's own family, with the parameters fixed.
* `cont_ok.co_cc` needs a `ccompG` for the operator as a function of the parameter at p1 that
  receives `typing`, jointly with its own least fixed point, i.e. the accessibility of
  `μX. Φ(P, X)` in P.
* That is the nested-fixpoint composition (Core `acc_comp` in the second argument plus
  monotone iteration up to the fixed point), which the block lemmas do not state.

## Decisions needed

1. Implement T2 through the guarded-restriction route above? The `strip_up` fix alone gains
   nothing [i].
2. For T1: a list-of-positions GenF, or a "variant entry" env invariant for the
   non-recursive containers?
