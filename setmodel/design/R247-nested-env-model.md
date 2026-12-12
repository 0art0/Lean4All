# R247: env_model of [list; rose], rose nested through list, no encoding

Run 247 (2026-12-12), base 85ca1eab7. Claims are marked [m] measured, [i] inferred, [g] guess.

**Result.** `ModelBlockNTests.list_rose_env_model` is closed: `env_model` of the global
environment `[rose; list]`, with `rose` nested through `list` at `list`'s own level. It is built by
two applications of `env_model_cons` from the empty environment. It does not use the
nested-to-mutual encoding and has no undischarged premise. Print Assumptions lists only the IZFU/ChoiceOp
functor parameters and Rocq's primitive-type axioms [m]. The typeclass instances
(`cf gc pc pst gcc gsh`) are theorem arguments, exactly as in `env_model_cons`.

## T1: container_inv for an already-modelled block (commit ff8e2b573)

New file `theories/Mutual/ModelContainerInv.v` (270 lines). It is outside the hot Include chain:
it includes `ModelBlockLfp` and is included only by tests/Mutual/ModelBlockNTests.v. Contents:
- Section Join: from a one-variable accessible operator `Φ` (`AC.AccC n Φ A B g`, `AC.Maps n Φ`)
  it builds a two-variable `jΘ X Y := Φ (jn X Y)` with `AC.JMaps n jΘ` and
  `AC.JAcc n jΘ A A (jB ∅) (jB oneS) jg jg`. Codes are tagged `cX c = ⟨∅;c⟩` (the parameter
  tuple) and `cY c = ⟨oneS;c⟩` (the recursive tuple). The closure lemmas compose through
  `acc_guard` (an X-independent comprehension) and `acc_widen`. `mu_ext` says `AC.mu` is
  extensional in `Φ`.
- Section ContInv (generic in the block):

      Theorem fib_lfp_Nest w P idx : P ∈ 𝕍 nw ->
        fib (bbnd mdecl w) (block_lfp gb kn mdecl w) 0 (P :: idx) ≡ Nw P (ccode idx).
      Theorem container_inv_of_block (g : genv) ind u v
        (heq : forall args, g.(g_ind) ind u v args ≡
           fib (bbnd mdecl (subst_instance_valuation u v))
               (block_lfp gb kn mdecl (subst_instance_valuation u v)) 0 args) :
        container_inv nw g ind u v.

  Here `Nw P := AC.Nest nw Θ (fun _ => P)`. The Section premises are: `hnpars`, `hpar`,
  `hmono : ctor_mono`, and `hΨ` (blockΨ monotone on invariant families). Then the JMaps/JAcc data
  of `Θ`, and `hbnd : 𝕍 nw ⊂ bbnd mdecl w 0`. Then `hshape` (blockΨ is non-empty only at body 0
  and one small parameter), `hag_in` and `hag_out` (blockΨ agrees with `Θ` at code `c0`, with the
  recursive occurrences read at `wa w`), and `hoff` (`Θ` is empty at `c1`).
  Proof: `block_lfp ⊑ NF` comes from `block_lfp_least_mono` (`NF_closed` uses `hag_out`, the
  JAcc closure clause and `AC.mu_closed`). `Nest ⊂ fib lfp` comes from `AC.Lp_ind` plus `hag_in`
  and `block_lfp_closed`.
- **Generality reached:** one parameter, one body, one fixed level `nw`, and a fixed `Θ`
  that does not depend on the valuation. This means universe-monomorphic containers with one
  parameter. Several parameters, mutual containers, indices and universe-polymorphic containers
  are not covered [i]. The per-block agreement facts (`hshape`, `hag_in`, `hag_out`, `hoff`) are
  proved by hand for list. They are not derived generically from the constructor telescopes.
- **The real list** (tests, monomorphic `list (A : Type@{1}) : Type@{1}`, ctors nil/cons): `lΘ` is
  built from `AC.tagsum`, `AC.dpairs`, `acc_const`, `acc_hole`, `acc_sigma` and `acc_tagsum`. The
  test file proves:

      Theorem list_fib_Nest w P idx : P ∈ 𝕍 1 ->
        fib (bbnd list_mdecl w) (block_lfp gb list_kn list_mdecl w) 0 (P :: idx) ≡ Nw 1 lΘ P (ccode lc0 lc1 idx).
      Theorem list_container_inv_gen (g : genv) u v (heq : ...) : container_inv 1 g list_ind u v.
      Theorem list_container_inv u v : container_inv 1 list_env_g list_ind u v.

## T2: RoseSL premises and block_ok (commit 8c4abd810)

Concrete `rose : Type@{1}` has the single constructor `node (A : Type@{0}) (x : A) (ts : list rose)`.
All RoseSL premises are discharged: `rose_ci` (from `list_container_inv_gen` at
`block_base (genv_of [list]) rose_kn rose_mdecl`), `rose_hU` (`𝕍 0 ∈ 𝕍 1`), `rose_hg0`
(`block_base_ok`, `genv_of_ok`), `hnc`, `hwa_*` (`rs_wa_mono_*`, monomorphic) and the shape
premises (by reflexivity). This gives `rose_hmono : ctor_mono rose_g0 rose_kn rose_mdecl`.
`rose_lfp_small` (the rose fibre is in `𝕍 1`) comes from `rose_B_small`, and then
`rose_bo_small` comes from `list_lfp_small` (T1).

`list_block_ok : GM.block_ok list_Σr list_g list_kn list_mdecl` and
`rose_block_ok : GM.block_ok rose_Σr rose_g rose_kn rose_mdecl` are proved field by field.
`bo_pos` is `list_hmono` (from `ctor_mono_of_postel`) and `rose_hmono` respectively. `bo_small` comes
from T1 smallness. `bo_recarg` is vacuous for rose's `list rose` field. The remaining fields are
by computation. `list_supported`/`rose_supported` (`supported_decl`, a `rel_block`) are proved by
`supported_declb_spec`.

**Deviation:** `block_ok_of` was not generalised. It derives the fields from a typing derivation
(`on_inductive`) plus `plain_decl`. The concrete fields here are direct, so no typing derivation
is involved. For a generic nested `block_ok_of`, the plain-only fields are `bo_small` (needs
container smallness, i.e. T1 per container) and `bo_pos` (needs the RoseSL construction per
container). The other fields do not depend on nesting [i].

## T3: env_model (commit 5d4d1f424)

    Theorem list_rose_env_model {cf gc pc pst gcc gsh} :
      env_model (mk_global_env r_univs [(rose_kn, InductiveDecl rose_mdecl); (list_kn, InductiveDecl list_mdecl)]
                   Retroknowledge.empty).

`decl_ok` = `supported_decl × block_ok`. `supported_decl` does not block this: rose is a
`rel_block` and `plain_decl` is not part of `decl_ok`. `wf Σ0` is discharged for the empty
environment (`r_Σ0_wf`).

## What still separates this from `typing`
- Generic containers: T1 is per container, and the agreement facts are hand-proved. There is no
  derivation of `Θ` from the constructor telescope of an arbitrary block. Mutual containers,
  several parameters, indices and universe-polymorphic containers are not covered (fixed `nw`/`Θ`).
- Generic nested `bo_pos`: the RoseSL construction is specific to the rose telescope. It needs a
  version over any nested telescope (accessible least tuple at the block's level).
- `block_ok_of` / `positivity_sound` for nested blocks from typing: these need `red_sem`
  (untyped positivity, missing Core lemma `interp_positivity_step`) and `nest_sem`.
- Containers used by `typing` itself: `All_local_env`, `All`, `prod`, `sigT`. Parameters
  instantiated by the block itself are handled here only in the simplest form (`list rose`).
  Nesting under Π (e.g. `list (nat -> rose)`) is not covered.
- Universe polymorphism: the instance check uses `rs_wa_mono_*` (monomorphic only).

## Verification
After each of T1, T2 and T3 [m]: `make -j8` 0, `make -f Makefile.rocq -q real-all` 0, `make -j8 tests` 0.
Coverage lists no setmodel file. PA10 and PANI are byte-identical. coredep 18/0, mutualdep 29/0
(28 → 29: the new ModelContainerInv), pipelinedep 75/218/0. Root Consistency Check+PA is identical
(1878 lines). The statement script vs base reports 0 changed. Its only "missing" entry is the test's
`Include ModelBlockLfp.ModelBlockLfp`, replaced by `Include ModelContainerInv.ModelContainerInv`.
Print Assumptions `list_rose_env_model` = ZF*/IZFU and ChoiceOp parameters + Rocq primitive axioms [m].
Perf (3 interleaved rounds, user median, o=120, load ≤ 1.3) [m]: ModelBlockLfp +0.8%,
ModelNestedEnv −0.8%, ModelNestedEnvTests −0.3%, NestedEnvConsistency −0.2%. ModelBlockNTests is
+12.0% (4.16 → 4.66 s), but the file gained about 470 lines of new proofs (T1-T3), so existing proofs are not slower [i].
The new ModelContainerInv takes 3.9 s. Native line: not rerun. No existing theories file changed and the new file is
only included by a test, so the driver's extraction closure is unchanged [i].
Long tests (`rm -f tests-long/*.vo; make -j8 long-test-typing long-test-cs`): exit 0, 2024 s, max 5.2 GB [m].
