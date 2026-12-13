# Run 260: the constraint guard, wired

Base e659d6203 (run 259). Commits: 13c212f72 (T1), 7a6b97881 (T2), then a docs commit.
Measurements are in design/r260/. Tags: [m] measured, [i] inferred, [g] guess.

## T1: the guard is threaded through (13c212f72)

- `cont_ok G g c`: the container data stays total. A new record `ccompG Q n C mk` has the same
  data as `ccomp` (`cg_A`, `cg_B`, `cg_g`) and its proof fields under `Q ->`. `co_cc j u v`
  is a `ccompG (G (subst_instance_valuation u v)) …`, and `co_small` takes `G (sub u w)`.
  `cont_env G`, `cont_ok_weak`/`cont_env_weak`, `ccompG_of`, `ccomp_at` and `ccompG_transp` are
  provided. Registration (`reg_cont`, `cs_env`) still produces `G := fun _ => True`. The
  ModelContainerFam chain is NOT guarded, so registration is not guarded either.
- ModelNestedGen Section QN takes `(G) (hGc : gclosed G)`. `hAb`, `hacc` and `hfs` hold under
  `G w`. `qnested_ctor_mono : ctor_mono_on g0 kn mdecl G`, and `qnested_lfp_small w (hw : G w)`.
  New `ctor_mono_of_on_true`; the 6 test callers use it at `G := fun _ => True`.
- ModelNestedAuto Section Block takes `(G) (hGc) (hcs : cont_env G g0 cs)`. Every soundness lemma
  takes `G w`. `block_ctor_mono : ctor_mono_on g0 kn mdecl G`, and `block_small w (hw : G w)`.
- ModelBlocks `nested_shape`:
  - its mono conjunct is `Box (ctor_mono_on (block_base g kn mdecl) kn mdecl (mono_sat (global_constraints (mk_global_env univs rest retro))))`;
  - its smallness conjunct takes `mono_sat (global_constraints (mk_global_env univs rest retro)) (subst_instance_valuation u v)`.
  `block_ok_of` derives this from `wfr` through `mono_sat_of_wf`.
- BlockIrr (`fib_lfp_irr` …) moved from ModelRecursive to ModelLfpOn, with positivity on G only.
- `nested_shape_auto` keeps its statement; its proof uses `G := mono_sat …`.
- Counts are unchanged [m]: typing 24/229, convSpec0 28/661, term 23/63; containers
  [option; t_; list].

## T2: the block check under the constraints (7a6b97881)

- ModelSatLvl:
  - `le_expr` is structural: the same level with a smaller shift, or `Set+n` below a level with
    a shift ≥ n (≥ n−1 for a monomorphic level, which is valued ≥ 1).
  - `exleb` is used in `cstr_dom`/`edomb` instead of `mem`. The search stays one step.
  - ModelContAuto now includes ModelSatLvl.
- ModelNestedAuto (Section Block also takes `φ`, `bf`, then `hGφ : forall w, G w -> satisfies w φ`
  and `hbf`, which says that an earlier block `bf kn' = Some md` that is recursive or propositional
  is ⊂ `bbnd md`):
  - `ce_okub φ` and `contb_atP` use `lvl_eqcb φ`;
  - `fsmall2b` tSort: `super s == s0 || lvl_leqcb φ (super s) s0`;
  - `fsmall2b` tInd: registered container, or `bndb ind u` (earlier block, propositional, or
    recursive with `lvl_leqcb φ (super (subst_instance_sort u sort)) s0`);
  - `bndb_sound`, `bf_of`, `ind_find` and `bf_of_ok` (structural, by induction on the declarations).
- New Instance/ModelNestedShapeC.v:
  - `nested_okcb φ rest kn mdecl := nested_okgb φ (bf_of rest) (cs_of rest) kn mdecl`;
  - `Theorem nested_shape_autoc univs retro rest kn mdecl : cont_okb ((kn, InductiveDecl mdecl) :: rest) -> nested_okcb (snd univs) rest kn mdecl -> GMB.nested_shape (g:=genv_of rest) univs retro kn mdecl rest`;
  - `nested_env_okcb`, `shape_env_autoc` and `env_model_wf_nestedc`.
  `nested_okb` = `nested_okgb UnivConstraintSet.empty (fun _ => None)`, the old check with the old
  statements.
- Tests: tests/Mutual/ModelNestedShapeCTests.v uses the real quoted `nat` and `list`:
  - `ntree : Type@{a}` with a `nat` field is accepted (`nt_ok`) and refused by the run-259 check
    (`nt_not_ok_r259`);
  - `wrap : Type@{b}` with an `ntree` field is accepted under `a+1 <= b` (`wr_ok`) and refused
    without it (`wr_not_ok_free`).
- Counts [m] (the measured φ is `snd PCUICNativeTypingData.typing_environment.(universes)`, 4693
  constraints):
  - typing 24 → 35/229;
  - convSpec0 28 → 80/661;
  - term 23 → 28/63;
  - containers are unchanged, [option; t_; list].
  All the gains are in free-notsmall:ind (typing 74→63, convSpec0 347→295, term 12→7).

## T3 / T4: not landed

- Remaining free-notsmall:ind fields (design/r260/Probe2-T2.out.txt, the first part of each block
  is shown):
  - typing: 29 noocc and 34 recursive (`term` 28 and `list` 6, at BasicAst.625);
  - convSpec0: mostly noocc (`t_`, `binder_annot`, `app_annot_`, `case_info`, …), plus `All` 10
    (recursive, at All_Forall.77/78).
- The recursive ones cannot be bounded structurally [m]:
  - φ gives `625 <= All_Forall.78 = PCUICTyping.118`, never `625 < 118`;
  - the structural bound `g_ind ⊂ 𝕍 (lvl s)` gives `∈ 𝕍 (lvl s + 1)` only.
  The membership `fib … ∈ 𝕍 (lvl s)` of an earlier block is exactly the earlier block's own
  `nested_shape` smallness fact, which holds under that block's guard. Using it needs an oracle
  over `rest` taken from the environment model (GM.block_ok of earlier blocks), not from the
  syntax. `shape_env` is per declaration, so this is a restructuring of the env induction
  (`shape_env` → `env_model`). DECISION NEEDED.
- The noocc ones (`ind_of` = `{x ∈ ind_sem … | …}`) have no structural bound; `ind_sem_sorted` needs
  typing. The same oracle (or a recursive smallness check over the earlier declarations'
  constructor telescopes via `ind_sem_fibre_in_univ`) would be needed [i].
- The container classes (T3: `tUp 625→210`, `list@{max(Set,186,801,802)}` in term, and T2's
  expected All/All2/…/predicate) need guarded registration. ModelContainerFam's `hfs`/`NFF_closed`
  (and `fam_ccomp`) are unguarded, so the `σ ≤ n ≤ ℓ` side conditions cannot be discharged under φ
  in the registration chain. This was not attempted in this run [m].
- T4, occ:app (13 fields): not attempted. R258 found that every one is under `tUp` with distinct
  levels [i].
- Why T2 was chosen first for unlocking: free-notsmall:ind was the largest class (433 fields), and
  needed only the block-level guard plus a bound on earlier blocks.
