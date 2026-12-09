# Run 219: trivial instance and "CIC without inductive types" (increments 3f, 3g)

Base eb812029a (branch setmodel-m6). New file `theories/Core/ModelNoInductives.v` (630 lines), registered in
`_RocqProject.in` right after `Core/ModelSound.v`. No other theory or test file changed. README: one file-map row.

## Commits

- cd08c35dc 3f: `no_positivity`, `no_positivity_stable`, fixpoint/cofixpoint inversion lemmas (no extra hypothesis),
  `no_positivity_*` consequences, functor `ModelNoInductives (Z : IZFU)` with `g_triv`, `triv_ind_fix_interp(_gen)`,
  `triv_decl_facts` (325 lines).
- ea15716c5 3g: `axiom_free` (restated, same text as root ConsistencySpec), environment lemmas, `gconst_of`, `consts_inv`,
  `consts_sound`, `consts_inv_all`, `consistency_no_inductives`; PA archive `design/r219/PA-no-inductives.*.txt`
  (+305 lines).
- No quotient commit: see Deviations.
- Docs commit: this file, the handoff block, the R218 follow-up section, README row.

## Exact statements (theories/Core/ModelNoInductives.v)

Outside the functor: `no_positivity`, `axiom_free`, Section `Inv` (Context `{pc} {pst} {cf} {gc} {gcc} (Σ : global_env_ext)
(wfΣ : wf Σ)`), Section `NoInd` (Context `{cf} {gc} {gcc}`, local instances `no_positivity`/`no_positivity_stable`,
`(Σ : global_env_ext) (wfΣ : wf Σ)`). Inside `Module ModelNoInductives (Import Z : IZFU)` (which Includes
`ModelSound.ModelSound Z`): the rest; Sections `Triv` and `Consts` have Context `{cf} {gc} {gcc}` and the same local
instances.

```coq
Definition no_positivity : PositivityCriterion := {| positive_inductive _ _ _ := False |}.

Definition no_positivity_stable : @PositivityStable no_positivity.
Definition axiom_free (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with
                   | ConstantDecl cb => cb.(cst_quot) = None -> cb.(cst_body) <> None
                   | InductiveDecl _ => True
                   end) Σ.(declarations).

Section Inv.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma typed_ind_declared Γ i u args T :
  Σ ⨾ Γ ⊢ tInd i u args : T -> ∑ md id, declared_inductive Σ i md id.
Lemma decompose_up_wf_local t : forall Γ T,
  Σ ⨾ Γ ⊢ t : T -> wf_local Σ (decompose_prod_assum_up Γ t).1.
Lemma check_one_fix_declared Γ d kn :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> check_one_fix d = Some kn ->
  ∑ i md id, declared_inductive Σ (mkInd kn i) md id.
Lemma decompose_up_typed t : forall Γ T,
  Σ ⨾ Γ ⊢ t : T -> ∑ T', Σ ⨾ (decompose_prod_assum_up Γ t).1 ⊢ (decompose_prod_assum_up Γ t).2 : T'.
Lemma check_one_cofix_declared Γ d kn :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> check_one_cofix d = Some kn ->
  ∑ i md id, declared_inductive Σ (mkInd kn i) md id.
Lemma map_option_out_cons_inv {A B} (f : A -> option B) l b bs :
  map_option_out (map f l) = Some (b :: bs) -> ∑ a l', (l = a :: l') × f a = Some b.
Lemma wf_fixpoint_declared Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_fixpoint Σ mfix ->
  ∑ kn i md id, declared_inductive Σ (mkInd kn i) md id ×
    check_recursivity_kind (lookup_env Σ) kn Finite = true.
Lemma wf_cofixpoint_declared Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_cofixpoint Σ mfix ->
  ∑ kn i md id, declared_inductive Σ (mkInd kn i) md id ×
    check_recursivity_kind (lookup_env Σ) kn CoFinite = true.
Lemma no_positivity_arities kn m : declared_minductive Σ kn m -> arities_decl m = m.
Lemma no_positivity_body ind m id : declared_inductive Σ ind m id ->
  id.(ind_ctors) = [] /\ id.(ind_projs) = [] /\ id.(ind_kelim) = None /\ m.(ind_variance) = None.
Lemma no_positivity_recursivity kn i md id r :
  declared_inductive Σ (mkInd kn i) md id -> check_recursivity_kind (lookup_env Σ) kn r = false.
Lemma no_positivity_fix Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_fixpoint Σ mfix -> False.
Lemma no_positivity_cofix Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_cofixpoint Σ mfix -> False.
Lemma no_positivity_quot c cb : Σ.1.(retroknowledge) = Retroknowledge.empty ->
  declared_constant Σ c cb -> cb.(cst_quot) = None.
Lemma no_positivity_uniq kn m m' : declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m'.
Lemma empty_in_interp_sort v s : ∅ ∈ interp_sort v s.
Definition triv_ctor (Σ : global_env) (ind : inductive) (k : nat) (u : Instance.t) (v : valuation)
    (args : list ZFSet) : ZFSet :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
    match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
    | Some idecl => ctor_sem mdecl idecl k u v args
    | None => ∅
    end
  | _ => ∅
  end.

Definition g_triv (Σ : global_env) (gconst : kername -> Instance.t -> valuation -> ZFSet) : genv :=
  mk_genv gconst (fun _ _ _ _ => ∅) (triv_ctor Σ) (fun _ _ _ _ _ _ => []).

Lemma g_triv_ok Σ gconst :
  (forall c u1 u2 v1 v2, inst_agree u1 u2 v1 v2 -> gconst c u1 v1 ≡ gconst c u2 v2) ->
  genv_ok (g_triv Σ gconst).
Lemma def_types_typing (Σ : global_env_ext) (g : genv) Γ mfix :
  All (on_def_type (lift_typing1 (fun Δ t T => ((Σ ;;; Δ |- t : T) × Pty Σ g Δ t T)%type)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix.
Theorem triv_ind_fix_interp_gen (Σr : global_env_ext) (Σ : global_env) gconst :
  wf Σr -> wf Σ -> (forall kn m, declared_minductive Σr kn m -> declared_minductive Σ kn m) ->
  ind_fix_interp Σr (g_triv Σ gconst).
Corollary triv_ind_fix_interp (Σ : global_env_ext) gconst :
  wf Σ -> ind_fix_interp Σ (g_triv Σ gconst).
Theorem triv_decl_facts (Σ : global_env_ext) :
  wf Σ -> Σ.1.(retroknowledge) = Retroknowledge.empty ->
  (forall ind m id, declared_inductive Σ ind m id -> tclosed (declared_name Σ) 0 (List.rev m.(ind_params))) ->
  decl_facts Σ.
Lemma declared_name_fresh univs retro kn rest c :
  fresh_global kn rest -> declared_name (mk_global_env univs rest retro) c -> c <> kn.
Lemma declared_cons_inv univs retro kn d rest c cb :
  fresh_global kn rest ->
  declared_constant (mk_global_env univs ((kn, d) :: rest) retro) c cb ->
  (c = kn /\ d = ConstantDecl cb) \/
  (c <> kn /\ declared_constant (mk_global_env univs rest retro) c cb).
Lemma declared_name_cons univs retro kn d rest c :
  declared_name (mk_global_env univs rest retro) c ->
  declared_name (mk_global_env univs ((kn, d) :: rest) retro) c.
Lemma declared_minductive_cons_inv univs retro kn d rest c m :
  fresh_global kn rest ->
  declared_minductive (mk_global_env univs ((kn, d) :: rest) retro) c m ->
  (c = kn /\ d = InductiveDecl m) \/
  (c <> kn /\ declared_minductive (mk_global_env univs rest retro) c m).
Lemma tclosed_impl (P Q : kername -> bool) k T :
  (forall c, P c -> Q c) -> tclosed P k T -> tclosed Q k T.
Lemma tclosed_app P k T1 T2 :
  tclosed P k (T1 ++ T2) = tclosed P k T1 && tclosed P (#|T1| + k) T2.
Lemma instance_valuation_satisfies {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ Σ0 : global_env) φ univs u v :
  wf Σ0 -> Σ0.(universes) = Σ.(universes) -> on_udecl Σ.(universes) univs ->
  consistent_instance_ext (Σ, φ) univs u ->
  satisfies v (global_ext_constraints (Σ, φ)) ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ, univs)).
Lemma wfl_tclosed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} (Σ : global_env_ext)
    (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> wfm (declared_name Σ.1) #|Γ| t) Γ :
  All_local_env (lift_typing typing Σ) Γ -> tclosed (declared_name Σ.1) 0 (List.rev Γ).
Fixpoint gconst_of (Σf : global_env) (decls : global_declarations) : kername -> Instance.t -> valuation -> ZFSet :=
  match decls with
  | [] => fun _ _ _ => ∅
  | (kn, ConstantDecl cb) :: rest => fun c u v =>
    if c == kn then
      match cb.(cst_body) with
      | Some b => interp (g_triv Σf (gconst_of Σf rest)) (subst_instance_valuation u v) (fun _ => ∅) b
      | None => ∅
      end
    else gconst_of Σf rest c u v
  | (_, InductiveDecl _) :: rest => gconst_of Σf rest
  end.

Lemma gconst_of_ok Σf decls c u1 u2 v1 v2 :
  inst_agree u1 u2 v1 v2 -> gconst_of Σf decls c u1 v1 ≡ gconst_of Σf decls c u2 v2.
Lemma gtriv_ok Σf decls : genv_ok (g_triv Σf (gconst_of Σf decls)).
Lemma g_triv_const Σf gc c u v : g_const (g_triv Σf gc) c u v = gc c u v.
Lemma gconst_of_head Σf kn cb rest u v :
  gconst_of Σf ((kn, ConstantDecl cb) :: rest) kn u v =
  match cb.(cst_body) with
  | Some b => interp (g_triv Σf (gconst_of Σf rest)) (subst_instance_valuation u v) (fun _ => ∅) b
  | None => ∅
  end.
Lemma gconst_of_fresh Σf kn d rest c u v :
  c <> kn -> gconst_of Σf ((kn, d) :: rest) c u v = gconst_of Σf rest c u v.
Record consts_inv (Σf Σr : global_env) : Type := {
  inv_wfm : forall c cb, declared_constant Σr c cb ->
    wfm (declared_name Σr) 0 cb.(cst_type) /\
    (forall b, cb.(cst_body) = Some b -> wfm (declared_name Σr) 0 b);
  inv_const : forall φ, const_interp (Σr, φ) (g_triv Σf (gconst_of Σf Σr.(declarations)));
  inv_params : forall ind m id, declared_inductive Σr ind m id ->
    tclosed (declared_name Σr) 0 (List.rev m.(ind_params)) }.

Lemma consts_sound (Σf Σr : global_env) φ :
  wf Σf -> wf Σr -> Σr.(retroknowledge) = Retroknowledge.empty ->
  (forall kn m, declared_minductive Σr kn m -> declared_minductive Σf kn m) ->
  consts_inv Σf Σr -> sound_par (Σr, φ) (g_triv Σf (gconst_of Σf Σr.(declarations))).
Lemma consts_inv_all univs retro declsF decls :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  wf (mk_global_env univs declsF retro) ->
  on_global_decls (lift_typing typing) univs retro decls ->
  (forall d, In d decls -> In d declsF) ->
  axiom_free (mk_global_env univs decls retro) ->
  consts_inv (mk_global_env univs declsF retro) (mk_global_env univs decls retro).
Theorem consistency_no_inductives (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext no_positivity cf gc Σ -> axiom_free Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
```

Elaborated corollary (`Set Printing Implicit`, from `design/r219/PA-no-inductives.out.txt`):

```
N.consistency_no_inductives :
forall {cf : config.checker_flags} {gc : PCUICGuard.GuardChecker},
@PCUICGuardSpecification.GuardCheckerCorrect cf gc ->
forall (Σ : global_env_ext) (na : aname) (s : Sort.t) (t : term),
retroknowledge Σ.1 = Retroknowledge.empty ->
@PCUICTyping.wf_ext no_positivity cf gc Σ ->
axiom_free Σ.1 ->
Sort.is_propositional s = true ->
@PCUICTyping.typing cf gc Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) ->
False
```

Hypotheses: empty retroknowledge (as in root `consistency_gen`), `wf_ext` with the criterion rejecting every block,
`axiom_free` (every non-quotient constant has a body), a propositional sort, and the closed typing judgement. `typing`
itself does not depend on the positivity criterion. `GuardCheckerCorrect` is the abstract guard class; no concrete
guard occurs.

## Print Assumptions (design/r219/PA-no-inductives.out.txt)

59 axioms: the stdlib primitive-type axioms (PrimInt63, PrimFloat, PrimString, Uint63Axioms, FloatAxioms) and the
`IZFU` interface `Z.ZF*` (21 names). All are in the PA10 axiom list (`comm -23` against `design/r185/PA10.out.txt`
is empty). No `ChoiceOp` (`Z.ZFchoice`) and no new axiom: with no axioms and no quotients every constant has a body,
so the model needs no choice.

## Deviations

1. Quotients (call 2): no explicit "no quotient constants" hypothesis and no second 3g commit. `on_quot_decl` requires
   `quot_schema retroknowledge k = Some cst_type` for a quotient constant, and `quot_schema Retroknowledge.empty k = None`.
   The empty-retroknowledge hypothesis, already required by `decl_facts.df_free : PrimitiveFree Σ`, therefore excludes
   quotient constants (`no_positivity_quot`). Supporting quotients would need `df_free` to be weakened (to
   `no_primitive_types`), which changes the records of run 218 (out of scope; stop rule).
2. Axioms (call 1): `axiom_free` only, restated in Core (same text as ConsistencySpec). `safe_axioms_decls`/`em_hyp`/`ac_hyp`
   are not moved: the general (em/ac) version also needs the axiom interpretation of Mutual/ModelAxioms (ChoiceOp,
   axiom types), which is not a pure text move.
3. `triv_decl_facts` takes one hypothesis beyond R218's proposal: the parameters of every block are closed
   (`tclosed (declared_name Σ) 0 (rev ind_params)`). Deriving it from `wf` alone needs the soundness of the prefix
   (`wfl_tclosed`), so the corollary discharges it in the environment induction (`consts_inv.inv_params`).
4. `triv_ind_fix_interp` comes with a generalisation `triv_ind_fix_interp_gen` (`g_triv` looks constructors up in an
   extension `Σ` of `Σr`), used by the induction over prefixes.
5. `no_positivity`/`no_positivity_stable` are `Definition`s (local `Existing Instance` in the sections) rather than
   `#[export] Instance`, so importing the file does not install a global criterion.
6. Small environment helpers (`declared_name_fresh`, `declared_cons_inv`, `declared_name_cons`,
   `declared_minductive_cons_inv`, `tclosed_impl`, `tclosed_app`, `instance_valuation_satisfies`, `wfl_tclosed`) are
   restated in the Core functor (same proofs as Mutual/ModelGlobal and ModelFixType); the Mutual copies are unchanged.

## Core-dependency check (`design/r218/coredep.py.txt`, which globs theories/Core)

```
core files checked: 20  with Mutual/Nested deps: 0
```

## Verification (each commit; `design/r219/verify.txt`)

make -j8 0, `make -f Makefile.rocq -q real-all` 0, `make -j8 tests` 0, coverage prints only the RelevanceSketch line,
PA10 byte-identical, coredep 0. Final tree (`rm -f tests-long/*.vo; make -j8 long-test-typing long-test-cs`): exit 0, 2073 s, load 0.93-1.50 (`design/r219/long-tests.txt`).

## Perf

3 rounds (`design/r219/perf-final.txt`, load 0.72-1.11): ModelSound 12.61 s, ModelNestedEnv 21.15 s, ModelNestedEnvTests
107.00 s (means); run 218 final means 12.85 / 21.25 / 107.24 s: -1.9%, -0.5%, -0.2%. No existing `.v` file changed and none of the three timed files loads the new one, so
their dependency closures are unchanged.
