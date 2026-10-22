(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
     PCUICEquality PCUICTyping PCUICSigmaCalculus PCUICAnnotationSkeleton
     PCUICNamelessDef PCUICRenameDef PCUICInstDef PCUICWeakeningEnv.

(* The correctness of the guard condition checker is a hypothesis of the
   theorems that use it: they take an instance [{gcc : GuardCheckerCorrect}]
   as a class argument, next to [{cf : checker_flags}] and
   [{gc : GuardChecker}]. *)

Definition tFixCoFix (b:FixCoFix) := match b with Fix => tFix | CoFix => tCoFix end.

Definition nl_mfix (mfix : mfixpoint) := map (map_def_anon nl nl) mfix.

(* A definition's recorded sort moves under a universe instance, as it does in
   [subst_instance_constr] at [tFix], so this is [map_def_su]: the class below
   has to speak about the mfixpoint the instantiation of a [tFix] node actually
   contains. *)
Definition subst_instance_mfix (mfix : mfixpoint) u :=
  map (map_def_su (subst_instance_sort u) (subst_instance u) (subst_instance u)) mfix.

Definition inst_mfix (mfix : mfixpoint) σ := map (map_def (inst σ) (inst (up (List.length mfix) σ))) mfix.

Definition rename_mfix (mfix : mfixpoint) f := map (map_def (rename f) (rename (shiftn (List.length mfix) f))) mfix.

(* [guard_red1] is DROPPED while the reduction theory is out of this branch:
   it is stated with [red1], which lives in the legacy [PCUICReduction.v].
   Nothing in the build uses it, and [PCUICWeakeningEnvConv.v] already drops
   [weakening_env_red1] for the same reason. *)
Class GuardCheckerCorrect `{checker_flags} {gc : GuardChecker} :=
{
  (* Reconstructing typing annotations preserves guard acceptance. The term
     view retains saturation and computational syntax; the environment view
     retains the declaration data inspected by recursive-block checks. *)
  guard_term_reannotation b Σ Γ mfix out :
    map skeleton_def mfix = map skeleton_def out ->
    guard b Σ Γ mfix -> guard b Σ Γ out ;

  guard_environment_reannotation b (Σ Σ' : global_env_ext) Γ mfix :
    guard_annotation_lookup_agreement Σ.1 Σ'.1 ->
    guard b Σ Γ mfix -> guard b Σ' Γ mfix ;

  guard_eq_term b Σ Γ mfix mfix' idx :
    upto_names (tFixCoFix b mfix idx) (tFixCoFix b mfix' idx) ->
    guard b Σ Γ mfix ->
    guard b Σ Γ mfix' ;

  (* Stability along LOOKUP AGREEMENT rather than along [extends].  A guard
     condition reads the environment only to look declarations up, so it is
     stable under any environment that answers those lookups the same way and
     declares at least as much; every concrete checker satisfies that.  The
     weaker relation is what the ARITIES environments satisfy, and a constructor's
     type, its arguments and its indices are typed there, so weakening an
     [on_global_decl] needs the hypothesis at this shape.  [extends] does not do: its
     declaration component compares whole [lookup_globals] lists, and putting the
     same declaration in front of both sides makes the target's list at that name
     gain an entry. *)
  guard_extends b (Σ Σ':global_env_ext) Γ mfix :
    lookup_agree Σ.1 Σ'.1 ->
    guard b Σ Γ mfix ->
    guard b Σ' Γ mfix ;

  (* Finishing a block replaces its non-eliminable arity view with the
     checked declaration. The checker must not rely on the absence of its
     constructors while checking terms in the arity environment. *)
  guard_complete b (Σ : global_env_ext) kn md Γ mfix :
    declared_minductive Σ kn md ->
    guard b (arities_env Σ kn md) Γ mfix ->
    guard b Σ Γ mfix ;

  guard_context_cumulativity `{checker_flags} b Σ Γ Γ' mfix :
    All2_fold (cumul_decls (cumulSpec0 typing)
                (fun Σ => compare_sort Σ Conv) Σ) Γ' Γ ->
    guard b Σ Γ mfix ->
    guard b Σ Γ' mfix ;

  guard_subst_instance `{checker_flags} b Σ Γ mfix u univs :
    consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    guard b Σ Γ mfix ->
    guard b (Σ.1, univs) (subst_instance u Γ) (subst_instance_mfix mfix u) ;

  guard_inst `{checker_flags} b Σ Γ Δ mfix σ :
    Σ ;;; Γ ⊢ σ : Δ ->
    guard b Σ Δ mfix ->
    guard b Σ Γ (inst_mfix mfix σ) ;

  guard_rename `{checker_flags} b P Σ Γ Δ mfix f :
    urenaming P Γ Δ f ->
    guard b Σ Γ mfix ->
    guard b Σ Δ (rename_mfix mfix f) ;

}.

Definition fix_guard_eq_term `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_eq_term Fix.
Definition fix_guard_subst_instance `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_subst_instance Fix.
Definition fix_guard_complete `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_complete Fix.
Definition fix_guard_extends `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_extends Fix.
Definition fix_guard_context_cumulativity `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_context_cumulativity Fix.
Definition fix_guard_inst `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_inst Fix.
Definition fix_guard_rename `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_rename Fix.

Definition cofix_guard_eq_term `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_eq_term CoFix.
Definition cofix_guard_subst_instance `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_subst_instance CoFix.
Definition cofix_guard_complete `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_complete CoFix.
Definition cofix_guard_extends `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_extends CoFix.
Definition cofix_guard_context_cumulativity `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_context_cumulativity CoFix.
Definition cofix_guard_inst `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_inst CoFix.
Definition cofix_guard_rename `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_rename CoFix.
