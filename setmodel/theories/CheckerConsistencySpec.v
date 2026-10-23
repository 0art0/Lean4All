(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
From MetaRocq.SafeChecker.guard Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import ConsistencySpec.

(** * Consistency of well-formed global environments

    REVIEW SURFACE, with [ConsistencySpec.v] whose side conditions
    [only_supported] and [safe_axioms] it uses.  The statements proved, in
    [CheckerConsistency.v], for every model of [SetTheory.IZFU]: in a
    well-formed global environment [wf Σ] (what the checker establishes of
    the environment it accepts), no declared constant has
    - the type [forall P : s, P] for a propositional sort [s], whatever the
      annotations of the product, or
    - a declared inductive type without constructors as its type.
    Both hold in either checker mode ([use_sprop]), for the recursor-shaped
    guard [structural_guard_checker] (see [ConsistencySpec.v]).  For every model of
    [SetTheory.IZFU_EM], the same holds with excluded middle among the
    axioms ([CheckerConsistencyEMSig]), and for every model of
    [SetTheory.IZFU_AC] with excluded middle and the axiom of choice
    ([CheckerConsistencyACSig]). *)

Module Type CheckerConsistencySig.

  Axiom wf_env_no_forall_P_P : forall {cf : checker_flags} (Σ : global_env),
    @wf cf structural_guard_checker Σ -> only_supported Σ -> safe_axioms Σ ->
    forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
    Sort.is_propositional s = true ->
    cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.

  Axiom wf_env_no_empty_constant : forall {cf : checker_flags} (Σ : global_env),
    @wf cf structural_guard_checker Σ -> only_supported Σ -> safe_axioms Σ ->
    forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
    declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    cb.(cst_type) = tInd ind u args -> False.

End CheckerConsistencySig.

Module Type CheckerConsistencyEMSig.

  Axiom wf_env_no_forall_P_P : forall {cf : checker_flags} (Σ : global_env),
    @wf cf structural_guard_checker Σ -> only_supported Σ -> classical_safe_axioms Σ ->
    forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
    Sort.is_propositional s = true ->
    cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.

  Axiom wf_env_no_empty_constant : forall {cf : checker_flags} (Σ : global_env),
    @wf cf structural_guard_checker Σ -> only_supported Σ -> classical_safe_axioms Σ ->
    forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
    declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    cb.(cst_type) = tInd ind u args -> False.

End CheckerConsistencyEMSig.

Module Type CheckerConsistencyACSig.

  Axiom wf_env_no_forall_P_P : forall {cf : checker_flags} (Σ : global_env),
    @wf cf structural_guard_checker Σ -> only_supported Σ -> choice_safe_axioms Σ ->
    forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
    Sort.is_propositional s = true ->
    cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.

  Axiom wf_env_no_empty_constant : forall {cf : checker_flags} (Σ : global_env),
    @wf cf structural_guard_checker Σ -> only_supported Σ -> choice_safe_axioms Σ ->
    forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
    declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    cb.(cst_type) = tInd ind u args -> False.

End CheckerConsistencyACSig.
