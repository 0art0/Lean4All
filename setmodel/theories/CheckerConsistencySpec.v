(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import ConsistencySpec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.

(** * Consistency of well-formed global environments

    REVIEW SURFACE, with [ConsistencySpec.v].  Proved in
    [CheckerConsistency.v] for every model of [SetTheory.IZFU]: in a
    well-formed global environment ([wf Σ], what a checker establishes) with
    supported inductive types and no axioms, no constant has type
    [forall P : s, P] for a propositional [s], whatever the annotations, nor
    an empty inductive type.  Below, the same with the axioms of
    [safe_axiom_type]. *)

Module Type CheckerConsistencySig.

  Axiom wf_env_no_forall_P_P : forall {cf : checker_flags} (Σ : global_env),
    Σ.(retroknowledge) = Retroknowledge.empty ->
    @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> axiom_free Σ ->
    forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
    Sort.is_propositional s = true ->
    cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.

  Axiom wf_env_no_empty_constant : forall {cf : checker_flags} (Σ : global_env),
    Σ.(retroknowledge) = Retroknowledge.empty ->
    @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> axiom_free Σ ->
    forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
    declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    cb.(cst_type) = tInd ind u args -> False.

End CheckerConsistencySig.

(** ** Axioms *)

(** In every model of [IZFU] ([CheckerConsistencyAxioms]). *)
Module Type CheckerConsistencyAxiomsSig.

  Axiom wf_env_no_forall_P_P : forall {cf : checker_flags} (Σ : global_env),
    Σ.(retroknowledge) = Retroknowledge.empty ->
    @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> safe_axioms Σ ->
    forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
    Sort.is_propositional s = true ->
    cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.

  Axiom wf_env_no_empty_constant : forall {cf : checker_flags} (Σ : global_env),
    Σ.(retroknowledge) = Retroknowledge.empty ->
    @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> safe_axioms Σ ->
    forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
    declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    cb.(cst_type) = tInd ind u args -> False.

End CheckerConsistencyAxiomsSig.

(** In every model of [IZFU_EM], with excluded middle ([CheckerConsistencyEM]). *)
Module Type CheckerConsistencyEMSig.

  Axiom wf_env_no_forall_P_P : forall {cf : checker_flags} (Σ : global_env),
    Σ.(retroknowledge) = Retroknowledge.empty ->
    @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> classical_safe_axioms Σ ->
    forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
    Sort.is_propositional s = true ->
    cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.

  Axiom wf_env_no_empty_constant : forall {cf : checker_flags} (Σ : global_env),
    Σ.(retroknowledge) = Retroknowledge.empty ->
    @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> classical_safe_axioms Σ ->
    forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
    declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    cb.(cst_type) = tInd ind u args -> False.

End CheckerConsistencyEMSig.

(** In every model of [IZFU_AC], with excluded middle and choice ([CheckerConsistencyAC]). *)
Module Type CheckerConsistencyACSig.

  Axiom wf_env_no_forall_P_P : forall {cf : checker_flags} (Σ : global_env),
    Σ.(retroknowledge) = Retroknowledge.empty ->
    @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> choice_safe_axioms Σ ->
    forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
    Sort.is_propositional s = true ->
    cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.

  Axiom wf_env_no_empty_constant : forall {cf : checker_flags} (Σ : global_env),
    Σ.(retroknowledge) = Retroknowledge.empty ->
    @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> choice_safe_axioms Σ ->
    forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
    declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    cb.(cst_type) = tInd ind u args -> False.

End CheckerConsistencyACSig.
