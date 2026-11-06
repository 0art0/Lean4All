(* Distributed under the terms of the MIT license. *)
(** Source checking supplies stage soundness and constructor-shape smallness.
    No generated-body typing, candidate-family invariant or smallness premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedComparisonRecursiveOpening
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualCheckingTests.
Module ModelNestedUnitArityTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedComparisonRecursiveOpening.ModelNestedComparisonRecursiveOpening Z C.
Import L.
Section Source.
Context {cf : checker_flags} univs retro rest
 (wfbase : wf (mk_global_env univs rest retro))
 (modeled : env_model (mk_global_env univs rest retro))
 (fresh : fresh_global nm_target rest)
 (legal : on_udecl univs nmd_rose.(ind_universes)).
Let base := mk_global_env univs rest retro.
Let stage := mk_global_env univs ((nm_target,InductiveDecl (arities_decl nmd_rose))::rest) retro.
Let checked := nmc_rose_checked (base,nmd_rose.(ind_universes)).
Definition rose_stage_model : wf stage × env_model stage :=
 nested_checked_arity_stage univs retro nm_target nmd_rose rest wfbase fresh modeled legal checked.
Definition rose_unit_typing_sound φ :=
 nested_checked_unit_arity_sound univs retro nm_target nmd_rose rest
 wfbase fresh modeled legal checked φ.
Let body := nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view.
Let ctor := nested_declaration_constructor nm_target [] 1 [] 0 Sort.type0 ("node",nm_node).
Theorem rose_node_scoped :
 tclosed (fun _ => true) 0 (ptel nmd_rose) /\
 tclosed (fun _ => true) #|nmd_rose.(ind_params)| (ctel ctor) /\
 forallb (wfm (fun _ => true) (#|ctel ctor| + #|nmd_rose.(ind_params)|)) ctor.(cstr_indices).
Proof.
 exact (nested_checked_constructor_scoped univs retro nm_target nmd_rose rest
   wfbase fresh modeled legal checked 0 body 0 ctor eq_refl eq_refl).
Qed.
Theorem rose_unit_node_shapes v E :
 satisfies v (global_ext_constraints (stage,Monomorphic_ctx)) ->
 tset (gAr rest nm_target nmd_rose nested_unit_family) v (List.rev ctor.(cstr_args)) E ∈
   𝕍 (lvl v Sort.type0).
Proof.
 intros hv. refine (nested_checked_unit_constructor_small univs retro nm_target nmd_rose rest
   wfbase fresh modeled legal checked 0 body 0 ctor eq_refl eq_refl v E hv eq_refl _).
 constructor.
Qed.
End Source.
End ModelNestedUnitArityTests.
