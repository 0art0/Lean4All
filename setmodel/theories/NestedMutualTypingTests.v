(* Distributed under the terms of the MIT license. *)
(** Actual PCUIC typing derivations for assembled rose/list declarations in
    the arities-only staging environment. No successful checker run or global
    well-formedness of the generated block is assumed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses PCUICSubslet PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualTyping.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Section Rose.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Let staged := arities_env Σ nm_target nmd_rose.
Lemma nmt_rose_family Γ i : i < 2 -> wf_local staged Γ ->
 typing staged Γ (tInd (mkInd nm_target i) [] []) (tSort Sort.type0).
Proof.
 intros small hw. replace Sort.type0 with (subst_instance_sort [] Sort.type0) by (apply closedu_subst_instance_univ; reflexivity).
 destruct i as [|[|i]]; [| |lia].
 - eapply type_Ind with (u := []) (mdecl := arities_decl nmd_rose)
     (idecl := arities_body (nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view));
     [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
 - eapply type_Ind with (u := []) (mdecl := arities_decl nmd_rose)
     (idecl := arities_body (nested_declaration_body nm_target [] 1 [] 1 nmd_list_view));
     [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
Qed.
Lemma nmt_rose_field Γ i : i < 2 -> wf_local staged Γ ->
 lift_typing typing staged Γ (j_vass_s nm_name (tInd (mkInd nm_target i) [] []) Sort.type0).
Proof.
 intros small hw. split; [exact tt|]. exists Sort.type0. split.
 - now apply nmt_rose_family.
 - constructor; split; reflexivity.
Qed.
Ltac rose_context := first [assumption | apply localenv_nil |
 apply localenv_cons_abs; [rose_context|eapply nmt_rose_field; [lia|rose_context]]].
Lemma nmt_rose_views Γ : wf_local staged Γ ->
 (nested_constructor_typed staged nm_target [] 1 0 Sort.type0 Γ nm_node *
  nested_constructor_typed staged nm_target [] 1 1 Sort.type0 Γ nm_nil *
  nested_constructor_typed staged nm_target [] 1 1 Sort.type0 Γ nm_cons)%type.
Proof.
 intro hw. split; [split|].
 - apply nct_argument; [apply nmt_rose_field; [lia|exact hw]|].
   apply nct_result. apply nmt_rose_family; [lia|rose_context].
 - apply nct_result. apply nmt_rose_family; [lia|exact hw].
 - apply nct_argument; [apply nmt_rose_field; [lia|exact hw]|].
   apply nct_argument; [apply nmt_rose_field; [lia|rose_context]|].
   apply nct_result. apply nmt_rose_family; [lia|rose_context].
Qed.
Theorem nmt_rose_constructor_typing :
 Alli (fun i body => All (fun c => typing staged [] c.(cstr_type)
   (tSort (it_sort_of_prod nmd_rose.(ind_params) (it_sort_of_prod c.(cstr_args) body.(ind_sort)))))
   body.(ind_ctors)) 0 nmd_rose.(ind_bodies).
Proof.
 destruct (nmt_rose_views [] localenv_nil) as [[node nil] cons].
 repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
 all: eapply nested_declaration_constructor_typed; [constructor; constructor|eassumption].
Qed.
Theorem nmt_rose_arity_typing :
 All (fun body => typing Σ [] body.(ind_type) (tSort body.(ind_type_sort))) nmd_rose.(ind_bodies).
Proof.
 repeat first [apply All_cons | apply All_nil].
 all: apply type_Sort; [constructor|apply wf_sort_type0].
Qed.
End Rose.

(** Two distinct original parameters specialize to the same captured type.
    The dependent index survives as an index over that capture. *)
Definition nmt_capture := {| nb_name := nm_name; nb_sort := Sort.super Sort.type0;
                            nb_type := tSort Sort.type0 |}.
Definition nmt_capture_index := {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := tRel 0 |}.
Definition nmt_capture_view :=
 {| nbv_name := "captured"; nbv_captures := [nmt_capture]; nbv_indices := [nmt_capture_index];
    nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := [] |}.
Definition nmt_original_parameters := [nested_binder_decl nmt_capture; nested_binder_decl nmt_capture].
Definition nmt_original_indices := [vass nm_name Sort.type0 (tRel 1)].
Section Capture.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Lemma nmt_capture_binder Γ : wf_local Σ Γ ->
 lift_typing typing Σ Γ (j_vass_s nm_name (tSort Sort.type0) (Sort.super Sort.type0)).
Proof.
 intro hw. split; [exact tt|]. exists (Sort.super Sort.type0). split.
 - apply type_Sort; [exact hw|apply wf_sort_type0].
 - constructor; split; reflexivity.
Qed.
Lemma nmt_capture_context : wf_local Σ [nested_binder_decl nmt_capture].
Proof. apply localenv_cons_abs; [constructor|apply nmt_capture_binder; constructor]. Qed.
Lemma nmt_capture_argument : typing Σ [nested_binder_decl nmt_capture] (tRel 0) (tSort Sort.type0).
Proof. eapply type_Rel with (n := 0) (decl := nested_binder_decl nmt_capture); [apply wf_local_c_of_wf_local, nmt_capture_context|reflexivity]. Qed.
Lemma nmt_capture_repeated_substitution :
 subslet Σ [nested_binder_decl nmt_capture] [tRel 0;tRel 0] nmt_original_parameters.
Proof.
 apply cons_let_ass; [apply cons_let_ass; [constructor|exact nmt_capture_argument]|exact nmt_capture_argument].
Qed.
Lemma nmt_capture_original_context :
 wf_local Σ ([nested_binder_decl nmt_capture] ,,, nmt_original_parameters ,,, nmt_original_indices).
Proof.
 assert (three : wf_local Σ [nested_binder_decl nmt_capture; nested_binder_decl nmt_capture; nested_binder_decl nmt_capture]).
 { repeat (apply localenv_cons_abs; [|apply nmt_capture_binder]); constructor. }
 apply localenv_cons_abs; [exact three|]. split; [exact tt|]. exists Sort.type0. split.
 - eapply type_Rel with (n := 1) (decl := nested_binder_decl nmt_capture); [exact three|reflexivity].
 - constructor; split; reflexivity.
Qed.
Example nmt_capture_substituted_indices :
 nested_binders_context nmt_capture_view.(nbv_indices) = subst_context [tRel 0;tRel 0] 0 nmt_original_indices.
Proof. reflexivity. Qed.
Theorem nmt_capture_specialized_arity {gcc : GuardCheckerCorrect} (wfΣ : wf Σ) :
 typing Σ [] (ind_type (nested_declaration_body nm_target [] 1 [] 1 nmt_capture_view))
   (tSort (ind_type_sort (nested_declaration_body nm_target [] 1 [] 1 nmt_capture_view))).
Proof.
 eapply nested_declaration_specialized_arity_typed with
  (formal_parameters := nmt_original_parameters) (original_indices := nmt_original_indices)
  (actual_parameters := [tRel 0;tRel 0]);
 [exact wfΣ|exact nmt_capture_repeated_substitution|exact nmt_capture_original_context|
 exact nmt_capture_substituted_indices|apply wf_sort_type0].
Qed.
End Capture.
