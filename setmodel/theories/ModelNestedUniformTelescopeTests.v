(* Distributed under the terms of the MIT license. *)
(** Dependent field/result substitution, including a local definition. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCaseInstantiation PCUICContextSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedUniformTelescope
 ModelNestedUniformTelescope NestedMutualSyntaxTests.
From Stdlib Require Import ssreflect.
Definition nut_parameters : context :=
 [vass nm_name Sort.type1 (tSort Sort.type0); vass nm_name Sort.type1 (tSort Sort.type0)].
Definition nut_fields : context :=
 [vdef nm_name Sort.type0 (tRel 0) (tRel 2);
  vass nm_name Sort.type0 (tRel 1); vass nm_name Sort.type0 (tRel 1)].
Definition nut_actual := [tRel 1;tRel 0].
Definition nut_indices := [tRel 2;tRel 1;tRel 0;tRel 3;tRel 4].
Example nut_partial_fields :
 map decl_type (nested_uniform_fields [] 1 nut_actual nut_fields) = [tRel 2;tRel 1;tRel 2].
Proof. reflexivity. Qed.
Example nut_partial_indices :
 map (nested_uniform_result [] 1 nut_actual 3) nut_indices =
 [tRel 2;tRel 1;tRel 0;tRel 3;tRel 5].
Proof. reflexivity. Qed.
Example nut_definition_not_argument : context_assumptions nut_fields = 2.
Proof. reflexivity. Qed.
Lemma nut_parameter_substitution : context_subst nut_parameters nut_actual (List.rev nut_actual).
Proof. apply context_subst_assumption_context; [repeat constructor|reflexivity]. Qed.

Definition nut_constructor : constructor_body :=
 {| cstr_name := "indexed"; cstr_args := nut_fields; cstr_indices := nut_indices; cstr_arity := 2;
    cstr_type := it_mkProd_or_LetIn (nut_fields ++ nut_parameters) Sort.type0
       (tInd (mkInd nm_target 0) [] ([tRel 4;tRel 3] ++ nut_indices)) |}.
Module ModelNestedUniformTelescopeTests (Import Z : IZFU).
Include ModelNestedUniformTelescope.ModelNestedUniformTelescope Z.
Import L.
Set Default Goal Selector "!".
Example nut_generic_fields_fit g v A B x y : x ∈ A -> y ∈ B ->
 nested_generic_fits g v [] 1 nut_actual nut_fields nut_indices
   (scons B (scons A (fun _ => ∅))) [x;y] [x;y;y;B;A].
Proof. intros hx hy. split; [reflexivity|]. split; [split; [exact hx|split; [exact hy|exact ttS]]|reflexivity]. Qed.
Example nut_source_fields_fit g v A B x y : x ∈ A -> y ∈ B ->
 nested_bound_fits g v [] nut_fields nut_indices
   (tenv g v (List.rev nut_parameters) (scons B (scons A (fun _ => ∅)))
     (map (interp g v (scons B (scons A (fun _ => ∅)))) nut_actual)) [x;y] [x;y;y;B;A].
Proof.
 intros hx hy. apply (sndS (nested_uniform_source_constructor_fits g v [] 1
   nut_parameters nut_actual nut_fields nut_indices (scons B (scons A (fun _ => ∅)))
   [x;y] [x;y;y;B;A] nut_parameter_substitution)).
 exact (nut_generic_fields_fit g v A B x y hx hy).
Qed.
Example nut_wrong_result_rejected g v A B x y z :
 nested_generic_fits g v [] 1 nut_actual nut_fields nut_indices
   (scons B (scons A (fun _ => ∅))) [x;y] [z;y;y;B;A] -> x ≡ z.
Proof.
 intros [_ [_ equal]]. exact (fequal (fun values => nth 0 values ∅) equal).
Qed.
Example nut_residual_value_changes g v A B B' x y : x ∈ A -> y ∈ B' ->
 nested_generic_fits g v [] 1 [tRel 2;tRel 0] nut_fields nut_indices
   (scons B' (scons B (scons A (fun _ => ∅)))) [x;y] [x;y;y;B';A].
Proof. intros hx hy. split; [reflexivity|]. split; [split; [exact hx|split; [exact hy|exact ttS]]|reflexivity]. Qed.
Example nut_nullary_fits g v E : nested_generic_fits g v [] 0 [] [] [] E [] [].
Proof. split; [reflexivity|]. split; [exact ttS|reflexivity]. Qed.
Example nut_constructor_value_preserved g v A B x y : x ∈ A -> y ∈ B ->
 nested_generic_constructor g v [] 1 nut_actual [nut_constructor]
   (scons B (scons A (fun _ => ∅))) [x;y;y;B;A] (fun k bs => ⟨tag k;enc bs⟩) ⟨tag 0;enc [x;y]⟩.
Proof.
 intros hx hy. apply (fstS (nested_uniform_constructor_operator g v [] 1 nut_parameters nut_actual
   [nut_constructor] (scons B (scons A (fun _ => ∅))) [x;y;y;B;A] (fun k bs => ⟨tag k;enc bs⟩)
   ⟨tag 0;enc [x;y]⟩ nut_parameter_substitution)).
 exists 0, [x;y]. split; [exact (nut_source_fields_fit g v A B x y hx hy)|reflexivity].
Qed.
Example nut_all_parameters_generic g v A B x y : x ∈ A -> y ∈ B ->
 nested_generic_fits g v [] 0 nut_actual nut_fields nut_indices
   (scons B (scons A (fun _ => ∅))) [x;y] [x;y;y;B;A].
Proof. intros hx hy. split; [reflexivity|]. split; [split; [exact hx|split; [exact hy|exact ttS]]|reflexivity]. Qed.
Example nut_no_residual_parameters g v A B x y : x ∈ A -> y ∈ B ->
 nested_generic_fits g v [] 2 nut_actual nut_fields nut_indices
   (scons B (scons A (fun _ => ∅))) [x;y] [x;y;y;B;A].
Proof. intros hx hy. split; [reflexivity|]. split; [split; [exact hx|split; [exact hy|exact ttS]]|reflexivity]. Qed.
Example nut_existing_model_membership g v md body A B x y :
 genv_ok g -> md.(ind_params) = nut_parameters -> md.(ind_npars) = 2 ->
 body.(ind_ctors) = [nut_constructor] -> x ∈ A -> y ∈ B ->
 ctor_val body 0 [x;y] ∈ ind_sem g md body [] v ([A;B] ++ [x;y;y;B;A]).
Proof.
 intros good params count constructors hx hy.
 set (E := scons B (scons A (fun _ => ∅))).
 assert (substituted : context_subst (subst_instance [] md.(ind_params)) nut_actual (List.rev nut_actual)).
 { rw params. apply context_subst_assumption_context; [repeat constructor|reflexivity]. }
 assert (params_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params))) by (rw params; reflexivity).
 assert (fields_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args))).
 { intros [|k] cd found; rw constructors in found; cbn in found; [|destruct k; discriminate].
   inversion found; subst cd. rw params. reflexivity. }
 assert (indices_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices)).
 { intros [|k] cd found; rw constructors in found; cbn in found; [|destruct k; discriminate].
   inversion found; subst cd. rw params. repeat constructor. }
 change (ctor_val body 0 [x;y] ∈ ind_sem g md body [] v
   (map (interp g v E) nut_actual ++ [x;y;y;B;A])).
 apply (sndS (nested_uniform_container_membership g v [] 1 md body nut_actual E good substituted
   params_scoped fields_scoped indices_scoped [x;y;y;B;A] (ctor_val body 0 [x;y]) ltac:(rw count; reflexivity))).
 exists 0. rw constructors. exists [x;y]. split; [exact (nut_generic_fields_fit g v A B x y hx hy)|reflexivity].
Qed.
End ModelNestedUniformTelescopeTests.
