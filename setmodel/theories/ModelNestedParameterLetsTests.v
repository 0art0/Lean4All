(* Distributed under the terms of the MIT license. *)
(** A defined parameter and a defined field remain out of actual argument
    lists and constructor values; both still affect dependent result indices. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICContextSubst PCUICLiftSubst PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedUniformTelescope
 NestedParameterLetInstantiation ModelNestedParameterLets NestedMutualSyntaxTests.
From Stdlib Require Import ssreflect.
Definition npl_params : context :=
 [vdef nm_name Sort.type1 (tRel 0) (tSort Sort.type0);
  vass nm_name Sort.type1 (tSort Sort.type0)].
Definition npl_fields : context :=
 [vdef nm_name Sort.type0 (tRel 0) (tRel 1); vass nm_name Sort.type0 (tRel 0)].
Definition npl_indices := [tRel 0;tRel 1;tRel 2;tRel 3].
Definition npl_actual := [tRel 0].
Definition npl_substitution := [tRel 0;tRel 0].
Lemma npl_substituted u : context_subst (subst_instance u npl_params) npl_actual npl_substitution.
Proof.
 change (context_subst (subst_instance u npl_params) npl_actual
   (mk_ctx_subst (subst_instance u npl_params) npl_actual)).
 apply mk_ctx_subst_spec. reflexivity.
Qed.
Example npl_expanded_field_types : map decl_type (expand_lets_ctx npl_params npl_fields) = [tRel 1;tRel 0].
Proof. reflexivity. Qed.
Example npl_expanded_results : map (expand_lets_k npl_params 2) npl_indices = [tRel 0;tRel 1;tRel 2;tRel 2].
Proof. reflexivity. Qed.
Example npl_expanded_substitution_longer : #|npl_substitution| = 2 /\ #|npl_actual| = 1.
Proof. split; reflexivity. Qed.
Definition npl_constructor : constructor_body :=
 {| cstr_name := "with_alias"; cstr_args := npl_fields; cstr_indices := npl_indices; cstr_arity := 1;
    cstr_type := it_mkProd_or_LetIn (npl_fields ++ npl_params) Sort.type0
       (tInd (mkInd nm_target 0) [] (tRel 3 :: npl_indices)) |}.
Definition npl_mixed_params := vass nm_name Sort.type1 (tSort Sort.type0) :: npl_params.
Definition npl_mixed_actual := [tRel 1;tRel 0].
Example npl_mixed_substitution : mk_ctx_subst (subst_instance [] npl_mixed_params) npl_mixed_actual =
 [tRel 0;tRel 1;tRel 1].
Proof. reflexivity. Qed.
Module ModelNestedParameterLetsTests (Import Z : IZFU).
Include ModelNestedParameterLets.ModelNestedParameterLets Z.
Import L.
Set Default Goal Selector "!".
Example npl_generic_fit g v A x : x ∈ A ->
 nested_parameter_lets_fits g v [] 1 npl_params npl_actual npl_fields npl_indices
   (scons A (fun _ => ∅)) [x] [x;x;A;A].
Proof. intro hx. split; [reflexivity|]. split; [split; [exact hx|exact ttS]|reflexivity]. Qed.
Example npl_residual_fit g v A x : x ∈ A ->
 nested_parameter_lets_fits g v [] 0 npl_params npl_actual npl_fields npl_indices
   (scons A (fun _ => ∅)) [x] [x;x;A;A].
Proof. intro hx. split; [reflexivity|]. split; [split; [exact hx|exact ttS]|reflexivity]. Qed.
Example npl_source_fit g v A x : x ∈ A ->
 nested_bound_fits g v [] npl_fields npl_indices
   (tenv g v (List.rev (subst_instance [] npl_params)) (scons A (fun _ => ∅)) [A]) [x] [x;x;A;A].
Proof.
 intro hx. apply (sndS (nested_parameter_lets_source_fits g v [] 1 npl_params npl_actual npl_substitution
   npl_fields npl_indices (scons A (fun _ => ∅)) [x] [x;x;A;A] (npl_substituted []))).
 exact (npl_generic_fit g v A x hx).
Qed.
Example npl_alias_result_required g v A B x :
 nested_parameter_lets_fits g v [] 1 npl_params npl_actual npl_fields npl_indices
   (scons A (fun _ => ∅)) [x] [x;x;B;A] -> A ≡ B.
Proof. intros [_ [_ result]]. exact (fequal (fun values => nth 2 values ∅) result). Qed.
Example npl_existing_model g v md body A x :
 genv_ok g -> md.(ind_params) = npl_params -> md.(ind_npars) = 1 ->
 body.(ind_ctors) = [npl_constructor] -> x ∈ A ->
 ctor_val body 0 [x] ∈ ind_sem g md body [] v ([A] ++ [x;x;A;A]).
Proof.
 intros good params count constructors hx. set (E := scons A (fun _ => ∅)).
 assert (params_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params))) by (rw params; reflexivity).
 assert (fields_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args))).
 { intros [|k] cd found; rw constructors in found; cbn in found; [|destruct k; discriminate].
   inversion found; subst cd. rw params. reflexivity. }
 assert (indices_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices)).
 { intros [|k] cd found; rw constructors in found; cbn in found; [|destruct k; discriminate].
   inversion found; subst cd. rw params. repeat constructor. }
 change (ctor_val body 0 [x] ∈ ind_sem g md body [] v
   (map (interp g v E) npl_actual ++ [x;x;A;A])).
 apply (sndS (nested_parameter_lets_computed_membership g v [] 1 md body npl_actual E
   [x;x;A;A] (ctor_val body 0 [x]) good ltac:(rw params count; reflexivity)
   ltac:(rw count; reflexivity) params_scoped fields_scoped indices_scoped)).
 exists 0. rw constructors. exists [x]. split; [rw params; exact (npl_generic_fit g v A x hx)|reflexivity].
Qed.
Example npl_fixed_and_residual g v A B x : x ∈ B ->
 nested_parameter_lets_fits g v [] 1 npl_mixed_params npl_mixed_actual npl_fields
   [tRel 0;tRel 1;tRel 2;tRel 3;tRel 4] (scons B (scons A (fun _ => ∅))) [x] [x;x;B;A;A].
Proof. intro hx. split; [reflexivity|]. split; [split; [exact hx|exact ttS]|reflexivity]. Qed.
Example npl_mixed_source g v A B x : x ∈ B ->
 nested_bound_fits g v [] npl_fields [tRel 0;tRel 1;tRel 2;tRel 3;tRel 4]
   (tenv g v (List.rev (subst_instance [] npl_mixed_params))
     (scons B (scons A (fun _ => ∅))) [A;B]) [x] [x;x;B;A;A].
Proof.
 intro hx.
 assert (ready : context_subst (subst_instance [] npl_mixed_params) npl_mixed_actual
   (mk_ctx_subst (subst_instance [] npl_mixed_params) npl_mixed_actual)).
 { apply mk_ctx_subst_spec. reflexivity. }
 apply (sndS (nested_parameter_lets_source_fits g v [] 1 npl_mixed_params npl_mixed_actual
   (mk_ctx_subst (subst_instance [] npl_mixed_params) npl_mixed_actual) npl_fields
   [tRel 0;tRel 1;tRel 2;tRel 3;tRel 4] (scons B (scons A (fun _ => ∅))) [x] [x;x;B;A;A]
   ready)).
 exact (npl_fixed_and_residual g v A B x hx).
Qed.
End ModelNestedParameterLetsTests.
