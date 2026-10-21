(* Distributed under the terms of the MIT license. *)
(** Guard transport across arity environments with matching computational
    fields. These results use the guard implementation's explicit contract. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardCondition.
From MetaRocq.SafeChecker Require Import PCUICGuardAnnotationInterface
  PCUICRecursiveSkeleton PCUICPositivitySkeleton PCUICPositivityAnnotations
  TemplateArityTransport TemplateIndCheck PCUICTelescopeType.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma recursive_skeleton_context_fields Γ Γ'
    (fields : same_annotation_fields Γ Γ') :
  recursive_skeleton_context Γ = recursive_skeleton_context Γ'.
Proof.
  induction fields as [|d d' Γ Γ' [names [values types]] tail ih];
    unfold recursive_skeleton_context, map_context_su in *; cbn; [reflexivity|].
  rw ih. f_equal.
  destruct d as [na value ty s], d' as [na' value' ty' s'].
  cbn in names, values, types |- *.
  unfold same_computational_annotations in types.
  unfold map_decl_su. cbn. now rw names values types.
Qed.

Lemma guard_arity_body_skeleton params params' indices indices' s name kelim r
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields indices indices') :
  guard_inductive_skeleton (arities_body (arity_body params indices s name kelim r)) =
  guard_inductive_skeleton (arities_body (arity_body params' indices' s name kelim r)).
Proof.
  assert (types : same_computational_annotations
    (ind_arity params indices s) (ind_arity params' indices' s)).
  { unfold ind_arity. apply same_annotation_telescope; [exact parameters|].
    apply same_annotation_telescope; [exact arguments|reflexivity]. }
  unfold guard_inductive_skeleton, arities_body, arity_body; cbn.
  pose proof (same_context := recursive_skeleton_context_fields _ _ arguments).
  unfold recursive_skeleton_context, map_context_su in same_context.
  rw same_context.
  unfold same_computational_annotations in types. now rw types.
Qed.

Lemma guard_arities_annotation_transport {cf : checker_flags}
    (laws : @GuardAnnotationInvariant cf) (Σ : global_env_ext) kn source target
    (same : guard_block_skeleton (arities_decl source) =
      guard_block_skeleton (arities_decl target)) :
  forall kind Γ ds, guard kind (arities_env Σ kn source) Γ ds ->
    guard kind (arities_env Σ kn target) Γ ds.
Proof.
  intros kind Γ ds guarded.
  eapply guard_environment_annotation_invariant; [|exact guarded].
  unfold guard_annotation_lookup_agreement. intros name decl found.
  unfold arities_env, add_global_decl, lookup_env in found |- *.
  cbn in found |- *.
  destruct (eq_kername name kn).
  - injection found as <-. eexists. split; [reflexivity|]. cbn. now rw same.
  - exists decl. split; [exact found|reflexivity].
Qed.

Lemma recovered_singleton_arity_guard_compatibility {cf : checker_flags}
    (laws : @GuardAnnotationInvariant cf) {Σ : global_env_ext} kn raw
    (ar : checked_arities (Σ := Σ) kn raw) source body
    (one_body : source.(ind_bodies) = [body])
    (canonical : body.(ind_type) = ind_arity source.(ind_params) body.(ind_indices) body.(ind_sort))
    (parameters : same_annotation_fields source.(ind_params) ar.(ar_params))
    (indices : same_annotation_fields body.(ind_indices) ar.(ar_shape).(cb_indices))
    (sorts : body.(ind_sort) = ar.(ar_body).(Ast.Env.ind_sort))
    (finite : raw.(Ast.Env.ind_finite) = source.(ind_finite))
    (npars : raw.(Ast.Env.ind_npars) = source.(ind_npars))
    (universes : raw.(Ast.Env.ind_universes) = source.(ind_universes))
    (variance : raw.(Ast.Env.ind_variance) = source.(ind_variance))
    (name : ar.(ar_body).(Ast.Env.ind_name) = body.(ind_name))
    (relevance : ar.(ar_body).(Ast.Env.ind_relevance) = body.(ind_relevance)) :
  arity_guard_compatibility source ar.
Proof.
  assert (bodies : guard_inductive_skeleton (arities_body body) =
    guard_inductive_skeleton (arities_body
      (arity_body ar.(ar_params) ar.(ar_shape).(cb_indices)
        ar.(ar_body).(Ast.Env.ind_sort) ar.(ar_body).(Ast.Env.ind_name)
        ar.(ar_body).(Ast.Env.ind_kelim) ar.(ar_body).(Ast.Env.ind_relevance)))).
  { transitivity (guard_inductive_skeleton (arities_body
      (arity_body source.(ind_params) body.(ind_indices) body.(ind_sort)
        body.(ind_name) ar.(ar_body).(Ast.Env.ind_kelim) body.(ind_relevance)))).
    - unfold guard_inductive_skeleton, arities_body, arity_body; cbn.
      now rw canonical.
    - rw -sorts name relevance.
      exact (guard_arity_body_skeleton _ _ _ _ _ _ _ _ parameters indices). }
  unfold arity_guard_compatibility, recovered_arities_environment.
  apply (guard_arities_annotation_transport laws Σ kn source (recovered_arities_block ar)).
  pose proof (params_same := recursive_skeleton_context_fields _ _ parameters).
  unfold guard_block_skeleton, arities_decl, recovered_arities_block, arities_block.
  cbn -[recursive_skeleton_context guard_inductive_skeleton arity_body].
  rw one_body. cbn -[recursive_skeleton_context guard_inductive_skeleton arity_body].
  now rw finite npars universes variance params_same bodies.
Qed.
