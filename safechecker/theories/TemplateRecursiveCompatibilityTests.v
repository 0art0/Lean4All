(* Distributed under the terms of the MIT license. *)
(** Erasure agreement alone cannot transport recursive-block well-formedness. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  TemplateFixpointCompleteness PCUICPositivitySkeleton PCUICRecursiveSkeleton.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Saturation.
Context (na : aname) (ind : inductive) (u : Instance.t) (argument body : term).

Definition saturated_cofix_definition : def sort term :=
  {| dname := na; dtype := tInd ind u [argument]; dbody := body;
     rarg := 0; dsort := Sort.type0 |}.
Definition application_cofix_definition : def sort term :=
  {| dname := na;
     dtype := tApp na Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
       (tInd ind u []) argument;
     dbody := body; rarg := 0; dsort := Sort.type0 |}.

Example cofix_definitions_have_identical_readback :
  translate_definition saturated_cofix_definition =
  translate_definition application_cofix_definition.
Proof. reflexivity. Qed.

Example saturated_cofix_result_is_recognized :
  check_one_cofix saturated_cofix_definition = Some ind.(inductive_mind).
Proof. unfold check_one_cofix, saturated_cofix_definition. cbn. destruct ind; reflexivity. Qed.

Example application_cofix_result_is_not_recognized :
  check_one_cofix application_cofix_definition = None.
Proof. reflexivity. Qed.

Example application_cofix_block_is_rejected Σ :
  wf_cofixpoint Σ [application_cofix_definition] = false.
Proof. reflexivity. Qed.

Example identical_readback_does_not_imply_identical_skeleton :
  skeleton_def saturated_cofix_definition <>
  skeleton_def application_cofix_definition.
Proof. discriminate. Qed.

Example saturated_cofix_block_is_recognized Σ
    (allowed : check_recursivity_kind (lookup_env Σ) ind.(inductive_mind) CoFinite) :
  wf_cofixpoint Σ [saturated_cofix_definition].
Proof.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  cbn [map]. rw saturated_cofix_result_is_recognized.
  exact allowed.
Qed.

(** The current compatibility premise would force the abstract guard to reject
    every such source block, even when its syntactic cofix check succeeds.
    No guard-acceptance axiom is assumed here. *)
Theorem recursive_compatibility_excludes_saturated_cofix {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext}
    (compatible : annotation_recursive_compatibility (Σ := Σ))
    (wellformed : wf_cofixpoint Σ [saturated_cofix_definition]) :
  ~ guard CoFix Σ [] [saturated_cofix_definition].
Proof.
  intros guarded.
  assert (source_readback : All2 definition_readback
      (map translate_definition [saturated_cofix_definition])
      (map translate_definition [saturated_cofix_definition])).
  { constructor; [|constructor]. repeat split; try reflexivity; constructor. }
  assert (target_readback : All2 definition_readback
      (map translate_definition [saturated_cofix_definition])
      (map translate_definition [application_cofix_definition])).
  { change (All2 definition_readback
      (map translate_definition [saturated_cofix_definition])
      (map translate_definition [saturated_cofix_definition])). exact source_readback. }
  destruct (compatible CoFix [] [] _ _ _ (All2_fold_nil _) source_readback
    target_readback guarded wellformed) as [unused impossible].
  discriminate impossible.
Qed.
End Saturation.
