(* Distributed under the terms of the MIT license. *)
(** Change fresh output markers while retaining the original source, context,
    and comparison evidence. Only the output skeleton is permuted. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotationSkeleton.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton
 PCUICNestedPositivityRenaming PCUICNestedPositivityAbsenceReduction
 TemplateNestedPositivityAbstractionReflection.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Markers.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (left right:kername)
 (left_missing:lookup_env Σ left=None)(right_missing:lookup_env Σ right=None)
 (cmp:global_env_ext->context->conv_pb->term->term->term->Type).
Let f:=nested_swap_name left right.
Lemma comparison_fresh_arguments_skeleton args:
 forallb(no_ind_occ left)args -> forallb(no_ind_occ right)args ->
 map annotation_skeleton(map(nested_map_names f)args)=map annotation_skeleton args.
Proof.
 induction args as [|a args ih]; cbn; [reflexivity|].
 move=> /andP[al ar] /andP[bl br]. rw (ih ar br).
 f_equal. exact(nested_swap_fresh_skeleton left right a al bl).
Qed.
Theorem comparison_abstraction_swap owner marker u nrec:
 forall parameters Γ source output,
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source output ->
 no_ind_occ left source -> no_ind_occ right source ->
 ∑ output', comparison_abstract_nested_constructor cmp Σ owner (nested_map_inductive f marker)
   u nrec parameters Γ source output' *
   same_computational_annotations(nested_map_names f output)output'.
Proof.
 fix transport 5. intros parameters Γ source output checked al bl.
 destruct checked as [parameters Γ t absent|
  parameters Γ args nonproof uniform absent|
  parameters Γ ind v args outputs nonproof foreign children|
  parameters Γ na sa sb A B A' B' nonproof domain body|
  parameters Γ na sa sb A B b A' b' nonproof domain body|
  parameters Γ t next output nonproof reduced rest].
 - exists t. split; [now apply canc_closed|exact(nested_swap_fresh_skeleton left right t al bl)].
 - cbn in al,bl. move/andP:al=>[head_left args_left]. move/andP:bl=>[head_right args_right].
   exists(tInd(nested_map_inductive f marker)u(skipn nrec args)). split.
   + apply canc_recursive; assumption.
   + unfold same_computational_annotations; cbn. f_equal.
     apply comparison_fresh_arguments_skeleton; now apply forallb_skipn.
 - cbn in al,bl. move/andP:al=>[head_left args_left]. move/andP:bl=>[head_right args_right].
   assert(head_fixed:nested_map_inductive f ind=ind).
   { destruct ind as [name index]. unfold nested_map_inductive; cbn in *. f_equal.
     apply nested_swap_name_fixed; intro equal; subst name;
       first [rw eqb_refl in head_left; discriminate | rw eqb_refl in head_right; discriminate]. }
   assert(mapped:∑ results,All2(comparison_abstract_nested_constructor cmp Σ owner (nested_map_inductive f marker)
      u nrec parameters Γ)args results *
      (map annotation_skeleton(map(nested_map_names f)outputs)=map annotation_skeleton results)).
   { clear nonproof. revert args outputs children args_left args_right. fix fields 3.
     intros args outputs children. destruct children as [|a b args outputs one rest]; cbn.
     - intros _ _. exists []; split; constructor.
     - move=> /andP[a_left rest_left] /andP[a_right rest_right].
       destruct(transport _ _ _ _ one a_left a_right)as [b' [one' same]].
       destruct(fields _ _ rest rest_left rest_right)as [outputs' [rest' aligned]].
       exists(b'::outputs');split;[now constructor|cbn;now rw same aligned]. }
   destruct mapped as [results [children' same]]. exists(tInd ind v results). split.
   + apply canc_inductive; assumption.
   + unfold same_computational_annotations;cbn. now rw head_fixed same.
 - cbn in al,bl. move/andP:al=>[a_left b_left]. move/andP:bl=>[a_right b_right].
   destruct(transport _ _ _ _ domain a_left a_right)as [a' [da sa']].
   destruct(transport _ _ _ _ body b_left b_right)as [b1 [db sb']].
   exists(tProd na sa sb a' b1);split;[apply canc_product;assumption|].
   unfold same_computational_annotations;cbn. now rw sa' sb'.
 - cbn in al,bl. move/andP:al=>[a_left b_left]. move/andP:bl=>[a_right b_right].
   destruct(transport _ _ _ _ domain a_left a_right)as [a' [da sa']].
   destruct(transport _ _ _ _ body b_left b_right)as [b1 [db sb']].
   exists(tLambda na sa sb a' B b1);split;[apply canc_lambda;assumption|].
   unfold same_computational_annotations;cbn. now rw sa' sb'.
 - destruct(transport _ _ _ _ rest
     (nested_no_ind_occ_reduction wfΣ left left_missing _ _ _ reduced al)
     (nested_no_ind_occ_reduction wfΣ right right_missing _ _ _ reduced bl))as [out [next' same]].
   exists out. split;[eapply canc_reduction; eassumption|exact same].
Qed.
End Markers.
