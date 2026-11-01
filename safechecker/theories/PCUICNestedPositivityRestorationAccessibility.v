(* Distributed under the terms of the MIT license. *)
(** A normalized restoration supplies hereditary source accessibility for its
    symbolic input. Each computational child is reflected into the restored
    source, with lifted omitted parameters under binders; every selected step
    is simulated up to its computational skeleton. This is a PCUIC source
    theorem and does not establish accessibility of repeated container openings. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityMarkerRestoration
 PCUICNestedPositivityRestorationReduction PCUICNestedPositivitySourceAnnotations
 PCUICPositivitySkeleton PCUICPositivityReduce TemplateNestedPositivityNormalization.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Lemma nested_restored_source_descent_depth Γ source Δ child
 (edge:nested_source_descent Σ(Δ,child)(Γ,source)):
 forall parameters Γ',exists parameters' Δ' child',
 nested_source_descent Σ(Δ',child')(Γ',nested_restore_marker marker owner parameters source) /\
 annotation_skeleton child'=annotation_skeleton(nested_restore_marker marker owner parameters' child) /\
 Nat.add #|Δ'| #|Γ|=Nat.add #|Δ| #|Γ'|.
Proof.
 dependent destruction edge;intros parameters Γ';cbn[nested_restore_marker].
 - do 3 eexists. split;[apply nsd_product_domain|split;[reflexivity|cbn;lia]].
 - do 3 eexists. split;[apply nsd_product_body|split;[reflexivity|cbn;lia]].
 - do 3 eexists. split;[apply nsd_lambda_domain|split;[reflexivity|cbn;lia]].
 - do 3 eexists. split;[apply nsd_lambda_body|split;[reflexivity|cbn;lia]].
 - exists parameters,Γ',(nested_restore_marker marker owner parameters child).
   destruct(eqb_spec ind marker);split;try solve[split;[reflexivity|cbn;lia]];apply nsd_argument.
   + apply in_or_app;right. now apply in_map.
   + now apply in_map.
 - match goal with step:positivity_step _ _ _ _ |- _ =>
    destruct(nested_restoration_step wfΣ marker owner parameters fresh _ _ _ step)
      as[actual[restored same]] end.
   exists parameters,Γ',actual. split;[|split;[exact same|cbn;lia]]. apply nsd_reduction.
   now eapply positivity_step_context.
Qed.
Lemma nested_restored_source_descent Γ source Δ child
 (edge:nested_source_descent Σ(Δ,child)(Γ,source)):
 forall parameters Γ',exists parameters' Δ' child',
 nested_source_descent Σ(Δ',child')(Γ',nested_restore_marker marker owner parameters source) /\
 annotation_skeleton child'=annotation_skeleton(nested_restore_marker marker owner parameters' child).
Proof.
 intros parameters Γ'.
 destruct(nested_restored_source_descent_depth _ _ _ _ edge parameters Γ')
   as[parameters'[Δ'[child'[step[aligned depth]]]]]. eauto.
Qed.
Theorem nested_restoration_accessibility Γ source parameters
 (normal:Acc(nested_source_descent Σ)(Γ,nested_restore_marker marker owner parameters source)):
 Acc(nested_source_descent Σ)(Γ,source).
Proof.
 remember(Γ,nested_restore_marker marker owner parameters source)as state eqn:erased in normal.
 assert(reflect:forall state,Acc(nested_source_descent Σ)state ->
   forall parameters Γ source,annotation_skeleton(snd state)=
      annotation_skeleton(nested_restore_marker marker owner parameters source) ->
      Acc(nested_source_descent Σ)(Γ,source)).
 { intros start accessible. induction accessible as[[base original] children ih].
   intros prefix context source' same. cbn in same. constructor. intros[Δ child]edge.
   destruct(nested_restored_source_descent _ _ _ _ edge prefix base)
     as[prefix'[Δ'[child'[restored aligned]]]].
   destruct(nested_source_descent_skeleton Σ _ _ _ _ restored base original(eq_sym same))
     as[Δ0[child0[actual matched]]].
   eapply(ih (Δ0,child0) actual prefix' Δ child).
   exact(eq_trans(eq_sym matched)aligned). }
 subst state. eapply reflect;[exact normal|reflexivity].
Qed.
End Reflection.

(** Older restorations surround newer ones: omitted parameters of a newly
    introduced marker may themselves contain older markers. *)
Record nested_restoration_entry := {
 restoration_marker_head : inductive;
 restoration_owner_head : inductive;
 restoration_omitted_parameters : list term
}.
Definition nested_restore_markers (entries:list nested_restoration_entry) source :=
 fold_right(fun entry term=>nested_restore_marker entry.(restoration_marker_head)
   entry.(restoration_owner_head)entry.(restoration_omitted_parameters)term)source entries.
Theorem nested_restorations_accessibility {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)entries Γ source
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (normal:Acc(nested_source_descent Σ)(Γ,nested_restore_markers entries source)):
 Acc(nested_source_descent Σ)(Γ,source).
Proof.
 induction fresh;[exact normal|]. apply IHfresh.
 eapply nested_restoration_accessibility with
  (marker:=x.(restoration_marker_head))(owner:=x.(restoration_owner_head))
  (parameters:=x.(restoration_omitted_parameters));eassumption.
Qed.
