(* Distributed under the terms of the MIT license. *)
(** Structural calls preserve a typed representative and its context depth.
    Restorations adjust their omitted prefixes under binders; symbolic children
    themselves need no typing judgment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
 PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityRestorationAccessibility
 PCUICNestedPositivityRestorationStack PCUICNestedPositivitySourceAnnotations
 TemplateNestedPositivityNormalization TemplateNestedPositivityAbstractionReflection
 PCUICPositivityTypedReduction PCUICPositivitySkeleton.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Descent.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ).
Theorem nested_restorations_source_descent entries Γ source Δ child
 (edge:nested_source_descent Σ(Δ,child)(Γ,source))
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries):
 forall Γ',∥∑ entries' Δ' child',
 All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries' *
 (nested_source_descent Σ(Δ',child')(Γ',nested_restore_markers entries source) *
  ((annotation_skeleton child'=annotation_skeleton(nested_restore_markers entries' child)) *
   (Nat.add #|Δ'| #|Γ|=Nat.add #|Δ| #|Γ'|)))∥.
Proof.
 induction fresh;intro Γ'.
 - destruct(nested_source_descent_skeleton_depth Σ _ _ _ _ edge Γ' source eq_refl)
    as[Δ'[child'[actual[aligned depth]]]].
   apply sq. exists [],Δ',child'. split;[constructor|].
   split;[exact actual|]. split;[exact(eq_sym aligned)|exact depth].
 - destruct(IHfresh Γ')as[[entries'[Δ'[child'[names[actual[aligned depth]]]]]]].
   destruct(nested_restored_source_descent_depth wfΣ x.(restoration_marker_head)x.(restoration_owner_head)p
      _ _ _ _ actual x.(restoration_omitted_parameters)Γ')
     as[parameters'[Δ''[child''[restored[matched depths]]]]].
   apply sq. exists({|restoration_marker_head:=x.(restoration_marker_head);
     restoration_owner_head:=x.(restoration_owner_head);restoration_omitted_parameters:=parameters'|}::entries'),Δ'',child''.
   split;[now constructor|]. split;[exact restored|]. split.
   + etransitivity;[exact matched|]. apply nested_restore_marker_same_skeleton;[reflexivity|exact aligned].
   + lia.
Qed.
Context(injectivity:Property1 Σ)(heads:DeclarativeNeutralInjectivity Σ).
Lemma nested_source_descent_typing Γ source Δ child T
 (edge:nested_source_descent Σ(Δ,child)(Γ,source))
 (typed:typing Σ Γ source T):∥∑ U,typing Σ Δ child U∥.
Proof.
 dependent destruction edge.
 - apply sq. eexists. exact(unlift_TypUniv(annotated_prod_decl typed)).
 - apply sq. eexists. exact(inversion_Prod_codom typed).
 - destruct(nested_lambda_inputs typed)as[domain body]. apply sq. eexists. exact(unlift_TypUniv domain).
 - destruct(nested_lambda_inputs typed)as[domain body]. apply sq. eexists. exact body.
 - exact(All_In _ _ _ H(nested_inductive_arguments typed)).
 - apply sq. exists T. match goal with step:positivity_step _ _ _ _ |- _ =>
    exact(positivity_step_typing wfΣ injectivity heads _ _ _ step _ typed).1 end.
Qed.
Theorem nested_representative_source_descent entries Γ source Δ child represented_context representative T
 (edge:nested_source_descent Σ(Δ,child)(Γ,source))
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (typed:typing Σ represented_context representative T)
 (same:annotation_skeleton representative=annotation_skeleton(nested_restore_markers entries source))
 (depth:#|represented_context|=#|Γ|):
 ∥∑ entries' Δ' child' U,
 All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries' *
 (typing Σ Δ' child' U *
  ((annotation_skeleton child'=annotation_skeleton(nested_restore_markers entries' child)) *
   (#|Δ'|=#|Δ|)))∥.
Proof.
 destruct(nested_restorations_source_descent entries Γ source Δ child edge fresh represented_context)
   as[[entries'[restored_context[restored_child[names[smaller[aligned count]]]]]]].
 destruct(nested_source_descent_skeleton_depth Σ _ _ _ _ smaller represented_context representative(eq_sym same))
   as[Δ'[child'[actual[matched counts]]]].
 destruct(nested_source_descent_typing _ _ _ _ _ actual typed)as[[U child_typed]].
 apply sq. exists entries',Δ',child',U. split;[exact names|]. split;[exact child_typed|].
 split;[exact(eq_trans(eq_sym matched)aligned)|lia].
Qed.
End Descent.
