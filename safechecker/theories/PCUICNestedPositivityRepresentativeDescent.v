(* Distributed under the terms of the MIT license. *)
(** Structural calls preserve a typed representative, related to the restored
    source by lift erasure, and its context depth. Restorations adjust their
    omitted prefixes under binders; symbolic children themselves need no
    typing judgment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
 PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityRestorationAccessibility
 PCUICNestedPositivityRestorationStack PCUICNestedPositivitySourceAnnotations
 TemplateNestedPositivityNormalization TemplateNestedPositivityAbstractionReflection
 PCUICPositivityTypedReduction PCUICPositivitySkeleton PCUICPositivityReduce
 PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityRestorationReduction.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Descent.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ).
(** A source call is matched by a call of the restored source, whose child
    erases to the restored child (note 73). *)
Lemma nested_restored_source_descent_erasure marker owner
 (fresh:lookup_env Σ marker.(inductive_mind)=None) parameters Γ t Δ u
 (edge:nested_source_descent Σ(Δ,u)(Γ,t)) Γ':
 ∥∑ parameters' Δ' u',
 nested_source_descent Σ(Δ',u')(Γ',nested_restore_marker marker owner parameters t) *
 (lift_erasure(nested_restore_marker marker owner parameters' u)u' *
  (Nat.add #|Δ'| #|Γ|=Nat.add #|Δ| #|Γ'|))∥.
Proof.
 dependent destruction edge;cbn[nested_restore_marker];apply sq.
 - exists parameters,Γ',(nested_restore_marker marker owner parameters u). split;[apply nsd_product_domain|split;[apply lift_erasure_refl|lia]].
 - exists(map(lift 1 0)parameters),(vass na sa(nested_restore_marker marker owner parameters A)::Γ'),(nested_restore_marker marker owner(map(lift 1 0)parameters)u). split;[apply nsd_product_body|split;[apply lift_erasure_refl|cbn;lia]].
 - exists parameters,Γ',(nested_restore_marker marker owner parameters u). split;[apply nsd_lambda_domain|split;[apply lift_erasure_refl|lia]].
 - exists(map(lift 1 0)parameters),(vass na sa(nested_restore_marker marker owner parameters A)::Γ'),(nested_restore_marker marker owner(map(lift 1 0)parameters)u). split;[apply nsd_lambda_body|split;[apply lift_erasure_refl|cbn;lia]].
 - exists parameters,Γ',(nested_restore_marker marker owner parameters u).
   split;[|split;[apply lift_erasure_refl|lia]].
   destruct(eqb ind marker);apply nsd_argument;[apply in_or_app;right|];now apply in_map.
 - match goal with st:positivity_step _ _ _ _ |- _=>rename st into reduced end.
   destruct(nested_restoration_step_drop wfΣ marker owner parameters fresh Γ' _ _
     (positivity_step_context Σ _ Γ' _ _ reduced))as[actual[restored[_ same]]].
   exists parameters,Γ',actual. split;[exact(nsd_reduction _ _ _ _ restored)|split;[exact same|lia]].
 - exists parameters,Γ',(nested_restore_marker marker owner parameters u). split;[apply nsd_up|split;[apply lift_erasure_refl|lia]].
Qed.
Theorem nested_restorations_source_descent entries Γ source Δ child
 (edge:nested_source_descent Σ(Δ,child)(Γ,source))
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries):
 ∥∑ entries' Δ' child',
 All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries' *
 (nested_source_descent Σ(Δ',child')(Γ,nested_restore_markers entries source) *
  (lift_erasure(nested_restore_markers entries' child)child' * (#|Δ'|=#|Δ|)))∥.
Proof.
 induction fresh.
 - apply sq. exists [],Δ,child. split;[constructor|]. split;[exact edge|split;[apply lift_erasure_refl|reflexivity]].
 - destruct IHfresh as[[entries'[Δ'[child'[names[actual[aligned depth]]]]]]].
   destruct(nested_restored_source_descent_erasure x.(restoration_marker_head)x.(restoration_owner_head)p
      x.(restoration_omitted_parameters)_ _ _ _ actual Γ)
     as[[parameters'[Δ''[child''[restored[matched depths]]]]]].
   apply sq. exists({|restoration_marker_head:=x.(restoration_marker_head);
     restoration_owner_head:=x.(restoration_owner_head);restoration_omitted_parameters:=parameters'|}::entries'),Δ'',child''.
   split;[now constructor|]. split;[exact restored|]. split;[|lia].
   cbn[nested_restore_markers fold_right]. eapply lift_erasure_trans;[|exact matched].
   now apply nested_restore_marker_erasure.
Qed.
(** A call of a term is a call of any term it erases to, or a lift drop whose
    child still erases to that term. *)
Lemma nested_source_descent_erasure Γ t Δ u t'
 (edge:nested_source_descent Σ(Δ,u)(Γ,t))(related:lift_erasure t t') Γ':
 ∥(lift_erasure u t' * (Δ=Γ)) +
  ∑ Δ' u',nested_source_descent Σ(Δ',u')(Γ',t') * (lift_erasure u u' *
   (Nat.add #|Δ'| #|Γ|=Nat.add #|Δ| #|Γ'|))∥.
Proof.
 dependent destruction edge.
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   apply sq. right. exists Γ',A'. split;[apply nsd_product_domain|split;[exact hA|lia]].
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   apply sq. right. exists(vass na sA' A'::Γ'),B'. split;[apply nsd_product_body|split;[exact hB|cbn;lia]].
 - dependent destruction related. apply sq. right. exists Γ',A'.
   split;[apply nsd_lambda_domain|split;[exact related1|lia]].
 - destruct(lift_erasure_lambda_inv _ _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[b'[->hb]]]]]].
   apply sq. right. exists(vass na sA' A'::Γ'),b'. split;[apply nsd_lambda_body|split;[exact hb|cbn;lia]].
 - destruct(lift_erasure_ind_inv _ _ _ _ related)as[args'[->hargs]].
   destruct(nested_All2_In_member _ _ _ _ H hargs)as[[a'[member' ha]]].
   apply sq. right. exists Γ',a'. split;[exact(nsd_argument _ _ _ _ _ _ member')|split;[exact ha|lia]].
 - match goal with st:positivity_step _ _ _ _ |- _=>rename st into reduced end.
   destruct(nested_erasure_step_simulation_size Σ Γ Γ' _ _ _ reduced related)
     as[[_[same _]]|[next[[step ha] _]]].
   + apply sq. left. split;[exact same|reflexivity].
   + apply sq. right. exists Γ',next. split;[exact(nsd_reduction _ _ _ _ step)|split;[exact ha|lia]].
 - destruct(lift_erasure_up_inv _ _ _ _ related)as[aligned|[r[r'[A'[->hA]]]]].
   + apply sq. left. split;[exact aligned|reflexivity].
   + apply sq. right. exists Γ',A'. split;[apply nsd_up|split;[exact hA|lia]].
Qed.
Context(injectivity:Property1 Σ)(heads:DeclarativeNeutralInjectivity Σ)
 (hNorm:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).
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
    exact(positivity_step_typing wfΣ injectivity heads hNorm _ _ _ step _ typed).1 end.
 - apply sq. eexists. exact(PCUICConversionBoundary.inversion_tUp typed).1.
Qed.
(** The representative is a typed term to which the restored source erases;
    a lift drop of the restored source keeps the representative. *)
Theorem nested_representative_source_descent entries Γ source Δ child represented_context representative T
 (edge:nested_source_descent Σ(Δ,child)(Γ,source))
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (typed:typing Σ represented_context representative T)
 (same:lift_erasure(nested_restore_markers entries source)representative)
 (depth:#|represented_context|=#|Γ|):
 ∥∑ entries' Δ' child' U,
 All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries' *
 (typing Σ Δ' child' U *
  (lift_erasure(nested_restore_markers entries' child)child' * (#|Δ'|=#|Δ|)))∥.
Proof.
 destruct(nested_restorations_source_descent entries Γ source Δ child edge fresh)
   as[[entries'[restored_context[restored_child[names[smaller[aligned count]]]]]]].
 destruct(nested_source_descent_erasure _ _ _ _ _ smaller same represented_context)
   as[[[matched ->]|[Δ'[child'[actual[matched counts]]]]]].
 - apply sq. exists entries',represented_context,representative,T. split;[exact names|]. split;[exact typed|].
   split;[exact(lift_erasure_trans _ _ _ aligned matched)|lia].
 - destruct(nested_source_descent_typing _ _ _ _ _ actual typed)as[[U child_typed]].
   apply sq. exists entries',Δ',child',U. split;[exact names|]. split;[exact child_typed|].
   split;[exact(lift_erasure_trans _ _ _ aligned matched)|lia].
Qed.
End Descent.
