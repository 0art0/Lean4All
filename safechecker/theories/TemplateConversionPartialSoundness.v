(* Distributed under the terms of the MIT license. *)
(** Soundness of every successful total shortcut on well-typed erasures. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
 PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionShortcutSoundness TemplateConversionShortcutStructure TemplateConversionErasureCoherence
 TemplateConversionSpine TemplateConversionSyntactic TemplateConversionBinders TemplateConversionReduction
 TemplateSyntaxEquality TemplateElaborationCompleteness TemplateConversionTwoContextsGlobalHeads.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Soundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_partial_product_global reverse Γ f na sa sb A B g
 (typed : typing Σ Γ f (tProd na sa sb A B)) (global : template_global_head g = true)
 (accepted : (if reverse then template_partial_shortcut g (trans f)
   else template_partial_shortcut (trans f) g) = true) : False.
Proof.
 destruct (template_partial_global_origin reverse (trans f) g global accepted)
   as [immediate|[reduced [step exposed]]].
 - rw (template_product_head_not_raw_global wfΣ hInj typed) in immediate. discriminate.
 - destruct (template_surface_step_sound wfΣ hInj typed step) as [v [erased converted]].
   rw -erased in exposed.
   rw (template_product_head_not_raw_global wfΣ hInj
     (cumul_typing wfΣ _ Conv _ _ _ converted).2) in exposed. discriminate.
Qed.

Lemma template_partial_application_global reverse Γ f args T g ys
 (not_app : isApp f = false) (nonempty : args <> [])
 (typed : typing Σ Γ (mkApps f args) T) (global : template_global_head g = true)
 (accepted : (if reverse then template_partial_structure (Ast.mkApps g ys) (trans (mkApps f args))
   else template_partial_structure (trans (mkApps f args)) (Ast.mkApps g ys)) = true) : False.
Proof.
 pose proof (no_prefix := template_application_spine_no_prefix wfΣ hInj nonempty typed).
 rw (template_trans_application_spine f args not_app no_prefix nonempty) in accepted.
 assert (raw_not_app : Ast.isApp g = false).
 { destruct g; try discriminate global; reflexivity. }
 destruct ys as [|y ys].
 { destruct reverse; destruct g; try discriminate global; discriminate accepted. }
 rw (template_nonempty_mkApps g (y :: ys) raw_not_app ltac:(discriminate)) in accepted.
 assert (heads : (if reverse then template_partial_shortcut g (trans f)
   else template_partial_shortcut (trans f) g) = true).
 { destruct reverse; exact (template_partial_structure_application _ _ _ _ accepted).1. }
 destruct args as [|a args]; [contradiction|].
 change (typing Σ Γ (mkApps (mkApp a f) args) T) in typed.
 destruct (template_mkApps_components_typed typed) as [[F head] tail].
 exact (template_partial_product_global reverse Γ f _ _ _ _ _ g
   (annotated_app_head head) global heads).
Qed.

Lemma template_partial_source_application_global reverse Γ t T g ys
 (app : isApp t = true) (typed : typing Σ Γ t T) (global : template_global_head g = true)
 (accepted : (if reverse then template_partial_structure (Ast.mkApps g ys) (trans t)
   else template_partial_structure (trans t) (Ast.mkApps g ys)) = true) : False.
Proof.
 destruct (decompose_app t) as [f args] eqn:decomposed.
 pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
 pose proof (rebuilt := decompose_app_inv decomposed).
 assert (nonempty : args <> []).
 { intro empty. rw rebuilt empty /= in app. rw app in not_app. discriminate. }
 rw rebuilt in typed, accepted.
 exact (template_partial_application_global reverse Γ f args T g ys not_app nonempty typed global accepted).
Qed.


Lemma template_partial_list_sound xs ys Γ
 (ih : All (fun t => forall u Γ, template_partial_shortcut (trans t) (trans u) = true ->
   template_heterogeneous_conversion Σ Γ t u) xs)
 (compared : All2 (fun x y => template_partial_shortcut x y = true) (map trans xs) (map trans ys)) :
 All2 (template_heterogeneous_conversion Σ Γ) xs ys.
Proof.
 apply All2_map_inv in compared.
 eapply All2_impl; [exact (All2_All_mix_left ih compared)|].
 intros x y [smaller accepted]. exact (smaller _ _ accepted).
Qed.

Theorem template_partial_shortcut_sound t :
 forall u Γ, template_partial_shortcut (trans t) (trans u) = true ->
 template_heterogeneous_conversion Σ Γ t u.
Proof.
 induction t using term_forall_list_ind; intros other Γ accepted T U left right;
 lazymatch type of accepted with template_partial_shortcut ?x ?y = true =>
 destruct (template_partial_probe x y) eqn:probe end.
 all: try solve [exact (template_partial_probe_sound wfΣ hInj hNorm _ _ _ probe _ _ left right)].
 all: pose proof (structural := template_partial_shortcut_structural _ _ probe accepted);
 pose proof (tags := template_partial_structure_tag _ _ structural);
 pose proof (supportedL := template_source_supported left);
 pose proof (supportedR := template_source_supported right);
 destruct other; try contradiction.
 all: cbn [trans] in tags;
 try rw (template_nonempty_mkApps_tag _ [_] ltac:(discriminate)) in tags;
 cbn [template_syntactic_tag] in tags; try discriminate tags.
 all: try solve [repeat match type of tags with
   | context [map trans ?args] => destruct args; cbn [Ast.mkApps map template_syntactic_tag] in tags
   end; discriminate tags].
 all: try solve [lazymatch type of accepted with
   | template_partial_shortcut (trans ?x) (trans ?y) = true =>
      destruct (template_split_global_spine_shortcut (template_origin_head x) (template_origin_head y)
        (map trans (template_origin_prefix x)) (map trans (template_origin_prefix y))
        eq_refl eq_refl accepted) as [impossible _]; discriminate impossible
   end].
 - cbn [trans template_partial_structure] in structural.
   apply ReflectEq.eqb_eq in structural. subst n0. apply sq. now apply cumul_Refl.
 - cbn [trans template_partial_structure] in structural.
   apply ReflectEq.eqb_eq in structural. subst u. apply sq. now apply cumul_Refl.
 - change (eqb n.(binder_relevance) na.(binder_relevance) &&
     template_partial_shortcut (trans t1) (trans other1) &&
     template_partial_shortcut (trans t2) (trans other2) = true) in structural.
   apply andb_true_iff in structural as [prefix bodies].
   apply andb_true_iff in prefix as [names domains]. apply ReflectEq.eqb_eq in names.
   exact (template_product_heterogeneous_conversion wfΣ hInj hNorm names
     (IHt1 _ _ domains) (IHt2 _ _ bodies) _ _ left right).
 - change (eqb n.(binder_relevance) na.(binder_relevance) &&
     template_partial_shortcut (trans t1) (trans other1) &&
     template_partial_shortcut (trans t3) (trans other3) = true) in structural.
   apply andb_true_iff in structural as [prefix bodies].
   apply andb_true_iff in prefix as [names domains]. apply ReflectEq.eqb_eq in names.
   exact (template_lambda_heterogeneous_conversion wfΣ hInj hNorm names
     (IHt1 _ _ domains) (IHt3 _ _ bodies) _ _ left right).
 - change (eqb n.(binder_relevance) na.(binder_relevance) &&
     template_partial_shortcut (trans t1) (trans other1) &&
     template_partial_shortcut (trans t2) (trans other2) &&
     template_partial_shortcut (trans t3) (trans other3) = true) in structural.
   apply andb_true_iff in structural as [prefix bodies].
   apply andb_true_iff in prefix as [prefix domains].
   apply andb_true_iff in prefix as [names values]. apply ReflectEq.eqb_eq in names.
   exact (template_let_heterogeneous_conversion wfΣ hInj hNorm _ _ _ _ _ _ _ _ _ _ _ _ _ names
     (IHt2 _ _ domains) (IHt1 _ _ values) (IHt3 _ _ bodies) _ _ left right).
 - destruct (template_partial_structure_last _ _ _ _
     (template_flat_trans t3) (template_flat_trans other3) structural) as [functions arguments].
   exact (template_application_heterogeneous_conversion wfΣ hInj
     (a := mk_app_annot n sA sB t1 t2 t4)
     (b := mk_app_annot na sA0 sB0 other1 other2 other4)
     (IHt3 _ _ functions) (IHt4 _ _ arguments) _ _ left right).
 - exfalso. exact (template_partial_source_application_global false Γ
     (tApp n sA sB t1 t2 t3 t4) T (Ast.tInd ind ui) (map trans args) eq_refl left eq_refl structural).
 - exfalso. exact (template_partial_source_application_global false Γ
     (tApp n sA sB t1 t2 t3 t4) T (Ast.tConstruct ind n0 ui) (map trans args) eq_refl left eq_refl structural).
 - change (eqb s k && eqb u ui = true) in structural.
   apply andb_true_iff in structural as [names instances].
   apply ReflectEq.eqb_eq in names. apply ReflectEq.eqb_eq in instances.
   subst k ui. apply sq. now apply cumul_Refl.
 - exfalso. exact (template_partial_source_application_global true Γ
     (tApp na sA sB other1 other2 other3 other4) U (Ast.tInd i u) (map trans args) eq_refl right eq_refl structural).
 - destruct (template_split_global_spine_shortcut (Ast.tInd i u) (Ast.tInd ind ui)
     (map trans args) (map trans args0) eq_refl eq_refl accepted) as [heads arguments].
   injection heads as inds instances. subst ind ui.
   exact (template_inductive_heterogeneous_conversion wfΣ
     (template_partial_list_sound _ _ Γ X arguments) _ _ left right).
 - exfalso. exact (template_partial_source_application_global true Γ
     (tApp na sA sB other1 other2 other3 other4) U (Ast.tConstruct i n u) (map trans args) eq_refl right eq_refl structural).
 - destruct (template_split_global_spine_shortcut (Ast.tConstruct i n u) (Ast.tConstruct ind n0 ui)
     (map trans args) (map trans args0) eq_refl eq_refl accepted) as [heads arguments].
   injection heads as inds indices instances. subst ind n0 ui.
   exact (template_constructor_heterogeneous_conversion wfΣ
     (template_partial_list_sound _ _ Γ X arguments) _ _ left right).
 - cbn [trans template_partial_structure] in structural.
   repeat rw andb_true_iff in structural.
   destruct structural as [[[[[[[cases parameters] instances] contexts] returns] indices] scrutinees] branches].
   apply (@ReflectEq.eqb_eq case_info Reflect.reflect_case_info) in cases. subst indn.
   destruct X as [parsIH [indsIH [contextIH returnIH]]].
   eapply (template_case_heterogeneous_conversion wfΣ hInj hNorm
     (IHt _ _ scrutinees) (fun Δ => returnIH _ Δ returns)); [|exact left|exact right].
   rw lazy_forallb2_forallb2 in branches.
   eapply All2_impl; [exact (All2_All_mix_left X0 (All2_map_inv (forallb2_All2 branches)))|].
   intros br br' [[branchContextIH bodyIH] checked].
   apply andb_true_iff in checked as [names bodies]. exact (fun Δ => bodyIH _ Δ bodies).
 - change (eqb s p && template_partial_shortcut (trans t) (trans other) = true) in structural.
   apply andb_true_iff in structural as [projections scrutinees].
   apply ReflectEq.eqb_eq in projections. subst p.
   exact (template_projection_heterogeneous_conversion wfΣ hInj
     (IHt _ _ scrutinees) _ _ left right).
 - cbn [trans template_partial_structure] in structural.
   apply andb_true_iff in structural as [selected definitions].
   apply ReflectEq.eqb_eq in selected. subst idx.
   eapply (template_recursive_heterogeneous_conversion wfΣ hInj hNorm false);
     [|exact left|exact right].
   rw lazy_forallb2_forallb2 in definitions.
   eapply All2_impl; [exact (All2_All_mix_left X (All2_map_inv (forallb2_All2 definitions)))|].
   intros d e [[typeIH bodyIH] checked].
   change (template_partial_shortcut (trans d.(dtype)) (trans e.(dtype)) &&
     template_partial_shortcut (trans d.(dbody)) (trans e.(dbody)) &&
     eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance) = true) in checked.
   repeat rw andb_true_iff in checked.
   destruct checked as [[[types bodies] recursive] names].
   apply ReflectEq.eqb_eq in recursive. apply ReflectEq.eqb_eq in names.
   unfold template_recursive_components. split; [exact recursive|].
   split; [exact names|]. split; [exact (typeIH _ _ types)|exact (fun Δ => bodyIH _ Δ bodies)].
 - cbn [trans template_partial_structure] in structural.
   apply andb_true_iff in structural as [selected definitions].
   apply ReflectEq.eqb_eq in selected. subst idx.
   eapply (template_recursive_heterogeneous_conversion wfΣ hInj hNorm true);
     [|exact left|exact right].
   rw lazy_forallb2_forallb2 in definitions.
   eapply All2_impl; [exact (All2_All_mix_left X (All2_map_inv (forallb2_All2 definitions)))|].
   intros d e [[typeIH bodyIH] checked].
   change (template_partial_shortcut (trans d.(dtype)) (trans e.(dtype)) &&
     template_partial_shortcut (trans d.(dbody)) (trans e.(dbody)) &&
     eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance) = true) in checked.
   repeat rw andb_true_iff in checked.
   destruct checked as [[[types bodies] recursive] names].
   apply ReflectEq.eqb_eq in recursive. apply ReflectEq.eqb_eq in names.
   unfold template_recursive_components. split; [exact recursive|].
   split; [exact names|]. split; [exact (typeIH _ _ types)|exact (fun Δ => bodyIH _ Δ bodies)].



Qed.
End Soundness.
