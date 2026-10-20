(* Distributed under the terms of the MIT license. *)
(** Structural coherence of erasure for already well-typed annotations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICCumulativitySpec
 PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound
 PCUICComputationalNormalSound PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation TemplateConversionReduction
 TemplateConversionSpine TemplateConversionBinders TemplateConversionSyntactic TemplateSyntaxEquality
 TemplateElaborationCompleteness PCUICConversionCongruence.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_flat_decomposition raw (flat : template_flat_application raw) :
 Ast.isApp (AstUtils.decompose_app raw).1 = false /\
 raw = Ast.mkApps (AstUtils.decompose_app raw).1 (AstUtils.decompose_app raw).2.
Proof.
 destruct raw; cbn [AstUtils.decompose_app template_flat_application fst snd] in *;
   try (split; reflexivity).
 destruct flat as [head nonempty]. split; [exact head|].
 destruct args; [contradiction|]. destruct raw; try reflexivity; discriminate head.
Qed.

Lemma template_flat_application_injective f g a b
 (left : template_flat_application f) (right : template_flat_application g)
 (same : Ast.mkApps f [a] = Ast.mkApps g [b]) : f = g /\ a = b.
Proof.
 destruct (template_flat_decomposition f left) as [headL shapeL].
 destruct (template_flat_decomposition g right) as [headR shapeR].
 destruct (AstUtils.decompose_app f) as [h xs] eqn:df.
 destruct (AstUtils.decompose_app g) as [k ys] eqn:dg.
 cbn [fst snd] in headL, headR, shapeL, shapeR.
 pose proof (f_equal AstUtils.decompose_app same) as decomposed.
 rw shapeL shapeR !AstUtils.mkApps_app in decomposed.
 rw (AstUtils.decompose_app_mkApps h (xs ++ [a]) ltac:(now rw headL))
   (AstUtils.decompose_app_mkApps k (ys ++ [b]) ltac:(now rw headR)) in decomposed.
 injection decomposed as heads args. apply app_inj_tail in args as [prefixes arguments].
 split; [now rw shapeL shapeR heads prefixes|exact arguments].
Qed.

Section Coherence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Lemma template_let_heterogeneous_conversion Γ na na' s s' value value' A A' body body' B B'
 (annots : eq_binder_annot na na')
 (domains : template_heterogeneous_conversion Σ Γ A A')
 (values : template_heterogeneous_conversion Σ Γ value value')
 (bodies : template_heterogeneous_conversion Σ (Γ ,, vdef na s value A) body body') :
 template_heterogeneous_conversion Σ Γ
   (tLetIn na s value A body B) (tLetIn na' s' value' A' body' B').
Proof.
 intros T U left right.
 destruct (inversion_tLetIn left) as [sB [declL [codL bodyL]]].
 destruct (inversion_tLetIn right) as [sB' [declR [codR bodyR]]].
 pose proof (domainL := judge_type_sorting declL).
 pose proof (domainR := judge_type_sorting declR).
 destruct (domains _ _ domainL domainR) as [types].
 destruct (values _ _ (unlift_TermTyp declL) (unlift_TermTyp declR)) as [definitions].
 pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
   (cumul_typing wfΣ _ Conv _ _ _ types).2 domainR).
 pose proof (commonBody := alpha_vdef_typ (wfΣ := wfΣ) annots sorts
   declL declR types definitions bodyR).
 destruct (bodies _ _ bodyL commonBody) as [convertedBody].
 pose proof (codomains := ComputationalSoundness.typing_types_comparison wfΣ
   (cumul_typing wfΣ _ Conv _ _ _ convertedBody).2 commonBody codL).
 apply sq. eapply conversion_retype; [exact wfΣ| |exact left].
 eapply cumul_LetIn; try eassumption.
 exact (typing_wf_sort wfΣ domainR).
Qed.
Lemma template_erasure_nonapplication_head t (ordinary : isApp t = false) :
 (AstUtils.decompose_app (trans t)).1 = template_origin_head t.
Proof.
 rw (template_origin_trans t ordinary).
 rw (AstUtils.decompose_app_mkApps (template_origin_head t) (map trans (template_origin_prefix t)) ltac:(now rw (template_origin_head_not_app t ordinary))).
 reflexivity.
Qed.


Lemma template_erasure_list_coherence xs ys Γ
 (ih : All (fun t => forall u Γ, trans t = trans u ->
   template_heterogeneous_conversion Σ Γ t u) xs)
 (same : map trans xs = map trans ys) :
 All2 (template_heterogeneous_conversion Σ Γ) xs ys.
Proof.
 induction ih in ys, same |- *; destruct ys; try discriminate same; constructor.
 - cbn in same. injection same as head tail. exact (p _ _ head).
 - cbn in same. injection same as head tail. exact (IHih _ tail).
Qed.

(** Erased typing caches are determined up to conversion by the two source
    typings. Recursive blocks reuse their existing guards; no reconstruction
    compatibility condition is needed. *)
Theorem template_erasure_structural_coherence t :
 forall u Γ, trans t = trans u -> template_heterogeneous_conversion Σ Γ t u.
Proof.
 induction t using term_forall_list_ind;
 intros other Γ erased T U left right;
 pose proof (supportedL := template_source_supported left);
 pose proof (supportedR := template_source_supported right);
 pose proof (appsL := template_source_application_origin wfΣ hInj left);
 pose proof (appsR := template_source_application_origin wfΣ hInj right);
 rw erased in appsL;
 lazymatch type of left with typing _ _ ?source _ =>
 assert (apps : isApp source = isApp other) by congruence;
 try (assert (heads : template_origin_head source = template_origin_head other)
   by (rw -(template_erasure_nonapplication_head source eq_refl)
          -(template_erasure_nonapplication_head other ltac:(symmetry; exact apps)); congruence))
 end;
 destruct other; cbn [isApp] in apps; try discriminate apps; try contradiction;
 try (cbn [template_origin_head trans] in heads; try discriminate heads).
 all: try solve [injection heads; intros; subst; apply sq; now apply cumul_Refl].
 - injection heads as names domains codomains. subst na.
   eapply (template_product_heterogeneous_conversion wfΣ hInj hNorm eq_refl
     (IHt1 _ _ domains) (IHt2 _ _ codomains)); eassumption.
 - injection heads as names domains bodies. subst na.
   eapply (template_lambda_heterogeneous_conversion wfΣ hInj hNorm eq_refl
     (IHt1 _ _ domains) (IHt3 _ _ bodies)); eassumption.
 - injection heads as names values domains bodies. subst na.
   eapply (template_let_heterogeneous_conversion _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl
     (IHt2 _ _ domains) (IHt1 _ _ values) (IHt3 _ _ bodies)); eassumption.
 - cbn [trans] in erased.
   destruct (template_flat_application_injective _ _ _ _
      (template_flat_trans t3) (template_flat_trans other3) erased) as [functions arguments].
   eapply (template_application_heterogeneous_conversion wfΣ hInj
     (a := mk_app_annot n sA sB t1 t2 t4)
     (b := mk_app_annot na sA0 sB0 other1 other2 other4)
     (IHt3 _ _ functions) (IHt4 _ _ arguments)); eassumption.
 - injection heads as inds instances. subst ind ui.
   pose proof (decomposed := f_equal AstUtils.decompose_app erased).
   cbn [trans] in decomposed.
   rw !AstUtils.decompose_app_mkApps in decomposed; try reflexivity.
   injection decomposed as arguments.
   exact (template_inductive_heterogeneous_conversion wfΣ
     (template_erasure_list_coherence _ _ Γ X arguments) _ _ left right).
 - injection heads as inds indices instances. subst ind n0 ui.
   pose proof (decomposed := f_equal AstUtils.decompose_app erased).
   cbn [trans] in decomposed.
   rw !AstUtils.decompose_app_mkApps in decomposed; try reflexivity.
   injection decomposed as arguments.
   exact (template_constructor_heterogeneous_conversion wfΣ
     (template_erasure_list_coherence _ _ Γ X arguments) _ _ left right).
 - injection heads as cases instances parameters contexts returns indices scrutinees branches.
   subst indn. destruct X as [parsIH [indsIH [contextIH returnIH]]].
   eapply (template_case_heterogeneous_conversion wfΣ hInj hNorm
     (IHt _ _ scrutinees) (fun Δ => returnIH _ Δ returns)); [|exact left|exact right].
   clear left right erased supportedL supportedR appsL appsR apps.
   induction X0 as [|br bs [branchContextIH bodyIH] tailIH ih] in brs, branches |- *;
     destruct brs; try discriminate branches; constructor.
   + cbn in branches. injection branches as names bodies tail.
     exact (fun Δ => bodyIH _ Δ bodies).
   + cbn in branches. injection branches as names bodies tail. exact (ih _ tail).
 - injection heads as projections scrutinees. subst p.
   exact (template_projection_heterogeneous_conversion wfΣ hInj
     (IHt _ _ scrutinees) _ _ left right).
 - injection heads as definitions selected. subst idx.
   eapply (template_recursive_heterogeneous_conversion wfΣ hInj hNorm false);
     [|exact left|exact right].
   clear left right erased supportedL supportedR appsL appsR apps.
   induction X as [|d ds [typeIH bodyIH] tailIH ih] in mfix, definitions |- *;
     destruct mfix; try discriminate definitions; constructor.
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     unfold template_recursive_components. split; [exact recursive|].
     split; [now rw names|]. split.
     * exact (typeIH _ _ types).
     * exact (fun Δ => bodyIH _ Δ bodies).
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     exact (ih _ tails).
 - injection heads as definitions selected. subst idx.
   eapply (template_recursive_heterogeneous_conversion wfΣ hInj hNorm true);
     [|exact left|exact right].
   clear left right erased supportedL supportedR appsL appsR apps.
   induction X as [|d ds [typeIH bodyIH] tailIH ih] in mfix, definitions |- *;
     destruct mfix; try discriminate definitions; constructor.
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     unfold template_recursive_components. split; [exact recursive|].
     split; [now rw names|]. split.
     * exact (typeIH _ _ types).
     * exact (fun Δ => bodyIH _ Δ bodies).
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     exact (ih _ tails).




Qed.
End Coherence.
