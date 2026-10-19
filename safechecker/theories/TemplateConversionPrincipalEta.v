(* Distributed under the terms of the MIT license. *)
(** Principal-reader evidence survives weakening and nonfix function eta.
    Inferred product annotations may differ from the product used by eta. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
 PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst PCUICGlobalEnv PCUICClosed PCUICOnFreeVars PCUICClosedTyp
 PCUICWeakeningTyp PCUICWfUniverses PCUICWeakeningEnvTyp PCUICAnnotatedProjection
 PCUICAlphaAdmissible PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound
 PCUICRenameConv PCUICNormalRenaming PCUICNormalCertificateRename PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionPrincipalReaderOrder
 TemplateConversionPrincipalSources TemplateConversionApplicationProgress
 TemplateConversionOriginPrefixes TemplateConversionTranslation TemplateConversionTwoContextsOrder
 TemplateConversion.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Transport.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_principal_red_rename Γ Δ g t u (renaming : nren (Σ := Σ) Γ Δ g)
 (red : C.whred Σ Γ t u) : C.whred Σ Δ (rename g t) (rename g u).
Proof. exact (certified_derivation_rename (wfΣ := wfΣ) red _ _ renaming). Qed.

Lemma template_principal_declaration_rename Γ Δ g f T
 (renaming : nren (Σ := Σ) Γ Δ g)
 (source : template_declared_head_type (Σ := Σ) Γ f T) :
 template_principal_source (Σ := Σ) Δ (rename g f) (rename g T).
Proof.
 destruct source as [i decl found|kn u decl declared].
 - destruct renaming as [[wfΔ compatible] rest].
   destruct (compatible i decl eq_refl found) as [decl' [found' [_ [types _]]]].
   assert (same : rename g (lift0 (S i) decl.(decl_type)) = lift0 (S (g i)) decl'.(decl_type)).
   { rw !lift0_rename -types rename_compose. apply rename_ext. intro x. reflexivity. }
   cbn [rename]. rw same. apply principal_declaration. now apply declared_head_rel.
 - assert (same : rename g decl.(cst_type)@[u] = decl.(cst_type)@[u]).
   { apply rename_closed. rw closedn_subst_instance. exact (declared_constant_closed_type (wfΣ := wfΣ) declared). }
   cbn [rename]. rw same. apply principal_declaration. now apply declared_head_const.
Qed.

Lemma template_principal_source_rename Γ t T
 (source : template_principal_source (Σ := Σ) Γ t T) :
 forall X, typing Σ Γ t X -> forall Δ g, nren (Σ := Σ) Γ Δ g ->
 template_principal_source (Σ := Σ) Δ (rename g t) (rename g T).
Proof.
 induction source; intros X typed Δ g renaming.
 - exact (template_principal_declaration_rename _ _ _ _ _ renaming t).
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   rw rename_subst10. cbn [rename]. eapply principal_application.
   + exact (IHsource _ function _ _ renaming).
   + exact (template_principal_red_rename _ _ _ _ _ renaming w).
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   rw rename_subst10. cbn [rename]. eapply principal_inferred_application.
   + now rw isFixApp_rename.
   + exact (IHsource _ function _ _ renaming).
   + exact (template_principal_red_rename _ _ _ _ _ renaming w).
 - destruct (annotated_projection_inversion typed)
     as [md' [id' [cd' [pd' [declared [consistent [scrutinee [count rest]]]]]]]].
   destruct (annotated_projection_unique (wfΣ := wfΣ) d declared) as [<- [<- [<- <-]]].
   match goal with read : #|args| = md.(ind_npars) |- _ =>
     rw (rename_proj_type g p md id cd pd c args v d read); cbn [rename];
     eapply principal_projection;
     [ exact (IHsource _ scrutinee _ _ renaming)
     | exact (template_principal_red_rename _ _ _ _ _ renaming w)
     | exact d
     | rw length_map; exact read ]
   end.
 - destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md' [id' [declared [returned [scrutinee [side branches]]]]]]].
   pose proof (same := declared_inductive_inj
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)).
   destruct same as [-> ->].
   rw (rename_case_result_type g ci md id p p.(pindices) c d (case_side_wf_predicate side)).
   cbn [rename]. now apply principal_case.
 - cbn [rename]. eapply principal_fix with
     (decl := map_def (rename g) (rename (shiftn #|ds| g)) decl).
   rw nth_error_map e. reflexivity.
 - cbn [rename]. eapply principal_cofix with
     (decl := map_def (rename g) (rename (shiftn #|ds| g)) decl).
   rw nth_error_map e. reflexivity.
Qed.
End Transport.

Section Eta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma template_principal_source_lift Γ Ξ t T X
 (source : template_principal_source (Σ := Σ) Γ t T)
 (typed : typing Σ Γ t X) (context : wf_local Σ (Γ ,,, Ξ)) :
 template_principal_source (Σ := Σ) (Γ ,,, Ξ) (lift0 #|Ξ| t) (lift0 #|Ξ| T).
Proof.
 rw !lift_rename.
 exact (template_principal_source_rename wfΣ _ _ _ source _ typed _ _ (nren_weaken context)).
Qed.

(** The product used by eta can be a different presentation of the inferred
    product. The existing neutral-application rule retains the argument at
    the inferred domain as well as at the cached one. *)
Lemma template_principal_function_eta Γ f T na sa sb A B
 (source : template_principal_source (Σ := Σ) Γ f T)
 (inferred : typing Σ Γ f T)
 (function : typing Σ Γ f (tProd na sa sb A B))
 (nonfix : C.isFixApp f = false) :
 {R : term & template_principal_source (Σ := Σ) (Γ ,, vass na sa A)
     (template_eta_source na sa sb A B f) R *
   typing Σ (Γ ,, vass na sa A) (template_eta_source na sa sb A B f) R}.
Proof.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) function) as [s sorted].
 destruct (inversion_tProd sorted) as [domain codomain].
 pose proof (context := typing_wf_local codomain).
 pose proof (lifted_source := template_principal_source_lift Γ [vass na sa A] f T _ source inferred context).
 pose proof (lifted_inferred := weakening Σ Γ [vass na sa A] _ _ wfΣ context inferred).
 pose proof (lifted_function := weakening Σ Γ [vass na sa A] _ _ wfΣ context function).
 destruct (template_principal_product_exposure wfΣ hNorm hInj (Γ ,, vass na sa A)
   (lift0 1 f) (lift0 1 T) na sa sb (lift0 1 A) (lift 1 1 B) lifted_inferred lifted_function)
   as [nb [sc [sd [D [E [exposed actual_function]]]]]].
 exists (subst0 [tRel 0] E). split.
 - unfold template_eta_source. eapply principal_inferred_application.
   + rw lift_rename isFixApp_rename. exact nonfix.
   + exact lifted_source.
   + exact exposed.
 - apply (TemplateConversionInferenceSoundness.template_application_retyping wfΣ hInj
     lifted_function
     (type_Rel Σ (Γ ,, vass na sa A) 0 (vass na sa A) context eq_refl) actual_function).
Qed.
(** Eta does not require a fresh normalization certificate for the inferred
    type. Its reader trace is selected from the retained eta-body certificate. *)
Corollary template_principal_function_eta_trace
 (declarations : Ast.Env.global_declarations)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) Γ f T na sa sb A B
 (source : template_principal_source (Σ := Σ) Γ f T)
 (inferred : typing Σ Γ f T)
 (function : typing Σ Γ f (tProd na sa sb A B))
 (nonfix : C.isFixApp f = false) :
 {R : term & typing Σ (Γ ,, vass na sa A)
     (template_eta_source na sa sb A B f) R *
   template_principal_reader_trace (Σ := Σ) (Γ ,, vass na sa A)
     (template_eta_source na sa sb A B f) R}.
Proof.
 destruct (template_principal_function_eta Γ f T na sa sb A B source inferred function nonfix)
   as [R [eta_source eta_typed]].
 exists R. split; [exact eta_typed|].
 exact (template_principal_source_trace wfΣ hNorm hInj (declarations := declarations) translated universes _ _ _ eta_source).
Qed.
End Eta.
