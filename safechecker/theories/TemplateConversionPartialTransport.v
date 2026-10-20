(* Distributed under the terms of the MIT license. *)
(** Retained head certificates preserve their size under renaming.
    Primitive reduction traces also replay directly in the partial checker.
    Declaration queries move from their prefix to the runtime context. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst PCUICCases PCUICClosed PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalRenaming
 PCUICNormalCertificateRename PCUICRenameConv.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionContexts TemplateConversionHeadReduction TemplateConversionPartial
 TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialSimulation
 TemplateConversionPartialInference TemplateConversionPartialPrefixes TemplateConversionRank
 TemplateSyntaxEquality TemplateConversionCertificateRenameSize PartialFixpointGraph.
From MetaRocq.SafeChecker Require Import TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module C := TypingCertificates.

Section HeadCertificates.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Retained head evidence is replayed by the kernel's renaming construction.
    Its size is unchanged, including guards and forced recursive arguments. *)
Definition template_head_task_rename Γ Δ f
 (renaming : nren (Σ := Σ) Γ Δ f) t (head : template_head_task (Σ := Σ) Γ t) :
 template_head_task (Σ := Σ) Δ (rename f t) :=
 {| head_task_end := rename f head.(head_task_end);
    head_task_red := @certified_derivation_rename cf Σ wfΣ _ head.(head_task_red) Δ f renaming;
    head_task_stop := @certified_derivation_rename cf Σ wfΣ _ head.(head_task_stop) Δ f renaming |}.

Lemma template_head_task_rename_size Γ Δ f renaming t head :
 template_head_task_size (template_head_task_rename Γ Δ f renaming t head) =
 template_head_task_size head.
Proof.
 unfold template_head_task_rename, template_head_task_size. cbn [head_task_red head_task_stop].
 rw (certified_derivation_rename_size _ head.(head_task_red) Δ f renaming).
 rw (certified_derivation_rename_size _ head.(head_task_stop) Δ f renaming).
 reflexivity.
Qed.
End HeadCertificates.

Section Renaming.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_head_contraction_rename Γ Δ f (renaming : nren (Σ := Σ) Γ Δ f)
 t u (step : template_head_contraction Σ Γ t u) :
 template_head_contraction Σ Δ (rename f t) (rename f u).
Proof.
 destruct step.
 - cbn [rename].
   destruct renaming as [[wfΔ preserves] [injective [assumptions sorts]]].
   destruct (preserves i d eq_refl e) as [d' [found [_ [_ bodies]]]].
   rw e0 in bodies. cbn in bodies.
   destruct d'.(decl_body) as [body'|] eqn:defined; cbn in bodies; [|discriminate bodies].
   injection bodies as bodies.
   replace (rename f (lift (S i) 0 body)) with (lift (S (f i)) 0 body').
   + exact (template_head_local Σ Δ (f i) d' body' found defined).
   + rw !lift0_rename -bodies rename_compose. apply rename_ext. intro x. reflexivity.
 - cbn [rename]. rw (rename_closed f (subst_instance inst body)).
   + rw closedn_subst_instance.
     exact (declared_constant_closed_body Σ kn cb body wfΣ d e).
   + econstructor; eassumption.
 - cbn [rename]. rw rename_subst10. constructor.
 - cbn [rename]. rw rename_subst10. constructor.
 - cbn [rename]. rw !rename_mkApps. cbn [rename].
   econstructor. now apply rename_unfold_cofix.
 - cbn [rename]. econstructor. now rw nth_error_map e.
Qed.

Lemma template_head_contractions_rename Γ Δ f (renaming : nren (Σ := Σ) Γ Δ f)
 t u (trace : template_head_contractions Σ Γ t u) :
 template_head_contractions Σ Δ (rename f t) (rename f u).
Proof.
 induction trace.
 - constructor.
 - econstructor; [exact (template_head_contraction_rename _ _ _ renaming _ _ t0)|exact IHtrace].
Qed.
End Renaming.


(** Extraction reads the retained reduction. It recognizes primitive
    contractions; iota, fixpoint inspection and congruence remain outside this
    fragment. This operation is used only in proofs. *)
Definition template_primitive_red_result {cf : checker_flags} {Σ : global_env_ext}
 (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_red Γ t u => option (template_head_contractions Σ Γ t u)
 | _ => unit
 end.

Definition template_primitive_red_extract {cf : checker_flags} {Σ : global_env_ext}
 j (cert : C.certified_derivation Σ j) : template_primitive_red_result (Σ := Σ) j.
Proof.
 induction cert; cbn [template_primitive_red_result] in *; try exact tt.
 - exact (Some (template_head_done Σ Γ t)).
 - destruct (template_primitive_step cert1) as [step|]; [|exact None].
   destruct IHcert2 as [trace|]; [|exact None].
   exact (Some (template_head_next Σ Γ t u v step trace)).
Defined.

Section Execution.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Theorem template_partial_contractions_rename_prefix Γ Δ f
 (renaming : nren (Σ := Σ) Γ Δ f) t u
 (trace : template_head_contractions Σ Γ t u) :
 template_partial_prefix declarations universes (trans_local Δ) (trans (rename f t)) (trans (rename f u)).
Proof.
 apply (template_partial_contractions_prefix wfΣ translated universes (model := template_partial_local_model declarations universes)).
 exact (template_head_contractions_rename wfΣ _ _ _ renaming _ _ trace).
Qed.

Theorem template_partial_product_rename Γ Δ f
 (renaming : nren (Σ := Σ) Γ Δ f) T na sa sb A B
 (trace : template_head_contractions Σ Γ T (tProd na sa sb A B)) :
 graph body (request_whnf (trans_local Δ) (trans (rename f T)))
   (Some (trans (rename f (tProd na sa sb A B)))).
Proof.
 apply (template_partial_contractions_rename_prefix Γ Δ f renaming _ _ trace).
 apply template_partial_whnf_leaf. exact I.
Qed.
End Execution.

Section Lookup.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Lemma template_declaration_prefix_renaming Γ (wfΓ : wf_local Σ Γ) i decl
 (selected : nth_error Γ i = Some decl) :
 nren (Σ := Σ) (skipn (S i) Γ) Γ (lift_renaming (S i) 0).
Proof.
 assert (inside : S i <= #|Γ|).
 { apply nth_error_Some_length in selected. lia. }
 assert (extended : wf_local Σ (skipn (S i) Γ ,,, firstn (S i) Γ)).
 { now rw /app_context firstn_skipn. }
 pose proof (weakened := nren_weaken extended).
 assert (length : #|firstn (S i) Γ| = S i).
 { rw length_firstn. now apply Nat.min_l. }
 rw /app_context firstn_skipn length in weakened. exact weakened.
Qed.

(** This is the query made after inferring a variable's type. Its result is
    the lifted product, including the shift beneath its binder. The trace is
    replayed in the runtime context rather than replaced by a fresh one. *)
Theorem template_partial_declared_product_exposure Γ (wfΓ : wf_local Σ Γ) i decl
 (selected : nth_error Γ i = Some decl) na sa sb A B
 (trace : template_head_contractions Σ (skipn (S i) Γ) decl.(decl_type) (tProd na sa sb A B)) :
 graph body (request_whnf (trans_local Γ) (trans (lift (S i) 0 decl.(decl_type))))
   (Some (trans (tProd na sa sb (lift (S i) 0 A) (lift (S i) 1 B)))).
Proof.
 pose proof (exposed := template_partial_product_rename wfΣ translated universes _ _ _
   (template_declaration_prefix_renaming Γ wfΓ i decl selected) _ _ _ _ _ _ trace).
 rw -!lift_rename in exposed. exact exposed.
Qed.

Corollary template_partial_certified_declaration_exposure Γ (wfΓ : wf_local Σ Γ) i decl
 (selected : nth_error Γ i = Some decl)
 (head : template_head_task (Σ := Σ) (skipn (S i) Γ) decl.(decl_type)) na sa sb A B
 (product : head.(head_task_end) = tProd na sa sb A B)
 (primitive : (match template_primitive_red_extract _ head.(head_task_red) with
   | Some _ => true | None => false end) = true) :
 graph body (request_whnf (trans_local Γ) (trans (lift (S i) 0 decl.(decl_type))))
   (Some (trans (tProd na sa sb (lift (S i) 0 A) (lift (S i) 1 B)))).
Proof.
 destruct (template_primitive_red_extract _ head.(head_task_red)) as [trace|]; [|discriminate primitive].
 rw product in trace.
 exact (template_partial_declared_product_exposure Γ wfΓ i decl selected na sa sb A B trace).
Qed.

(** The actual application reader consumes the inferred declaration type.
    Neither its source caches nor a reconstructed annotated term is used. *)
Theorem template_partial_declared_application_reader Γ (wfΓ : wf_local Σ Γ) i decl
 (selected : nth_error Γ i = Some decl) na sa sb A B
 (trace : template_head_contractions Σ (skipn (S i) Γ) decl.(decl_type) (tProd na sa sb A B))
 cache_name cache_dom_sort cache_cod_sort cache_domain cache_codomain arg :
 graph body (request_infer (trans_local Γ)
   (trans (tApp cache_name cache_dom_sort cache_cod_sort cache_domain cache_codomain (tRel i) arg)))
   (Some (trans (subst0 [arg] (lift (S i) 1 B)))).
Proof.
 rw trans_subst.
 apply template_partial_infer_mkApp with (A := trans (lift (S i) 0 decl.(decl_type)))
   (na := na) (dom := trans (lift (S i) 0 A)).
 - exact (template_partial_infer_source_rel declarations universes (model := template_partial_local_model declarations universes) Γ i decl selected).
 - exact (template_partial_declared_product_exposure Γ wfΓ i decl selected _ _ _ _ _ trace).
Qed.

(** Neutral application comparison uses the runtime declaration's exposed
    domain, even if the right operand was certified in another presentation
    of the context. Its only remaining call compares the two arguments. *)
Theorem template_partial_declared_neutral_application Γ (wfΓ : wf_local Σ Γ) i decl
 (selected : nth_error Γ i = Some decl) na sa sb A B
 (trace : template_head_contractions Σ (skipn (S i) Γ) decl.(decl_type) (tProd na sa sb A B))
 a b answer
 (shortcut : template_partial_shortcut (Ast.tApp (Ast.tRel i) [trans a])
   (Ast.tApp (Ast.tRel i) [trans b]) = false)
 (arguments : graph body (request_compare (trans_local Γ) (trans (lift (S i) 0 A))
   (template_relevance_sort na.(binder_relevance)) (trans a) (trans b)) (Some answer)) :
 graph body (request_neutral (trans_local Γ)
   (Ast.tApp (Ast.tRel i) [trans a]) (Ast.tApp (Ast.tRel i) [trans b])) (Some answer).
Proof.
 assert (head_equal : graph body (request_neutral (trans_local Γ) (Ast.tRel i) (Ast.tRel i)) (Some true)).
 { assert (same : eqb_template_term (Ast.tRel i) (Ast.tRel i) = true).
   { destruct (eqb_template_term_spec (Ast.tRel i) (Ast.tRel i)); congruence. }
   apply orec_returns_graph.
   change (orec_returns body (TemplatePartial.neutral_step declarations universes
     (trans_local Γ) (Ast.tRel i) (Ast.tRel i)) (Some true)).
   cbn [TemplatePartial.neutral_step TemplatePartial.syntax TemplatePartial.action_bind orec_bind
     template_partial_shortcut].
   rw same. constructor. }
 apply orec_returns_graph.
 change (orec_returns body (TemplatePartial.neutral_step declarations universes (trans_local Γ)
   (Ast.tApp (Ast.tRel i) [trans a]) (Ast.tApp (Ast.tRel i) [trans b])) (Some answer)).
 cbn [TemplatePartial.neutral_step TemplatePartial.syntax TemplatePartial.action_bind orec_bind].
 rw shortcut. apply template_partial_and_true.
 - apply template_partial_neutral. exact head_equal.
 - eapply template_partial_bind.
   + apply template_partial_infer. exact (template_partial_infer_source_rel declarations universes (model := template_partial_local_model declarations universes) Γ i decl selected).
   + eapply template_partial_bind.
     * apply template_partial_head.
       exact (template_partial_declared_product_exposure Γ wfΓ i decl selected _ _ _ _ _ trace).
     * destruct answer.
       -- apply template_partial_and_true; [apply template_partial_compare; exact arguments|constructor].
       -- apply template_partial_and_false, template_partial_compare. exact arguments.
Qed.
End Lookup.
