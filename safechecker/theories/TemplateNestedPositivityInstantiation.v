(* Distributed under the terms of the MIT license. *)
(** Exact readback of parameter instantiation and the indexed-container guard.
    These equations include parameter lets and local index definitions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity PCUICCaseInstantiation PCUICLiftSubst PCUICClosed.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From Partial Require Import Util Partial PFix.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateNestedPositivity TemplateConversionEnvironmentModel TemplateNestedPositivityAbstractionReflection
 TemplateConstructorReadback TemplateBlockReadback PCUICPositivitySkeleton.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.

Lemma nested_constructor_instance_trans u parameters abstracted :
 trans (nested_constructor_instance u parameters abstracted) =
 Ast.subst0 (List.rev (map trans parameters)) (subst_instance u (trans abstracted)).
Proof.
 unfold nested_constructor_instance. rw trans_subst trans_subst_instance map_rev. reflexivity.
Qed.

Lemma nested_expand_index_context_trans params indices :
 trans_local (expand_lets_ctx params indices) =
 mapi (fun i d =>
   let depth := #|trans_local indices| - S i in
   TemplateBasicAst.map_decl (fun t => Ast.subst (template_extended_subst (trans_local params) 0) depth
     (Ast.lift (template_assumptions (trans_local params)) (depth + #|trans_local params|) t)) d)
   (trans_local indices).
Proof.
 unfold expand_lets_ctx, expand_lets_k_ctx.
 rw subst_context_alt lift_context_length lift_context_alt mapi_mapi.
 unfold trans_local at 1 4. rw map_mapi mapi_map.
 apply mapi_ext. intros i [na [b|] A s];
   unfold PCUICEnvironment.subst_decl, PCUICEnvironment.lift_decl, BasicAst.map_decl, trans_decl, TemplateBasicAst.map_decl; cbn;
   rw !trans_subst !trans_lift trans_extended_subst trans_context_assumptions
     !trans_local_length;
   replace (Nat.pred #|indices| - i) with (#|indices| - S i) by lia; rw Nat.add_0_r;
   reflexivity.
Qed.

Lemma nested_context_absence_trans kn Γ :
 test_context (no_ind_occ kn) Γ =
 forallb (fun d => template_no_ind_occ kn d.(TemplateBasicAst.decl_type) &&
   match d.(TemplateBasicAst.decl_body) with
   | None => true | Some b => template_no_ind_occ kn b end) (trans_local Γ).
Proof.
 induction Γ as [|[na [b|] A s] Γ ih]; cbn [test_context];
   rw ?ih; unfold BasicAst.test_decl, trans_local, trans_decl; cbn;
   rw ?no_ind_occ_trans;
   repeat match goal with |- context [no_ind_occ ?name ?t] => destruct (no_ind_occ name t) end;
   repeat match goal with |- context [forallb ?p ?xs] => destruct (forallb p xs) end;
   reflexivity.
Qed.

Theorem nested_indices_nonrecursive_trans kn u params actual body :
 nested_indices_nonrecursive kn u params actual body =
 nested_template_indices kn u (trans_local params) (map trans actual) (trans_local body.(ind_indices)).
Proof.
 unfold nested_indices_nonrecursive, nested_template_indices.
 rw nested_context_absence_trans trans_subst_context map_rev
   trans_local_subst_instance nested_expand_index_context_trans.
 reflexivity.
Qed.

Lemma nested_translated_block_data kn md raw :
 trans_minductive_body kn md = Some raw ->
 raw.(Ast.Env.ind_params) = trans_local md.(ind_params) /\
 nested_template_instance raw = abstract_ind_instance md /\
 raw.(Ast.Env.ind_npars) = md.(ind_npars).
Proof.
 unfold trans_minductive_body.
 destruct (map_option_out _) as [bodies|]; cbn; intro translated;
   inversion translated; subst; repeat split; reflexivity.
Qed.

Theorem nested_constructor_source_trans kn md body cd raw
 (translated : trans_minductive_body kn md = Some raw) :
 nested_template_source (mkInd kn 0) raw
   (trans_constructor_body kn 1 #|md.(ind_params)| (abstract_ind_instance md) cd) =
 trans (nested_constructor_source kn md body cd).
Proof.
 destruct (nested_translated_block_data _ _ _ translated) as [params [instance count]].
 pose proof (translated_constructor_naming kn 1 #|md.(ind_params)|
   (abstract_ind_instance md) cd) as [fields [indices ctype]].
 assert (field_count :
   #|(trans_constructor_body kn 1 #|md.(ind_params)| (abstract_ind_instance md) cd).(Ast.Env.cstr_args)| =
   #|trans_local cd.(cstr_args)|).
 { unfold trans_constructor_body, abstract_block_context. cbn. apply mapi_length. }
 rw field_count trans_local_length in indices.
 unfold nested_template_source. cbn [inductive_mind].
 rw params instance trans_local_length fields trans_local_length indices template_variables_trans -map_app.
 change (template_expand_lets (trans_local md.(ind_params))
   (template_products (trans_local cd.(cstr_args)) (trans (cstr_concl kn md 0 cd))) =
   trans (nested_constructor_source kn md body cd)).
 rw (template_products_trans _ body.(ind_sort)).
 symmetry. apply trans_expand_lets.
Qed.

Lemma nested_assumption_variables Γ k : assumption_context Γ ->
 to_extended_list_k Γ k = map tRel (List.rev (seq k #|Γ|)).
Proof.
 induction Γ as [|[na [b|] A s] Γ ih] in k |- *; intro assumptions; [reflexivity| |].
 - pose proof (assumption_context_hd _ _ assumptions). discriminate.
 - rw to_extended_list_k_cons. cbn [decl_body length seq List.rev].
   rw (ih (S k) (assumption_context_tl _ _ assumptions)) map_app. reflexivity.
Qed.

Lemma nested_constructor_formal_parameters params npars nrec
 (count : context_assumptions params = npars) :
 firstn nrec (to_extended_list (smash_context [] params)) =
 map tRel (firstn nrec (List.rev (seq 0 npars))).
Proof.
 unfold to_extended_list.
 rw (nested_assumption_variables _ _ (assumption_context_smash_nil params)).
 rw smash_context_length. cbn [length Nat.add]. rw count firstn_map. reflexivity.
Qed.

Section TypedConstructorInstantiation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations)
 (view : template_environment_view Σ declarations).

(** The actual worker result and its subsequent instantiation have PCUIC
    witnesses. This does not assume that undeclared marker heads are typed. *)
Theorem nested_template_constructor_instantiation_sound
 kn instance arities container_name md body cd raw marker nrec u actual T output
 (translated : trans_minductive_body container_name md = Some raw)
 (count : context_assumptions md.(ind_params) = md.(ind_npars))
 (typed : typing Σ (smash_context [] md.(ind_params))
   (nested_constructor_source container_name md body cd) T)
 (execution : graph (nested_template_body declarations kn instance arities)
   (nt_abstract (mkInd container_name 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (map Ast.tRel (List.rev (seq 0 raw.(Ast.Env.ind_npars)))))
     (nested_template_source (mkInd container_name 0) raw
       (trans_constructor_body container_name 1 #|md.(ind_params)|
         (abstract_ind_instance md) cd))) (Some output)) :
 ∥ ∑ abstracted,
   abstract_nested_constructor Σ (mkInd container_name 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
     (smash_context [] md.(ind_params))
     (nested_constructor_source container_name md body cd) abstracted *
   (trans (nested_constructor_instance u actual abstracted) =
     Ast.subst0 (List.rev (map trans actual)) (subst_instance u output)) ∥.
Proof.
 destruct (nested_translated_block_data _ _ _ translated) as [_ [_ npars]].
 rw npars firstn_map (nested_constructor_source_trans _ _ body _ _ translated) in execution.
 destruct (nested_template_abstraction_typed_sound wfΣ hInj hHeads hNorm view
   (mkInd container_name 0) marker (abstract_ind_instance md) nrec
   kn instance arities _ _ _ _ _ typed execution) as [[abstracted [checked erased]]].
 apply sq. exists abstracted. split.
 - rw (nested_constructor_formal_parameters _ _ _ count). exact checked.
 - rw nested_constructor_instance_trans erased. reflexivity.
Qed.
End TypedConstructorInstantiation.

(** Abstraction preserves closedness even when its fresh symbolic head is not
    declared. The unchanged annotation caches are included in this property. *)
Theorem nested_constructor_abstraction_closed Σ owner marker u nrec :
 forall parameters Γ source result,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source result ->
 forall k, closedn k source -> closedn k result.
Proof.
 fix preserve 5. intros parameters Γ source result abstracted k ready.
 destruct abstracted as
   [parameters Γ t absent
   |parameters Γ args uniform absent
   |parameters Γ ind v args args' different children
   |parameters Γ na sa sb A B A' B' domain codomain
   |parameters Γ na sa sb A B b A' b' domain body
   |parameters Γ t reduct result reduces rest
   |parameters Γ s s' A A' rest]; cbn [closedn] in *.
 - exact ready.
 - now apply forallb_skipn.
 - revert args args' children ready. fix fields 3.
   intros args args' children ready. destruct children as [|a a' args args' one rest].
   + reflexivity.
   + move/andP: ready => [head tail]. apply/andP. split.
     * exact (preserve _ _ _ _ one k head).
     * exact (fields _ _ rest tail).
 - move/andP: ready => [domain_closed codomain_closed]. apply/andP. split.
   + exact (preserve _ _ _ _ domain k domain_closed).
   + exact (preserve _ _ _ _ codomain (S k) codomain_closed).
 - move/andP: ready => [/andP [domain_closed cache_closed] body_closed].
   apply/andP. split; [apply/andP; split|].
   + exact (preserve _ _ _ _ domain k domain_closed).
   + exact cache_closed.
   + exact (preserve _ _ _ _ body (S k) body_closed).
 - apply (preserve _ _ _ _ rest k).
   exact (positivity_reduction_closed Σ Γ t reduct reduces k ready).
 - exact (preserve _ _ _ _ rest k ready).
Qed.

Theorem nested_constructor_instance_closed Σ owner marker v nrec parameters Γ source abstracted
 u actual k :
 abstract_nested_constructor Σ owner marker v nrec parameters Γ source abstracted ->
 closedn #|actual| source -> forallb (closedn k) actual ->
 closedn k (nested_constructor_instance u actual abstracted).
Proof.
 intros abstracts source_closed actual_closed. unfold nested_constructor_instance.
 apply closedn_subst0.
 - now rw forallb_rev.
 - rw closedn_subst_instance List.length_rev.
   eapply closed_upwards.
   + exact (nested_constructor_abstraction_closed _ _ _ _ _ _ _ _ _ abstracts _ source_closed).
   + lia.
Qed.

Corollary nested_typed_constructor_instance_closed
 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 owner marker v nrec parameters source_context source abstracted u actual Γ T
 (abstracts : abstract_nested_constructor Σ owner marker v nrec parameters
   source_context source abstracted)
 (typed : typing Σ source_context source T)
 (count : #|actual| = #|source_context|)
 (arguments : All (fun a => ∑ A, typing Σ Γ a A) actual) :
 closedn #|Γ| (nested_constructor_instance u actual abstracted).
Proof.
 eapply nested_constructor_instance_closed; [exact abstracts| |].
 - rw count. exact (subject_closed (wfΣ := wfΣ) typed).
 - apply All_forallb. eapply All_impl; [exact arguments|].
   intros a [A checked]. exact (subject_closed (wfΣ := wfΣ) checked).
Qed.
