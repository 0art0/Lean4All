(* Distributed under the terms of the MIT license. *)
(** Count constructor assumptions, not products inside argument types. Generic
    opening adds the residual parameter binders; capture binders are emitted
    separately. Zeta and positivity reduction preserve the source field count. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICLiftSubst
 PCUICUnivSubst PCUICSigmaCalculus PCUICGuardSpecification PCUICWeakeningEnvTyp PCUICCaseInstantiation PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import NestedUniformInstantiation NestedGenericPositivity
 NestedGenericExpansion NestedPositivityExpansion NestedExpansionNumbering NestedGenericHeadCaptures NestedNumberedCompilation NestedCapturePruning NestedGenericCopyCaptures.
Import MetaRocq.SetModel.Nested.Pipeline.NestedGenericHeadCaptures.NestedLexicalHeadBindings MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.Pipeline.NestedGenericCopyCaptures.NestedCaptureBinders.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Fixpoint nested_telescope_arity (t : term) : nat :=
 match t with
 | tProd _ _ _ _ B => S (nested_telescope_arity B)
 | tLetIn _ _ _ _ B _ => nested_telescope_arity B
 | _ => 0
 end.
Lemma nested_arity_lift t n k : nested_telescope_arity (lift n k t) = nested_telescope_arity t.
Proof. induction t using term_forall_list_ind in k |- *; cbn; auto. all: try (f_equal; auto). Qed.
Lemma nested_arity_rename t f : nested_telescope_arity (rename f t) = nested_telescope_arity t.
Proof. induction t using term_forall_list_ind in f |- *; cbn; auto; f_equal; auto. Qed.
Lemma nested_arity_instance t u : nested_telescope_arity t@[u] = nested_telescope_arity t.
Proof. induction t using term_forall_list_ind; cbn; auto; f_equal; auto. Qed.
Lemma nested_arity_subst ind t values k : nested_constructor_telescope ind t ->
 nested_telescope_arity (subst values k t) = nested_telescope_arity t.
Proof. intro shape. induction shape in k |- *; cbn; auto; f_equal; auto. Qed.
Lemma nested_arity_products Γ s t :
 nested_telescope_arity (it_mkProd_or_LetIn Γ s t) = context_assumptions Γ + nested_telescope_arity t.
Proof.
 induction Γ as [|[na [b|] A sa] Γ IH] in s,t |- *; cbn; [reflexivity| |];
 rw IH; cbn; lia.
Qed.
Lemma nested_arity_step Σ Γ ind t result : nested_constructor_telescope ind t ->
 positivity_step Σ Γ t result -> nested_telescope_arity result = nested_telescope_arity t.
Proof.
 intros shape step. destruct shape.
 - exfalso; exact (step_shape Σ Γ _ _ step).
 - exfalso; exact (step_shape Σ Γ _ _ step).
 - rw (let_step_inv _ _ _ _ _ _ _ _ _ step). cbn. now apply (nested_arity_subst ind).
Qed.
Lemma nested_arity_reduction Σ Γ ind t result : positivity_reduction Σ Γ t result ->
 nested_constructor_telescope ind t -> nested_telescope_arity result = nested_telescope_arity t.
Proof.
 induction 1; intro shape; [reflexivity|].
 erewrite IHX; [eapply nested_arity_step; eassumption|].
 eapply nested_constructor_telescope_step; eassumption.
Qed.
Lemma nested_source_arity kn md body cd :
 nested_telescope_arity (nested_constructor_source kn md body cd) = context_assumptions cd.(cstr_args).
Proof.
 unfold nested_constructor_source, expand_lets, expand_lets_k.
 rw (nested_arity_subst (mkInd kn 0)); [apply nested_constructor_telescope_lift,
   nested_constructor_telescope_products; constructor|].
 rw nested_arity_lift nested_arity_products. cbn. lia.
Qed.
Lemma nested_abstraction_arity Σ owner marker u nrec parameters Γ source abstracted :
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source abstracted ->
 nested_constructor_telescope owner source ->
 nested_telescope_arity abstracted = nested_telescope_arity source.
Proof.
 intro checked. induction checked; intro shape.
 - pose proof (nested_constructor_telescope_occurrence _ _ shape) as occurs. congruence.
 - reflexivity.
 - inversion shape; subst. contradiction.
 - inversion shape; subst. cbn. f_equal. now apply IHchecked2.
 - inversion shape.
 - rw (IHchecked (nested_constructor_telescope_reduction _ _ _ _ _ p shape)).
   eapply nested_arity_reduction; eassumption.
 - inversion shape. - inversion shape.
Qed.
Lemma nested_assumption_prefix_count Γ m : assumption_context Γ ->
 context_assumptions (firstn m Γ) = #|firstn m Γ|.
Proof. intro assumptions. induction assumptions in m |- *; destruct m; cbn; auto; f_equal; auto. Qed.
Lemma nested_uniform_context_assumptions u nrec actual params :
 #|actual| = context_assumptions params ->
 context_assumptions (nested_uniform_context u nrec actual params) = #|actual| - nrec.
Proof.
 intro count. unfold nested_uniform_context.
 rw context_assumptions_subst_context.
 change (context_assumptions (firstn #|skipn nrec actual| (subst_instance_context u (smash_context [] params))) = #|actual| - nrec).
 rw firstn_map context_assumptions_subst_instance.
 rw (nested_assumption_prefix_count _ _ (assumption_context_smash_nil params)).
 rw length_firstn length_skipn smash_context_length -count. apply Nat.min_l. lia.
Qed.
Lemma nested_generic_instance_arity ind u nrec args container body abstracted :
 container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 nested_constructor_telescope ind abstracted ->
 nested_telescope_arity (nested_generic_constructor_instance u nrec args container body abstracted) =
 container.(ind_npars) - nrec + nested_telescope_arity abstracted.
Proof.
 intros enough parameters shape. unfold nested_generic_constructor_instance.
 rw nested_arity_products. unfold nested_uniform_instance.
 rw (nested_arity_subst ind); [now apply nested_constructor_telescope_instance|].
 rw nested_arity_instance nested_uniform_context_assumptions;
 rw length_firstn Nat.min_l; auto; lia.
Qed.

Fixpoint nested_expanded_arity c :=
 match c with nec_result _ => 0 | nec_field _ _ _ _ rest => S (nested_expanded_arity rest) end.
Fixpoint nested_numbered_arity c :=
 match c with nnc_result _ => 0 | nnc_field _ _ _ _ rest => S (nested_numbered_arity rest) end.
Lemma nested_numbering_arity bindings next source numbered :
 nested_constructor_numbering bindings next source numbered ->
 nested_numbered_arity numbered = nested_expanded_arity source.
Proof. induction 1; cbn; congruence. Qed.
Lemma nested_generic_expansion_arity Σ owner md heads Γ marker u t c :
 generic_container_expansion Σ owner md heads Γ marker u t c ->
 nested_constructor_telescope marker t -> nested_expanded_arity c = nested_telescope_arity t.
Proof.
 intro expanded. induction expanded; intro shape.
 - reflexivity.
 - inversion shape; subst. cbn. f_equal. now apply IHexpanded.
 - inversion shape; subst. cbn.
   rw -(nested_arity_subst marker B [b] 0 ltac:(assumption)).
   apply IHexpanded. now apply nested_constructor_telescope_subst.
 - rw -(nested_arity_reduction _ _ _ _ _ p shape).
   apply IHexpanded. eapply nested_constructor_telescope_reduction; eassumption.
Qed.
Lemma nested_compiled_constructor_arity target u originals table bindings result result_instance c t :
 nested_compile_numbered_constructor target u originals table bindings result result_instance c = Some t ->
 nested_telescope_arity t = nested_numbered_arity c.
Proof.
 induction c as [args|na sa sb A B IH] in bindings,t |- *; cbn.
 - unfold nested_compile_term. cbn [nested_translate_heads nested_lift_head_translation].
   destruct (nested_lift_head_translation (nested_head_lookup bindings) 0 result result_instance); inversion 1; reflexivity.
 - destruct (nested_compile_numbered_field target u originals table bindings A); [|discriminate].
   destruct (nested_compile_numbered_constructor target u originals table
     (nested_lift_head_bindings 1 bindings) result result_instance B) eqn:rest; [|discriminate].
   inversion 1; subst. cbn. f_equal. now apply (IH _ _ rest).
Qed.

(** Each stored child is an abstraction of the corresponding original
    constructor, followed by generic instantiation, expansion and numbering. *)
Lemma nested_origin_child_arities Σ owner md copy (origin : generic_copy_origin Σ owner md copy) :
 All2 (fun cd child => nested_numbered_arity child =
   (gco_block _ _ _ _ origin).(ind_npars) - gco_uniform _ _ _ _ origin + context_assumptions cd.(cstr_args))
   (gco_body _ _ _ _ origin).(ind_ctors) copy.(nncopy_constructors).
Proof.
 pose proof (gco_constructors _ _ _ _ origin) as children.
 eapply All2_impl; [exact children|]. intros cd child [abstracted [[scoped abstraction] expanded]].
 assert (source_shape := nested_constructor_source_telescope copy.(nncopy_ind).(inductive_mind)
   (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) cd).
 assert (head_zero : mkInd copy.(nncopy_ind).(inductive_mind) 0 = copy.(nncopy_ind)).
 { pose proof (gco_single _ _ _ _ origin) as single.
   destruct (gco_declared _ _ _ _ origin) as [block found]. rw single in found.
   destruct copy.(nncopy_ind) as [name [|i]]; cbn in *; [reflexivity|].
   destruct i; discriminate. }
 rw head_zero in source_shape.
 pose proof (nested_constructor_abstraction_telescope _ _ _ _ _ _ _ _ _ abstraction source_shape) as abstracted_shape.
 assert (instance_shape : nested_constructor_telescope copy.(nncopy_marker)
   (nested_generic_constructor_instance copy.(nncopy_instance) (gco_uniform _ _ _ _ origin)
     copy.(nncopy_arguments) (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) abstracted)).
 { unfold nested_generic_constructor_instance, nested_uniform_instance.
   apply nested_constructor_telescope_products, nested_constructor_telescope_subst,
     nested_constructor_telescope_instance; exact abstracted_shape. }
 pose proof (nested_generic_expansion_arity _ _ _ _ _ _ _ _ _ expanded instance_shape) as count.
 assert (erased : nested_expanded_arity (nested_numbered_constructor_erase child) = nested_numbered_arity child).
 { clear -child. induction child; cbn; congruence. }
 rw erased in count. rw count.
 rw (nested_generic_instance_arity _ _ _ _ _ _ _ (gco_enough _ _ _ _ origin)
    (gco_parameters _ _ _ _ origin) abstracted_shape).
 rw (nested_abstraction_arity _ _ _ _ _ _ _ _ _ abstraction source_shape) nested_source_arity. reflexivity.
Qed.

Lemma nested_compiled_constructors_arities target u originals table bindings result result_instance cs output :
 nested_compile_numbered_constructors target u originals table bindings result result_instance cs = Some output ->
 All2 (fun c t => nested_telescope_arity t = nested_numbered_arity c) cs output.
Proof.
 induction cs as [|c cs IH] in output |- *; cbn.
 - inversion 1; constructor.
 - destruct (nested_compile_numbered_constructor target u originals table bindings result result_instance c) eqn:first;
   destruct (nested_compile_numbered_constructors target u originals table bindings result result_instance cs) eqn:rest;
   try discriminate.
   inversion 1; subst. constructor; [now apply (nested_compiled_constructor_arity _ _ _ _ _ _ _ _ _ first)|].
   now apply IH.
Qed.
Lemma nested_assumptions_count Γ : All (fun d => d.(decl_body) = None) Γ ->
 context_assumptions Γ = #|Γ|.
Proof.
 induction 1 as [|[na [b|] A s] Γ none tail IH]; cbn in *; try discriminate; congruence.
Qed.

Section EmissionArity.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Theorem nested_emit_copy_field_counts table entry plan output :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 All2 (fun cd t => nested_telescope_arity t =
   (gco_block _ _ _ _ plan.π1).(ind_npars) - gco_uniform _ _ _ _ plan.π1 + context_assumptions cd.(cstr_args))
   (gco_body _ _ _ _ plan.π1).(ind_ctors) output.(ncompiled_constructors).
Proof.
 destruct plan as [origin [external [mask computed certified]]]. unfold nested_emit_copy. cbn.
 destruct (nested_compile_numbered_constructors _ _ _ _ _ _ _ _) as [raw|] eqn:compiled; [|discriminate].
 intro emitted. inversion emitted; subst. cbn.
 apply All2_map_right. eapply All2_All2_All2.
 - exact (nested_origin_child_arities Σ owner md entry.2 origin).
 - exact (nested_compiled_constructors_arities _ _ _ _ _ _ _ _ _ compiled).
 - intros cd child t source_count target_count. unfold capture_term. rw nested_arity_rename. congruence.
Qed.
Theorem nested_emit_copy_constructor_counts table entry plan output s :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 All2 (fun cd t => nested_telescope_arity (it_mkProd_or_LetIn output.(ncompiled_captures) s t) =
   output.(ncompiled_erased_prefix) + context_assumptions cd.(cstr_args))
   (gco_body _ _ _ _ plan.π1).(ind_ctors) output.(ncompiled_constructors).
Proof.
 intro emitted. pose proof (nested_emit_copy_field_counts _ _ _ _ emitted) as counts.
 pose proof (nested_emit_copy_erased_prefix Σ owner target md u protected table entry plan output emitted) as prefix.
 destruct plan as [origin [external [mask computed certified]]]. cbn in *.
 assert (capture_count_ok : context_assumptions output.(ncompiled_captures) = capture_count mask).
 { unfold nested_emit_copy in emitted. cbn in emitted.
   destruct (nested_compile_numbered_constructors _ _ _ _ _ _ _ _); [|discriminate].
   inversion emitted; subst. cbn.
   pose proof (capture_prune_valid _ _ _ _ computed) as valid.
   move/andP: valid=> [/andP [dependencies roots] protection].
   rw (nested_assumptions_count _ (capture_context_assumptions_only _ _ (gco_context_assumptions _ _ _ _ origin))).
   exact (capture_context_length _ _ (capture_dependencies_length _ _ dependencies)). }
 eapply All2_impl; [exact counts|]. intros cd t count.
 rw nested_arity_products capture_count_ok count prefix. lia.
Qed.
End EmissionArity.

Section CheckedEmissionArity.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Theorem nested_emit_copy_declared_arities table entry plan output s :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 All2 (fun cd t => nested_telescope_arity (it_mkProd_or_LetIn output.(ncompiled_captures) s t) =
   output.(ncompiled_erased_prefix) + cd.(cstr_arity))
   (gco_body _ _ _ _ plan.π1).(ind_ctors) output.(ncompiled_constructors).
Proof.
 intro emitted.
 pose proof (nested_emit_copy_constructor_counts Σ owner target md u protected table entry plan output s emitted) as counts.
 destruct (on_declared_inductive (wfΣ := wfΣ) (gco_declared _ _ _ _ plan.π1)) as [formed checked].
 assert (arities : All (fun cd => context_assumptions cd.(cstr_args) = cd.(cstr_arity))
   (gco_body _ _ _ _ plan.π1).(ind_ctors)).
 { eapply All2_All_left; [exact (onConstructors checked)|].
   intros cd sorts constructor. exact (cstr_args_length constructor). }
 pose proof (All2_All_mix_left arities counts) as both.
 eapply All2_impl; [exact both|]. intros cd t [arity count]. now rw -arity.
Qed.
End CheckedEmissionArity.

(** Saturated semantic argument tuples therefore split into exactly the stored
    administrative prefix and the original declared number of fields. *)
Corollary nested_emit_copy_argument_split {cf : checker_flags} {gc : GuardChecker}
 {gcc : GuardCheckerCorrect} (Σ : global_env_ext) (wfΣ : wf Σ)
 owner target md u protected table entry plan output s (A : Type) :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 All2 (fun cd t => forall args : list A,
   #|args| = nested_telescope_arity (it_mkProd_or_LetIn output.(ncompiled_captures) s t) ->
   (#|firstn output.(ncompiled_erased_prefix) args| = output.(ncompiled_erased_prefix) /\
    #|skipn output.(ncompiled_erased_prefix) args| = cd.(cstr_arity)))
   (gco_body _ _ _ _ plan.π1).(ind_ctors) output.(ncompiled_constructors).
Proof.
 intro emitted.
 pose proof (nested_emit_copy_declared_arities Σ wfΣ owner target md u protected table entry plan output s emitted) as counts.
 eapply All2_impl; [exact counts|]. intros cd t count args saturated.
 rw length_firstn length_skipn saturated count. split; [apply Nat.min_l|]; lia.
Qed.
