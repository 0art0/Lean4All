(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityUniformReflection *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
  TemplateConversionEnvironmentModel TemplateDirectPositivityReflection
  TemplateDirectPositivityReduction PCUICNestedPositivitySpec TemplateNestedPositivityChecker.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionSimulations TemplateDirectPositivity PartialFixpointGraph TemplateConstructorReadback TemplateBlockReadback PartialFixpoint TemplateConversionAgreements.
From MetaRocq.PCUIC Require PCUICAstUtils PCUICNestedPositivity PCUICTelescopeWf PCUICAnnotatedSpine PCUICGuardSpecification PCUICCaseInstantiation PCUICLiftSubst PCUICClosed PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICCases PCUICSize PCUICAnnotatedProjection PCUICEquality PCUICBranchInstantiation.
From Stdlib Require Lia ssreflect ssrbool Wf_nat.
From MetaRocq.Template Require Ast AstUtils.
From Equations Require Equations.
From Equations.Prop Require DepElim.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateOccurrence.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalComplete PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
Import TemplateConversionEnvironment.
Local Open Scope type_scope.

Section TypedUniformReduction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (view : template_positivity_view Σ declarations).

Theorem nested_uniform_reduction_simulate Γ t result
 (reduces : positivity_reduction Σ Γ t result) :
 forall T, typing Σ Γ t T ->
 nested_uniform_reduction declarations (trans t) (trans result).
Proof.
 induction reduces as [t|t next result step rest ih]; intros T typed.
 - constructor.
 - eapply nur_step.
   + exact (direct_positivity_step_trans wfΣ view _ _ _ step _ typed).
   + apply (ih T). exact (positivity_step_typing wfΣ hInj hHeads _ _ _ step _ typed).1.
Qed.
End TypedUniformReduction.

(** * TemplateNestedPositivityFreshReflection *)

(** A marker absent from a completely translated prefix is also absent from
    every well-typed source term and declared constant body in that prefix. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGlobalEnv.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateNestedPositivityChecker PCUICNestedPositivitySpec.
Import Util Partial PFix.
Import TemplateConversionEnvironment.

Lemma nested_translated_fresh ds raw name
 (translated : trans_global_decls ds = Some raw)
 (missing : template_lookup raw name = None) : lookup_global ds name = None.
Proof.
 destruct (lookup_global ds name) as [decl|] eqn:selected; [|reflexivity].
 destruct (template_lookup_translated_some _ _ _ _ translated selected) as [other [_ present]].
 rewrite missing in present. discriminate.
Qed.

(** * TemplateNestedPositivitySaturation *)

(** Recover saturated annotated heads from erasure and an exact argument count,
    without assigning a typing declaration to symbolic marker heads. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst PCUICAstUtils.
Import PCUICNestedPositivitySpec.
Import Lia.
Local Open Scope type_scope.
Import PCUICToTemplate.
Import TemplateConversionSimulations.
Import TemplateConversionSimulation.
Lemma nested_saturated_inductive_readback signature t ind u rawargs expected :
 nested_head_saturated signature t -> signature ind None = Some expected -> #|rawargs|=expected ->
 AstUtils.decompose_app (trans t) = (Ast.tInd ind u,rawargs) ->
 ∑ args, (t=tInd ind u args) * (map trans args=rawargs).
Proof.
 intros saturated signature_count rawcount decomposed.
 destruct (decompose_app t) as [h spine] eqn:source.
 pose proof (decompose_app_notApp _ _ _ source) as notapp.
 pose proof (decompose_app_inv source) as rebuilt.
 rewrite rebuilt,nested_head_saturated_spine in saturated.
 apply andb_true_iff in saturated as [head_saturated args_saturated].
 rewrite (template_decompose_trans source) in decomposed.
 destruct h; cbn [template_origin_head] in decomposed; try discriminate; try discriminate notapp.
 - injection decomposed as mind instance arguments. subst ind u.
   cbn [nested_head_saturated] in head_saturated. apply andb_true_iff in head_saturated as [count _].
   unfold nested_head_count in count. rewrite signature_count in count. apply Nat.eqb_eq in count.
   cbn [template_origin_prefix] in arguments.
   assert (spine=[]).
   { apply length_zero_iff_nil. rewrite <-arguments,length_app,!length_map in rawcount. lia. }
   subst spine. cbn in rebuilt. rewrite app_nil_r in arguments. exists args; split; assumption.
 - destruct prim as [tag value]; destruct value; discriminate.
Qed.
Lemma nested_saturated_constructor_readback signature t ind c u rawargs expected :
 nested_head_saturated signature t -> signature ind (Some c) = Some expected -> #|rawargs|=expected ->
 AstUtils.decompose_app (trans t) = (Ast.tConstruct ind c u,rawargs) ->
 ∑ args, (t=tConstruct ind c u args) * (map trans args=rawargs).
Proof.
 intros saturated signature_count rawcount decomposed.
 destruct (decompose_app t) as [h spine] eqn:source.
 pose proof (decompose_app_notApp _ _ _ source) as notapp.
 pose proof (decompose_app_inv source) as rebuilt.
 rewrite rebuilt,nested_head_saturated_spine in saturated.
 apply andb_true_iff in saturated as [head_saturated args_saturated].
 rewrite (template_decompose_trans source) in decomposed.
 destruct h; cbn [template_origin_head] in decomposed; try discriminate; try discriminate notapp.
 - injection decomposed as mind constructor instance arguments. subst ind c u.
   cbn [nested_head_saturated] in head_saturated. apply andb_true_iff in head_saturated as [count _].
   unfold nested_head_count in count. rewrite signature_count in count. apply Nat.eqb_eq in count.
   cbn [template_origin_prefix] in arguments.
   assert (spine=[]).
   { apply length_zero_iff_nil. rewrite <-arguments,length_app,!length_map in rawcount. lia. }
   subst spine. cbn in rebuilt. rewrite app_nil_r in arguments. exists args; split; assumption.
 - destruct prim as [tag value]; destruct value; discriminate.
Qed.

(** * TemplateNestedPositivityAbstractionReflection *)

(** Reflect successful raw constructor abstraction to PCUIC. Original
    constructor types and parameter arguments must be typed in the source
    environment; the abstracted marker need not be declared there. *)
Import PCUICGlobalEnv PCUICPositivityReduction.
Import TemplateDirectPositivity PartialFixpointGraph.
Import Equations.
Import DepElim.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity PCUICTelescopeWf PCUICAnnotatedSpine.
Import PCUICNormalInjectivity.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateDirectPositivityReflection TemplateDirectPositivityReduction PCUICNestedPositivitySpec TemplateNestedPositivityChecker.
Import Util Partial PFix.
Export TemplateDirectPositivityReduction.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.

Lemma nested_trans_lambda_inv t na A body : trans t = Ast.tLambda na A body ->
 ∑ sa sb C D b, (t = tLambda na sa sb C D b) * (trans C = A) * (trans b = body).
Proof.
 destruct t; cbn [trans]; try discriminate.
 - intros [= names domains bodies]. exists sA, sB, t1, t2, t3.
   repeat split; try assumption. now rewrite names.
 - cbn [Ast.mkApps]. destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma nested_all_uncons {A} {P : A -> Type} {a args} :
 All P (a :: args) -> P a * All P args.
Proof. intro checked. inversion checked; subst; split; assumption. Qed.

Section TypedInputs.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Lemma nested_ctx_inst_terms Γ args Δ : ctx_inst (typing Σ) Γ args Δ ->
 All (fun t => ∑ T, typing Σ Γ t T) args.
Proof.
 intro checked. induction checked.
 - constructor.
 - constructor; [eexists; eassumption|assumption].
 - assumption.
Qed.
End TypedInputs.
Section TypedInputInversions.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Lemma nested_inductive_arguments {Γ ind u args T} : typing Σ Γ (tInd ind u args) T ->
 All (fun t => ∑ T, typing Σ Γ t T) args.
Proof. intro checked. depind checked; eauto using nested_ctx_inst_terms. Qed.
Lemma nested_lambda_inputs {Γ na sa sb A B b T} :
 typing Σ Γ (tLambda na sa sb A B b) T ->
 lift_typing typing Σ Γ (j_vass_s na A sa) * typing Σ (vass na sa A :: Γ) b B.
Proof. intro checked. depind checked; eauto. Qed.
End TypedInputInversions.

Lemma nested_raw_lift_variables variables :
 map (Ast.lift 1 0) (map Ast.tRel variables) = map Ast.tRel (map S variables).
Proof. induction variables; cbn; congruence. Qed.
Lemma nested_lift_variables variables :
 map (lift 1 0) (map tRel variables) = map tRel (map S variables).
Proof. induction variables; cbn; congruence. Qed.

(** * TemplateNestedPositivityAbstractionSimulation *)

(** Erase typed declarative abstractions to raw certificates. *)
Import PCUICGlobalEnv PCUICPositivityReduction.
Import TemplateDirectPositivityReflection TemplateDirectPositivityReduction TemplateDirectPositivity PartialFixpointGraph.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity PCUICTelescopeWf PCUICAnnotatedSpine PCUICGuardSpecification.
Import PCUICNormalInjectivity.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations PCUICNestedPositivitySpec TemplateNestedPositivityChecker.
Import TemplateNestedPositivityChecker.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_raw_abstraction_reduction declarations owner marker u nrec parameters source reduct output :
 nested_uniform_reduction declarations source reduct ->
 nested_raw_abstraction declarations owner marker u nrec parameters reduct output ->
 nested_raw_abstraction declarations owner marker u nrec parameters source output.
Proof. induction 1; intro rest; [exact rest|]. eapply nra_reduction; eauto. Qed.
Lemma nested_trans_lifted_parameters parameters :
 map trans (map(lift 1 0) parameters)=map(Ast.lift 1 0)(map trans parameters).
Proof. rw !map_map. apply map_ext. intro t. apply trans_lift. Qed.

Section Typed.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations)
 (owner marker:inductive)(u:Instance.t)(nrec:nat).

Theorem nested_abstraction_trans : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall T, typing Σ Γ source T ->
 nested_raw_abstraction declarations owner marker u nrec (map trans parameters) (trans source) (trans output).
Proof.
 fix reflect 5. intros parameters Γ source output abstraction T typed.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sA sB A B A' B' domain body
 |parameters Γ na sA sB A B b A' b' domain body
 |parameters Γ t next output reduction rest].
 - apply nra_closed. now rw no_ind_occ_trans.
 - cbn[trans]. rw -skipn_map. eapply nra_recursive.
   + apply AstUtils.decompose_app_mkApps. reflexivity.
   + rw firstn_map. apply All2_map.
     pose proof(All2_All_mix_left (All_firstn (n:=nrec) (nested_inductive_arguments typed)) uniform) as paired.
     eapply All2_impl; [exact paired|]. intros a b [[U valid] reduced].
     exact(nested_uniform_reduction_simulate wfΣ hInj hHeads view _ _ _ reduced _ valid).
   + rw forallb_map. apply All_box_forallb. eapply All_impl; [exact absent|].
     intros a free. now rw no_ind_occ_trans.
 - cbn[trans]. eapply nra_inductive.
   + apply AstUtils.decompose_app_mkApps. reflexivity.
   + exact foreign.
   + apply All2_map. pose proof(nested_inductive_arguments typed) as typed_args.
     clear typed. revert args outputs fields typed_args. fix traverse 3.
     intros args outputs fields typed_args. destruct fields as [|a b args outputs first rest].
     * constructor.
     * destruct(nested_all_uncons typed_args) as [[U valid] remaining]. constructor.
       -- exact(reflect _ _ _ _ first _ valid).
       -- exact(traverse _ _ rest remaining).
 - cbn[trans]. apply nra_product.
   + exact(reflect _ _ _ _ domain _ (unlift_TypUniv (annotated_prod_decl typed))).
   + rw -nested_trans_lifted_parameters.
     exact(reflect _ _ _ _ body _ (inversion_Prod_codom typed)).
 - cbn[trans]. destruct(nested_lambda_inputs typed) as [domain_typed body_typed].
   apply nra_lambda.
   + exact(reflect _ _ _ _ domain _ (unlift_TypUniv domain_typed)).
   + rw -nested_trans_lifted_parameters. exact(reflect _ _ _ _ body _ body_typed).
 - eapply nested_raw_abstraction_reduction.
   + exact(nested_uniform_reduction_simulate wfΣ hInj hHeads view _ _ _ reduction _ typed).
   + exact(reflect _ _ _ _ rest _ (positivity_reduction_typing wfΣ hInj hHeads _ _ _ reduction _ typed)).
Defined.

End Typed.

(** * TemplateNestedPositivityInstantiation *)

Set Default Goal Selector "1".
(** Exact readback of parameter instantiation and the indexed-container guard.
    These equations include parameter lets and local index definitions. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity PCUICCaseInstantiation PCUICLiftSubst PCUICClosed.
Import PCUICClosedTyp.
Import PCUICNormalInjectivity.
Import Util Partial PFix.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversion TemplateConversionFoundations TemplateNestedPositivityChecker TemplateConversionEnvironmentModel TemplateConstructorReadback TemplateBlockReadback PCUICNestedPositivitySpec.
Import ssreflect ssrbool Lia.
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
   |parameters Γ t reduct result reduces rest]; cbn [closedn] in *.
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

(** * TemplateNestedPositivityDeclared *)

Set Default Goal Selector "1".
(** Constructor abstraction from checked container metadata. The original
    constructor is typed at the container's abstract universes; the resulting
    syntactic abstraction transports back to the caller's universe context. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICNestedPositivity PCUICPositivityReduction PCUICClosed PCUICCaseInstantiation.
Import PCUICWeakeningEnvTyp PCUICClosedTyp.
Import PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivityChecker PCUICNestedPositivitySpec.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Lemma nested_template_environment_view_universes {cf : checker_flags}
 (Σ : global_env_ext) φ declarations :
 template_environment_view Σ declarations ->
 template_environment_view (Σ.1, φ) declarations.
Proof.
 destruct Σ as [global universes]. intros [constants inductives constructors records].
 constructor; assumption.
Qed.

Section Declared.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (declarations : Ast.Env.global_declarations).

Theorem nested_declared_constructor_instance_closed
 container_name md body cd c marker nrec abstracted u args k
 (declared : declared_constructor Σ (mkInd container_name 0, c) md body cd)
 (abstracts : abstract_nested_constructor Σ (mkInd container_name 0) marker
   (abstract_ind_instance md) nrec
   (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))
   (nested_constructor_source container_name md body cd) abstracted)
 (arity : #|args| = ind_realargs body)
 (closed : forallb (closedn k) args) :
 closedn k (nested_constructor_instance u (firstn md.(ind_npars) args) abstracted).
Proof.
 destruct (on_declared_constructor (wfΣ := wfΣ) declared) as [[formed _] _].
 pose proof (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ (proj1 declared)) as full_arity.
 assert (count : #|firstn md.(ind_npars) args| = #|smash_context [] md.(ind_params)|).
 { rw length_firstn smash_context_length (onNpars formed). cbn.
   apply Nat.min_l. rw arity full_arity -(onNpars formed). lia. }
 destruct (nested_declared_constructor_source_typed (wfΣ := wfΣ) _ _ _ _ _ declared) as [T typed].
 eapply nested_constructor_instance_closed; [exact abstracts| |].
 - rw count. exact (subject_closed (Σ := (Σ.1, md.(ind_universes))) (wfΣ := wfΣ) typed).
 - apply All_forallb. apply All_firstn. now apply forallb_All.
Qed.
End Declared.

(** * TemplateNestedPositivityNormalization *)

Set Default Goal Selector "1".
(** Transfer source normalization to the erased abstraction worker. The source
    premise is explicit: the existing deep-normalization contract does not
    yet supply it. No normalization premise is added to the public checker. *)
Import PartialFixpointGraph.
Import PCUICToTemplateOccurrence.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine PCUICNestedPositivity PCUICAstUtils.
Import PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateDirectPositivity TemplateNestedPositivityChecker TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateDirectPositivityReflection PCUICNestedPositivitySpec PartialFixpoint.
Import TemplateNestedPositivityChecker.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.
Local Open Scope type_scope.

Inductive nested_source_descent {cf:checker_flags} (Σ:global_env_ext) :
 (context * term) -> (context * term) -> Prop :=
| nsd_product_domain Γ na sa sb A B :
 nested_source_descent Σ (Γ,A) (Γ,tProd na sa sb A B)
| nsd_product_body Γ na sa sb A B :
 nested_source_descent Σ (vass na sa A::Γ,B) (Γ,tProd na sa sb A B)
| nsd_lambda_domain Γ na sa sb A B b :
 nested_source_descent Σ (Γ,A) (Γ,tLambda na sa sb A B b)
| nsd_lambda_body Γ na sa sb A B b :
 nested_source_descent Σ (vass na sa A::Γ,b) (Γ,tLambda na sa sb A B b)
| nsd_argument Γ ind u args a : In a args ->
 nested_source_descent Σ (Γ,a) (Γ,tInd ind u args)
| nsd_reduction Γ t next : positivity_step Σ Γ t next ->
 nested_source_descent Σ (Γ,next) (Γ,t).

Section Reflection.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext}
 (wfΣ:wf Σ) (hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (view:template_environment_view Σ declarations).

Lemma nested_abstraction_descent_reflect source raw
 (step:nested_abstraction_descent declarations raw source) :
 forall Γ t T, typing Σ Γ t T -> trans t=source ->
 ∥ ∑ Δ child U, nested_source_descent Σ (Δ,child) (Γ,t) *
   typing Σ Δ child U * (trans child=raw) ∥.
Proof.
 destruct step; intros Γ original T typed erased.
 - destruct(template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [domain [body [[-> left] right]]]]].
   apply sq. exists Γ,domain,(tSort sa). split; [split|].
   + constructor.
   + exact(unlift_TypUniv(annotated_prod_decl typed)).
   + exact left.
 - destruct(template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [domain [body [[-> left] right]]]]].
   apply sq. exists (vass na sa domain::Γ),body,(tSort sb). split; [split|].
   + constructor.
   + exact(inversion_Prod_codom typed).
   + exact right.
 - destruct(nested_trans_lambda_inv _ _ _ _ erased)
     as [sa [sb [domain [cache [body [[-> left] right]]]]]].
   destruct(nested_lambda_inputs typed) as [domain_typed body_typed].
   apply sq. exists Γ,domain,(tSort sa). split; [split|].
   + constructor.
   + exact(unlift_TypUniv domain_typed).
   + exact left.
 - destruct(nested_trans_lambda_inv _ _ _ _ erased)
     as [sa [sb [domain [cache [body [[-> left] right]]]]]].
   destruct(nested_lambda_inputs typed) as [domain_typed body_typed].
   apply sq. exists (vass na sa domain::Γ),body,cache. split; [split|].
   + constructor.
   + exact body_typed.
   + exact right.
 - rw -erased in H.
   destruct(template_trans_inductive_inv wfΣ hInj typed H) as [actual [-> arguments]].
   rw -arguments in H0. apply in_map_iff in H0.
   destruct H0 as [child_arg [same member]].
   destruct(All_In _ _ _ member (nested_inductive_arguments typed)) as [[U arg_typed]].
   apply sq. exists Γ,child_arg,U. split; [split|].
   + now constructor.
   + exact arg_typed.
   + exact same.
 - rw -erased in H.
   destruct(direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed H)
     as [[next_term [reduced next_erased]]].
   apply sq. exists Γ,next_term,T. split; [split|].
   + now constructor.
   + exact(positivity_step_typing wfΣ hInj hHeads _ _ _ reduced _ typed).1.
   + exact next_erased.
Qed.

Theorem nested_source_accessibility_trans Γ t
 (accessible:Acc(nested_source_descent Σ) (Γ,t)) :
 forall T, typing Σ Γ t T -> Acc(nested_abstraction_descent declarations) (trans t).
Proof.
 remember (Γ,t) as state eqn:state_eq in accessible.
 revert Γ t state_eq.
 induction accessible as [state children ih]. intros Γ t state_eq T typed. subst state.
 constructor. intros raw step.
 destruct(nested_abstraction_descent_reflect _ _ step Γ t T typed eq_refl)
   as [[Δ [child [U [[smaller child_typed] child_erased]]]]].
 rw -child_erased. exact(ih (Δ,child) smaller Δ child eq_refl U child_typed).
Qed.

(** Uniformity only needs head-reduction accessibility, without the stronger
    descent through computational children required by abstraction. *)
Lemma nested_reduction_accessibility_trans Γ t
 (accessible:Acc (fun next source => ∥ positivity_step Σ Γ source next ∥) t) :
 forall T, typing Σ Γ t T ->
 Acc (fun next source => direct_positivity_reduct declarations source=Some next) (trans t).
Proof.
 induction accessible as [t children ih]. intros T typed.
 constructor. intros raw step.
 destruct(direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed step)
   as [[next [reduced erased]]].
 rw -erased. apply (ih next (sq reduced) T).
 exact(positivity_step_typing wfΣ hInj hHeads _ _ _ reduced _ typed).1.
Qed.

End Reflection.

(** * TemplateNestedPositivityHeadNormalization *)

(** Selected head-reduction accessibility from the existing normalization
    certificates, for terms whose type is not in SProp. *)
Import TemplateDirectPositivity PartialFixpointGraph.
Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWfUniverses PCUICAnnotatedTypingBoundary.
Import PCUICToTemplate.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
Import PCUICNestedPositivitySpec TemplateNestedPositivityChecker TemplateConversionFoundations TemplateConversionEnvironmentModel.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Module C:=TypingCertificates.
Local Open Scope type_scope.
Import TemplateConversionEnvironment.
Set Default Goal Selector "!".
Section Normalization.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)(hNorm:C.DeepNormalizationIn Σ).

Lemma positivity_head_chain_accessible Γ : forall t u,
 C.whred Σ Γ t u -> C.whnf Σ Γ u -> forall T, typing Σ Γ t T ->
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 fix build 3. intros t u steps head T typed. unfold C.whred in steps. depelim steps.
 - constructor. intros next [step]. exfalso.
   exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj head
     (positivity_step_certified wfΣ hInj hHeads _ _ _ step _ typed)).
 - constructor. intros next [step].
   pose proof(PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ steps1
     (positivity_step_certified wfΣ hInj hHeads _ _ _ step _ typed)) as same.
   subst next. eapply build; [exact steps2|exact head|].
   exact(positivity_step_typing wfΣ hInj hHeads _ _ _ step _ typed).1.
Qed.
Lemma positivity_normal_accessible Γ t n A nA s
 (normal:C.deep_normal Σ Γ t n A nA s)(nonproof:Sort.is_sprop s=false) :
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 unfold C.deep_normal in normal. depelim normal; [|discriminate].
 unfold C.deep_red_term in normal2. depelim normal2.
 eapply positivity_head_chain_accessible; eassumption.
Qed.
Theorem positivity_typed_nonproof_accessible Γ t A s
 (typed:typing Σ Γ t A)(sorted:typing Σ Γ A (tSort s))(nonproof:Sort.is_sprop s=false) :
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ typed sorted) as [nA [n normal]].
 exact(positivity_normal_accessible _ _ _ _ _ _ normal nonproof).
Qed.

Theorem positivity_typed_prop_accessible (prop_mode:use_sprop=false) Γ t T
 (typed:typing Σ Γ t T) :
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 destruct(annotated_typing_boundary (wfΣ:=wfΣ) typed) as [s sorted].
 eapply positivity_typed_nonproof_accessible; [exact typed|exact sorted|].
 pose proof(typing_wf_sort wfΣ sorted) as valid_sort.
 destruct s; cbn in *; congruence.
Qed.

End Normalization.

(** * TemplateNestedPositivityReductionReflection *)

Set Default Goal Selector "1".
(** Reflection of guarded selected reduction for structurally saturated terms.
    Checked declarations and complete prefix readback supply environmental
    obligations; no typing judgment is assumed for symbolic marker heads. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICCases PCUICPositivityReduction PCUICSize.
Import PCUICClosedTyp.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateNestedPositivityChecker PCUICNestedPositivitySpec TemplateDirectPositivity TemplateDirectPositivityReduction TemplateDirectPositivityReflection TemplateConversionAgreements.
Import ssreflect ssrbool Lia Wf_nat.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionHeadReduction TemplateConversionCase TemplateConversionSimulation.
Local Open Scope type_scope.
Lemma nested_reduction_guard_app declarations f args :
 direct_positivity_fix_head f=false ->
 (match f with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _=>True end) ->
 nested_template_reduction_guard declarations (Ast.mkApps f args)=nested_template_reduction_guard declarations f.
Proof.
 intros nonfix shape. destruct args as [|a args]; [now rw AstUtils.mkApps_nil|].
 destruct f; cbn [Ast.mkApps nested_template_reduction_guard] in *; try contradiction; try reflexivity; try discriminate nonfix.
 destruct args0 as [|b rest]; [contradiction|].
 unfold direct_positivity_fix_head,AstUtils.decompose_app in nonfix. cbn [fst] in nonfix.
 destruct f; cbn [Ast.mkApps nested_template_reduction_guard] in *; try reflexivity; discriminate.
Qed.
Lemma nested_reduct_app declarations f args
 (nonfix:direct_positivity_fix_head f=false)
 (shape:match f with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _=>True end) :
 nested_template_reduct declarations (Ast.mkApps f args)=
 option_map (fun f'=>Ast.mkApps f' args) (nested_template_reduct declarations f).
Proof.
 unfold nested_template_reduct. rw (nested_reduction_guard_app _ _ _ nonfix shape).
 rw (direct_positivity_reduct_app _ _ _ nonfix shape).
 now destruct nested_template_reduction_guard.
Qed.
Lemma nested_reduct_unfold declarations t result :
 nested_template_reduct declarations t=Some result ->
 (nested_template_reduction_guard declarations t=true) *
 (direct_positivity_reduct declarations t=Some result).
Proof.
 unfold nested_template_reduct. destruct nested_template_reduction_guard; intro result_eq;
 [now split|discriminate].
Qed.
Lemma nested_raw_subst_context_length values k ctx :
 #|template_subst_context values k ctx|= #|ctx|.
Proof. induction ctx; cbn; congruence. Qed.
Lemma nested_raw_names_length names ctx result :
 template_context_names names ctx=Some result -> #|names|= #|ctx|.
Proof.
 induction names in ctx,result|-*; destruct ctx; cbn; intro ready; try discriminate; try reflexivity.
 destruct(template_context_names names ctx) as [rest|] eqn:found; [|discriminate].
 f_equal. eapply IHnames; eassumption.
Qed.
Lemma nested_fields_names_length ind u md cd params names fields :
 template_fields_context ind u md cd params names=Some fields -> #|names|= #|cd.(Ast.Env.cstr_args)|.
Proof.
 unfold template_fields_context. destruct(template_parameter_values md u params) as [values|]; [|discriminate].
 intro ready. apply nested_raw_names_length in ready.
 now rw !nested_raw_subst_context_length /TemplateBasicAst.map_context length_map in ready.
Qed.
Section Lookup.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ:global_env_ext}
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Lemma nested_lookup_reflect name raw :
 template_lookup declarations name=Some raw ->
 ∑ decl, (lookup_env Σ name=Some decl) * (trans_global_decl name decl=Some raw).
Proof.
 rw (template_lookup_translated _ _ _ translated).
 destruct (lookup_global Σ.1.(PCUICEnvironment.declarations) name) as [decl|] eqn:found;
 [intro erased; exists decl; now split|discriminate].
Qed.
Lemma nested_inductive_lookup_reflect ind rawmd rawbody :
 template_inductive declarations ind=Some(rawmd,rawbody) ->
 ∑ md body, declared_inductive Σ ind md body *
 (trans_minductive_body ind.(inductive_mind) md=Some rawmd) *
 (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
  (abstract_ind_instance md) body=Some rawbody).
Proof.
 unfold template_inductive.
 destruct(template_lookup declarations ind.(inductive_mind)) as [[cb|rmd]|] eqn:found; try discriminate.
 destruct(nested_lookup_reflect _ _ found) as [[cb|md] [lookup erased]]; [discriminate|].
 cbn [trans_global_decl] in erased.
 destruct(trans_minductive_body ind.(inductive_mind) md) as [r|] eqn:block; [|discriminate].
 injection erased as <-. cbn [option_map].
 destruct(nth_error r.(Ast.Env.ind_bodies) ind.(inductive_ind)) as [one|] eqn:selected; [|discriminate].
 intro same; injection same as <- <-.
 pose proof block as components. unfold trans_minductive_body in components.
 destruct(map_option_out _) as [bodies|] eqn:out; [|discriminate].
 injection components as <-. cbn in selected.
 assert (pairs:All2 (fun x y=>trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (abstract_ind_instance md) x=Some y) md.(ind_bodies) bodies).
 { apply (All2_map_left_inv (P:=fun x y=>x=Some y)). now apply map_option_Some. }
 destruct(All2_nth_error_Some_r ind.(inductive_ind) _ pairs selected) as [body [position erased_body]].
 exists md,body; split; [split; [|exact block]|exact erased_body].
 apply declared_inductive_from_gen. now split.
Qed.
Lemma nested_constructor_lookup_reflect ind k rmd rcd :
 template_constructor declarations ind k=Some(rmd,rcd) ->
 ∑ md body cd, declared_constructor Σ (ind,k) md body cd *
 (trans_minductive_body ind.(inductive_mind) md=Some rmd) *
 (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) cd=rcd).
Proof.
 unfold template_constructor. destruct(template_inductive declarations ind) as [[raw one]|] eqn:found; [|discriminate].
 destruct(nested_inductive_lookup_reflect _ _ _ found) as [md [body [[declared block] erased]]].
 rw (template_translated_inductive_constructors _ _ _ _ _ _ erased) nth_error_map.
 destruct(nth_error body.(ind_ctors) k) as [cd|] eqn:selected; [|discriminate].
 cbn [option_map]. intro same; injection same as <- <-.
 exists md,body,cd. split; [split; [now split|exact block]|reflexivity].
Qed.
End Lookup.

Lemma nested_constructor_assumptions kn ninds npars u cd :
 template_assumptions (trans_constructor_body kn ninds npars u cd).(Ast.Env.cstr_args)=
 context_assumptions cd.(cstr_args).
Proof.
 change (template_assumptions (abstract_block_context kn ninds npars u (trans_local cd.(cstr_args)))=context_assumptions cd.(cstr_args)).
 unfold abstract_block_context,mapi.
 now rw TemplateConversionRecordTelescope.template_assumptions_map_terms trans_context_assumptions.
Qed.
Section StructuralReflection.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ:global_env_ext} (wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (signature:nested_head_signature) (models:nested_signature_models Σ signature).
Lemma nested_checked_constructor_signature ind k md body cd
 (declared:declared_constructor Σ (ind,k) md body cd) :
 signature ind (Some k)=Some(md.(ind_npars)+context_assumptions cd.(cstr_args))%nat.
Proof.
 pose proof(models.2 ind k md body cd Instance.empty declared) as count.
 unfold cstr_telescope,app_context in count.
 rw context_assumptions_rev context_assumptions_app !context_assumptions_subst_instance in count.
 rw (declared_minductive_ind_npars (wfΣ:=wfΣ) (proj1 (proj1 declared))) Nat.add_comm.
 exact count.
Qed.
Lemma nested_guarded_constructor_readback t ind k u args
 (saturated:nested_head_saturated signature t)
 (decomposed:AstUtils.decompose_app(trans t)=(Ast.tConstruct ind k u,args))
 (count:nested_template_constructor_count declarations ind k args) :
 ∑ source, (t=tConstruct ind k u source) * (map trans source=args).
Proof.
 unfold nested_template_constructor_count in count.
 destruct(template_constructor declarations ind k) as [[rawmd rawcd]|] eqn:found; [|discriminate].
 destruct(nested_constructor_lookup_reflect translated _ _ _ _ found)
  as [md [body [cd [[declared block] <-]]]].
 destruct(nested_translated_block_data _ _ _ block) as [_ [_ npars]].
 rw npars nested_constructor_assumptions in count. apply Nat.eqb_eq in count.
 eapply nested_saturated_constructor_readback; [exact saturated| |exact count|exact decomposed].
 exact(nested_checked_constructor_signature _ _ _ _ _ declared).
Qed.
Lemma nested_case_constructor_reflect Γ ci p k u args brs raw
 (reduces:nested_template_reduct declarations (trans(tCase ci p (tConstruct ci.(ci_ind) k u args) brs))=Some raw) :
 ∥ ∑ result, positivity_step Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) result * (trans result=raw) ∥.
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 cbn [trans nested_template_reduction_guard] in guard.
 rw AstUtils.decompose_app_mkApps in guard; [reflexivity|]. cbn in guard.
 destruct(template_inductive declarations ci.(ci_ind)) as [[rawmd rawbody]|] eqn:lookup; [|discriminate].
 destruct(nested_inductive_lookup_reflect translated _ _ _ lookup) as [md [body [[declared block] erased_body]]].
 destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
 apply andb_and in guard as [front constructor_count]. apply andb_and in front as [front parameter_count].
 apply andb_and in front as [parameter_number universe].
 apply Nat.eqb_eq in parameter_number. apply Nat.eqb_eq in parameter_count.
 change (is_true(eqb (subst_instance p.(puinst) (nested_template_instance rawmd)) p.(puinst))) in universe.
 apply eqb_eq in universe. rw instance in universe.
 rw length_map npars in parameter_count. rw npars in parameter_number.
 unfold nested_template_constructor_count,template_constructor in constructor_count. rw lookup in constructor_count.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ erased_body) nth_error_map in constructor_count.
 destruct(nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|discriminate].
 cbn [option_map] in constructor_count. rw length_map npars nested_constructor_assumptions in constructor_count.
 apply Nat.eqb_eq in constructor_count.
 cbn [trans direct_positivity_reduct] in selected. rw lookup in selected.
 rw (template_translated_relevance _ _ _ _ _ _ erased_body) in selected.
 destruct body.(ind_relevance) eqn:relevant; [|discriminate].
 rw AstUtils.decompose_app_mkApps in selected; [reflexivity|]. cbn in selected. rw eqb_refl in selected.
 pose proof selected as computed.
 unfold direct_positivity_iota in computed.
 rw lookup /= (template_translated_inductive_constructors _ _ _ _ _ _ erased_body) nth_error_map found /= nth_error_map in computed.
 destruct(nth_error brs k) as [br|] eqn:branch; [|discriminate]. cbn [option_map] in computed.
 destruct(template_fields_context _ _ _ _ _ _) as [fields|] eqn:field_context; [|discriminate].
 pose proof(nested_fields_names_length _ _ _ _ _ _ _ field_context) as names.
 cbn [template_erased_branch] in names. rw length_map in names.
 change (#|br.(bcontext)|= #|abstract_block_context ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) (trans_local cd.(cstr_args))|) in names.
 unfold abstract_block_context in names. rw mapi_length trans_local_length in names.
 assert (arity:#|args|=(ci.(ci_npar)+context_assumptions cd.(cstr_args))%nat) by now rw parameter_number.
 assert (parameters:#|p.(pparams)|=context_assumptions md.(ind_params)).
 { rw parameter_count. exact(declared_minductive_ind_npars (wfΣ:=wfΣ) (proj1 declared)). }
 pose proof(nested_declared_iota_trans declarations ci p args brs md body cd br k rawmd rawbody
  block erased_body lookup found branch universe parameters arity names) as simulated.
 rw selected in simulated. injection simulated as same.
 apply sq. eexists; split; [|symmetry; exact same].
 eapply pos_iota; [exact(declared_inductive_lookup_gen(declared_inductive_to_gen (wfΣ:=wfΣ) declared))
 |exact relevant|exact found|exact branch|exact arity|exact parameter_count|
 exact(closed_cstr_branch_context_npars (wfΣ:=wfΣ) (conj declared found))|exact names].
Qed.
Lemma nested_case_reflect Γ ci p c brs raw
 (saturated:nested_head_saturated signature c)
 (recursive:forall rawc, nested_template_reduct declarations (trans c)=Some rawc ->
    ∥ ∑ result, positivity_step Σ Γ c result * (trans result=rawc) ∥)
 (reduces:nested_template_reduct declarations (trans(tCase ci p c brs))=Some raw) :
 ∥ ∑ result, positivity_step Σ Γ (tCase ci p c brs) result * (trans result=raw) ∥.
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 cbn [trans direct_positivity_reduct] in selected.
 destruct(template_inductive declarations ci.(ci_ind)) as [[rawmd rawbody]|] eqn:lookup; [|discriminate].
 destruct rawbody.(Ast.Env.ind_relevance) eqn:relevant; [|discriminate].
 destruct(AstUtils.decompose_app (trans c)) as [head args] eqn:shape.
 assert (fallback: nested_template_reduction_guard declarations (trans c) ->
  option_map (fun t => Ast.tCase ci (template_erased_predicate p) t (map template_erased_branch brs))
   (direct_positivity_reduct declarations (trans c))=Some raw ->
  ∥ ∑ result, positivity_step Σ Γ (tCase ci p c brs) result * (trans result=raw) ∥).
 { intros accepted ready. destruct(direct_positivity_reduct declarations (trans c)) as [next|] eqn:step; [|discriminate].
   assert(run:nested_template_reduct declarations (trans c)=Some next) by now unfold nested_template_reduct; rw accepted.
   destruct(recursive _ run) as [[result [stepped erased]]]. injection ready as <-.
   apply sq. exists(tCase ci p result brs). split.
   - destruct(nested_inductive_lookup_reflect translated _ _ _ lookup) as [md [body [[declared block] erased_body]]].
     eapply pos_step_case; [exact(declared_inductive_lookup_gen(declared_inductive_to_gen (wfΣ:=wfΣ) declared))| |exact stepped].
     now rw (template_translated_relevance _ _ _ _ _ _ erased_body) in relevant.
   - cbn[trans]; now rw erased. }
 cbn [trans nested_template_reduction_guard] in guard. rw shape in guard.
 destruct head; try solve [eapply fallback; eassumption].
 destruct(eqb_spec ind ci.(ci_ind)); [subst ind|discriminate].
 cbn in guard. rw lookup in guard. apply andb_and in guard as [_ full].
 destruct(nested_guarded_constructor_readback _ _ _ _ _ saturated shape full)
  as [source [-> erased]]. now apply nested_case_constructor_reflect.
Qed.
Lemma nested_projection_reflect Γ pr u params sort c raw
 (saturated:nested_head_saturated signature c)
 (recurse:forall answer, nested_template_reduct declarations (trans c)=Some answer ->
   ∥ ∑ result, positivity_step Σ Γ c result * (trans result=answer) ∥)
 (reduces:nested_template_reduct declarations (trans(tProj pr u params sort c))=Some raw) :
 ∥ ∑ result, positivity_step Σ Γ (tProj pr u params sort c) result * (trans result=raw) ∥.
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 cbn [trans nested_template_reduction_guard] in guard.
 cbn [trans direct_positivity_reduct] in selected.
 destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:spine. destruct head.
 all: try (destruct(direct_positivity_reduct declarations (trans c)) as [next|] eqn:step; [|discriminate];
   assert (substep:nested_template_reduct declarations (trans c)=Some next) by
    (unfold nested_template_reduct; now rw guard step);
   destruct(recurse _ substep) as [[result [source_step erased]]];
   apply sq; exists(tProj pr u params sort result); split;
   [now apply pos_step_proj|injection selected as <-; cbn [trans]; now rw erased]).
 - destruct(eqb_spec ind pr.(proj_ind)); [subst ind|discriminate].
   destruct idx; [|discriminate].
   destruct(nested_guarded_constructor_readback _ _ _ _ _ saturated spine guard)
     as [source [shape erased]]. subst c.
   cbn in selected. rw -erased nth_error_map in selected.
   destruct(nth_error source (pr.(proj_npars)+pr.(proj_arg))) as [argument|] eqn:found; [|discriminate].
   injection selected as <-. apply sq; exists argument; split; [now apply pos_proj|reflexivity].
 - destruct(template_trans_cofix_spine_inv _ _ _ _ spine)
     as [source [arguments [[shape definitions] erased]]]. subst c.
   rw -definitions trans_unfold_cofix in selected.
   destruct(unfold_cofix source idx) as [[narg body]|] eqn:unfolding; [|discriminate].
   injection selected as <-. apply sq; exists(tProj pr u params sort (mkApps body arguments)); split.
   + now apply pos_cofix_proj with (narg:=narg).
   + cbn [trans]. now rw trans_mkApps erased.
Qed.
Lemma nested_fix_reflect Γ ds idx args raw
 (saturated:forallb (fun a=>nested_head_saturated signature a.(aa_arg)) args)
 (recurse:forall n a rawarg, nth_error args n=Some a ->
   nested_template_reduct declarations (trans a.(aa_arg))=Some rawarg ->
   ∥ ∑ result, positivity_step Σ Γ a.(aa_arg) result * (trans result=rawarg) ∥)
 (reduces:nested_template_reduct declarations (trans(mkApps (tFix ds idx) args))=Some raw) :
 ∥ ∑ result, positivity_step Σ Γ (mkApps(tFix ds idx) args) result * (trans result=raw) ∥.
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 rw trans_mkApps direct_positivity_reduct_fix /direct_positivity_fix trans_fix_relevance trans_unfold_fix in selected.
 fold(fix_recursive_relevance ds idx) in selected.
 destruct(fix_recursive_relevance ds idx) as [[|]|] eqn:relevance;
 destruct(unfold_fix ds idx) as [[narg body]|] eqn:unfolding; cbn [option_map fst snd] in selected; try discriminate.
 rw nth_error_map in selected.
 destruct(nth_error args narg) as [a|] eqn:chosen; cbn [option_map fst snd] in selected; try discriminate.
 rw trans_mkApps in guard.
 assert (nonempty:args<>[]) by (intro empty; subst args; destruct narg; discriminate).
 assert (guarded:
   match AstUtils.decompose_app (trans a.(aa_arg)) with
   | (Ast.tConstruct ind k _,arguments)=>nested_template_constructor_count declarations ind k arguments
   | _ => nested_template_reduction_guard declarations (trans a.(aa_arg)) end).
 { destruct args as [|a0 args]; [contradiction|].
   change (nested_template_reduction_guard declarations
     (Ast.tApp (Ast.tFix (map template_erased_definition ds) idx)
       (map (fun a=>trans a.(aa_arg)) (a0::args)))=true) in guard.
   cbn [nested_template_reduction_guard] in guard.
   rw trans_fix_relevance trans_unfold_fix in guard. fold(fix_recursive_relevance ds idx) in guard.
   assert(chosen_raw:nth_error (map (fun a=>trans a.(aa_arg)) (a0::args)) narg=Some(trans a.(aa_arg))) by now rw nth_error_map chosen.
   rw relevance unfolding in guard. cbn [option_map fst snd] in guard. rw chosen_raw in guard. cbn [option_map fst snd] in guard.
   destruct(AstUtils.decompose_app (trans a.(aa_arg))) as [head arguments]. destruct head; try exact guard.
   all: rw direct_positivity_select_nth chosen_raw /= in guard; exact guard. }
 destruct(AstUtils.decompose_app (trans a.(aa_arg))) as [head arguments] eqn:decomposed.
 destruct head; try (cbn [fst] in selected).
 all: lazymatch type of selected with
 | context [direct_positivity_select _ _ _] =>
   rw direct_positivity_select_nth nth_error_map chosen /= in selected;
   destruct(direct_positivity_reduct declarations (trans a.(aa_arg))) as [next|] eqn:step;
   [|discriminate];
   assert(run:nested_template_reduct declarations (trans a.(aa_arg))=Some next) by
     (unfold nested_template_reduct; now rw guarded step);
   destruct(recurse _ _ _ chosen run) as [[result [source_step erased]]];
   destruct(nth_error_split_at args narg a chosen) as [split_args length];
   injection selected as <-; apply sq;
   exists(mkApps(tFix ds idx) (firstn narg args ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) result :: skipn (S narg) args));
   split; [rw {1}split_args; eapply pos_fix_arg; eassumption|
     cbn [trans]; rw trans_mkApps map_app firstn_map /= skipn_map erased; reflexivity]
 | _ => idtac
 end.
 assert(argument:nested_head_saturated signature a.(aa_arg)).
 { pose proof(forallb_nth_error _ _ narg saturated) as valid. now rw chosen in valid. }
 destruct(nested_guarded_constructor_readback _ _ _ _ _ argument decomposed guarded)
   as [source [shape erased]].
 injection selected as <-. apply sq. exists(mkApps body args). split.
 - eapply pos_fix; [exact relevance|exact unfolding|].
   unfold is_constructor. rw nth_error_map chosen /=. change(isConstruct_app a.(aa_arg)=true). now rw shape.
 - now rw trans_mkApps.
Qed.
Theorem nested_positivity_reduct_reflect t : forall Γ raw,
 nested_head_saturated signature t ->
 nested_template_reduct declarations (trans t)=Some raw ->
 ∥ ∑ result, positivity_step Σ Γ t result * (trans result=raw) ∥.
Proof.
 induction t as [t ih] using(well_founded_induction(well_founded_ltof term size)).
 intros Γ raw saturated reduces.
 destruct(fix_spine t) eqn:fixhead.
 - unfold fix_spine in fixhead. destruct(decompose_app t) as [head args] eqn:spine.
   destruct head; try discriminate fixhead.
   pose proof(decompose_app_inv spine) as shape. subst t.
   rw nested_head_saturated_spine in saturated. apply andb_and in saturated as [_ arguments].
   eapply nested_fix_reflect; [exact arguments| |exact reduces].
   intros n a answer chosen step. eapply ih; [| |exact step].
   + unfold ltof. rw size_mkApps. pose proof(nth_error_size (annot_size size) chosen).
     unfold annot_size in *. lia.
   + pose proof(forallb_nth_error _ _ n arguments) as valid. now rw chosen in valid.
 - destruct t as [n|name|e args|s|na sa sb A B|na sa sb A B b|na sb b A body B|
      na sa sb A B f a|kn inst|ind inst args|ind k inst args|ci p c brs|
      pr inst pars s c|ds idx|ds idx|prim].
   all: try (cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct] in reduces; discriminate).
   + cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct] in reduces.
     injection reduces as <-. apply sq. exists(subst10 b body). split; [apply pos_zeta|now rw trans_subst].
   + rw fix_spine_app in fixhead. cbn [nested_head_saturated] in saturated.
     apply andb_and in saturated as [sf sa0].
     destruct(isLambda f) eqn:lambda.
     * destruct f; try discriminate lambda.
       cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct Ast.mkApps] in reduces.
       injection reduces as <-. apply sq. eexists; split; [apply pos_beta|now rw trans_subst].
     * cbn [trans] in reduces.
       rw (nested_reduct_app declarations (trans f) [trans a]
         ltac:(now rw direct_positivity_fix_head_trans) (direct_positive_ordinary_head f lambda)) in reduces.
       destruct(nested_template_reduct declarations (trans f)) as [next|] eqn:step; [|discriminate].
       destruct(ih f ltac:(unfold ltof; cbn; lia) Γ _ sf step) as [[result [source_step erased]]].
       injection reduces as <-. apply sq. exists(tApp na sa sb A B result a). split;
         [now apply pos_step_app|cbn[trans]; now rw erased].
   + cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct] in reduces.
     destruct(template_lookup declarations kn) as [[rawcb|rawmd]|] eqn:lookup; try discriminate.
     destruct(nested_lookup_reflect translated _ _ lookup) as [[cb|md] [found translated_decl]];
       [|cbn [trans_global_decl] in translated_decl; destruct(trans_minductive_body kn md); discriminate].
     cbn [trans_global_decl] in translated_decl. injection translated_decl as <-.
     change (option_map (subst_instance inst) (option_map trans cb.(cst_body))=Some raw) in reduces.
     destruct cb.(cst_body) as [body|] eqn:defined; [|discriminate]. injection reduces as <-.
     assert(declared:declared_constant Σ kn cb) by now apply declared_constant_from_gen.
     apply sq. exists(subst_instance inst body). split.
     * eapply pos_delta; [exact found|exact defined|exact(declared_constant_closed_body _ _ _ _ wfΣ declared defined)].
     * now rw trans_subst_instance.
   + destruct args; discriminate reduces.
   + destruct args; discriminate reduces.
   + cbn [nested_head_saturated] in saturated. apply andb_and in saturated as [front _].
     apply andb_and in front as [_ scrutinee]. eapply nested_case_reflect; [exact scrutinee| |exact reduces].
     intros answer step. eapply ih; [unfold ltof; cbn; lia|exact scrutinee|exact step].
   + eapply nested_projection_reflect; [exact saturated| |exact reduces].
     intros answer step. eapply ih; [unfold ltof; cbn; lia|exact saturated|exact step].
   + destruct prim as [tag value]. destruct value; discriminate reduces.
Qed.
End StructuralReflection.

(** * TemplateNestedPositivityReductionSimulation *)

Set Default Goal Selector "1".
(** The structural reduction guard preserves reductions of typed inputs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICCases PCUICEquality PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICBranchInstantiation.
Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectPositivity TemplateDirectPositivityReduction TemplateDirectPositivityReflection PCUICNestedPositivitySpec TemplateNestedPositivityChecker.
Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment
 TemplateConversionHeadReduction TemplateConversionCase TemplateConversionSimulation.
Local Open Scope type_scope.
Lemma nested_reduction_guard_fix declarations ds idx args narg body
 (relevant:template_fix_relevance ds idx=Some Relevant)
 (unfolded:template_unfold false ds idx=Some(narg,body)) :
 nested_template_reduction_guard declarations (Ast.mkApps (Ast.tFix ds idx) args)=
 match nth_error args narg with
 | Some arg => match AstUtils.decompose_app arg with
   | (Ast.tConstruct ind k _,arguments) => nested_template_constructor_count declarations ind k arguments
   | _ => match direct_positivity_select (nested_template_reduction_guard declarations) args narg with
     | Some valid => valid | None => true end end
 | None => true end.
Proof.
 destruct args as [|a args].
 - destruct narg; reflexivity.
 - cbn[Ast.mkApps nested_template_reduction_guard]. now rw relevant unfolded.
Qed.

Lemma nested_reduction_guard_fix_trans declarations mfix idx args narg fn
 (relevant:fix_recursive_relevance mfix idx=Some Relevant)
 (unfolded:unfold_fix mfix idx=Some(narg,fn)) :
 nested_template_reduction_guard declarations (trans(mkApps(tFix mfix idx) args))=
 match nth_error args narg with
 | Some a => match AstUtils.decompose_app (trans a.(aa_arg)) with
   | (Ast.tConstruct ind k _,arguments) => nested_template_constructor_count declarations ind k arguments
   | _ => nested_template_reduction_guard declarations (trans a.(aa_arg)) end
 | None => true end.
Proof.
 rw trans_mkApps. cbn[trans].
 rw (nested_reduction_guard_fix declarations (map template_erased_definition mfix) idx
   (map (fun a => trans a.(aa_arg)) args) narg (trans fn)
   (ltac:(rw trans_fix_relevance; exact relevant))
   (ltac:(now rw trans_unfold_fix unfolded))).
 rw nth_error_map direct_positivity_select_nth nth_error_map.
 destruct(nth_error args narg) as [a|]; cbn; [|reflexivity].
 destruct(AstUtils.decompose_app(trans a.(aa_arg))) as [head actual].
 destruct head; reflexivity.
Qed.

Section Simulation.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext}
 (wfΣ:wf Σ) {declarations:Ast.Env.global_declarations}
 (view:template_environment_view Σ declarations).

Lemma nested_typed_constructor_count Γ ind k u args T
 (typed:typing Σ Γ (tConstruct ind k u args) T) :
 nested_template_constructor_count declarations ind k (map trans args)=true.
Proof.
 destruct(inversion_tConstruct_decl (wfΣ:=wfΣ) typed)
   as [md [body [cd [declared consistent]]]].
 pose proof(nested_typed_head_saturated wfΣ typed) as saturated.
 cbn[nested_head_saturated] in saturated.
 apply andb_and in saturated as [count _].
 pose proof(nested_checked_constructor_signature wfΣ _ (nested_declared_signature_models wfΣ)
   ind k md body cd declared) as arity.
 unfold nested_head_count in count. rw arity in count.
 destruct(template_view_constructor _ _ view _ _ _ _ _ declared)
   as [rawmd [rawbody [[block body_trans] found]]].
 unfold nested_template_constructor_count,template_constructor.
 rw found (template_translated_inductive_constructors _ _ _ _ _ _ body_trans)
   nth_error_map (proj2 declared). cbn[option_map].
 destruct(nested_translated_block_data _ _ _ block) as [_ [_ npars]].
 rw npars nested_constructor_assumptions length_map. exact count.
Qed.

Lemma nested_typed_iota_guard Γ ci p k u args brs T
 (typed:typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T) :
 nested_template_reduction_guard declarations
   (trans(tCase ci p (tConstruct ci.(ci_ind) k u args) brs))=true.
Proof.
 destruct(ComputationalSoundness.annotated_case_parts typed)
   as [ps [md [body [declared [returned [scrutinee [side branches]]]]]]].
 pose proof(nested_typed_constructor_count _ _ _ _ _ _ scrutinee) as count.
 destruct(inversion_tConstruct_decl (wfΣ:=wfΣ) scrutinee)
   as [md' [body' [cd [constructor consistent]]]].
 destruct(declared_inductive_inj
   (declared_inductive_to_gen (wfΣ:=wfΣ) declared)
   (declared_inductive_to_gen (wfΣ:=wfΣ) (proj1 constructor))) as [same_md same_body]. subst md' body'.
 destruct(template_view_constructor _ _ view _ _ _ _ _ constructor)
   as [rawmd [rawbody [[block body_trans] found]]].
 pose proof(template_case_parameters wfΣ declared side) as parameters.
 pose proof(ctx_inst_length parameters) as parameter_count.
 rw context_assumptions_rev context_assumptions_subst_instance
   -(declared_minductive_ind_npars (wfΣ:=wfΣ) (proj1 declared)) in parameter_count.
 assert(npars:ci.(ci_npar)=md.(ind_npars)) by (destruct side; symmetry; assumption).
 assert(instance:subst_instance p.(puinst) (abstract_ind_instance md)=p.(puinst)).
 { apply (subst_instance_id_mdecl Σ _ md). destruct side; assumption. }
 destruct(nested_translated_block_data _ _ _ block) as [_ [raw_instance raw_npars]].
 cbn[trans nested_template_reduction_guard].
 rw AstUtils.decompose_app_mkApps; [reflexivity|].
 unfold TemplateNestedPositivityChecker.nested_template_instance in raw_instance.
 rw found raw_npars raw_instance count.
 cbn[template_erased_predicate Ast.puinst Ast.pparams].
 rw npars instance length_map parameter_count !Nat.eqb_refl eqb_refl. reflexivity.
Qed.
Theorem nested_typed_reduction_guard Γ t u (step:positivity_step Σ Γ t u) :
 forall T, typing Σ Γ t T -> nested_template_reduction_guard declarations (trans t)=true.
Proof.
 induction step; intros result_type typed.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact(nested_typed_iota_guard _ _ _ _ _ _ _ _ typed).
 - cbn[trans]. rw trans_mkApps. cbn[trans nested_template_reduction_guard].
   rw AstUtils.decompose_app_mkApps; reflexivity.
 - destruct(annotated_projection_inversion typed)
     as [md [body [cd [pd [declared [consistent [scrutinee rest]]]]]]].
   cbn[trans nested_template_reduction_guard].
   rw AstUtils.decompose_app_mkApps; [reflexivity|].
   exact(nested_typed_constructor_count _ _ _ _ _ _ scrutinee).
 - rw (nested_reduction_guard_fix_trans _ _ _ _ _ _ e e0).
   unfold is_constructor in e1. rw nth_error_map in e1.
   destruct(nth_error args narg) as [a|] eqn:selected; [|discriminate].
   destruct(positivity_spine_argument _ _ _ _ _ _ typed selected) as [argument sorted].
   cbn[option_map] in e1. destruct a as [na sa sb A B a].
   cbn[aa_arg] in *. destruct a; try discriminate e1.
   cbn[trans]. rw AstUtils.decompose_app_mkApps; [reflexivity|].
   exact(nested_typed_constructor_count _ _ _ _ _ _ argument).
 - assert(selected:nth_error (pre++a::suffix) narg=Some a).
   { rw -e1 (nth_error_app_ge pre (a::suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
   destruct(positivity_spine_argument _ _ _ _ _ _ typed selected) as [argument sorted].
   pose proof(direct_positivity_step_trans wfΣ view _ _ _ step _ argument) as reduced.
   pose proof(direct_positivity_reduct_nonvalue _ _ _ reduced) as nonvalue.
   rw (nested_reduction_guard_fix_trans _ _ _ _ _ _ e e0) selected.
   destruct(AstUtils.decompose_app(trans a.(aa_arg))) as [head actual] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(IHstep _ argument).
 - cbn[trans]. rw nested_reduction_guard_app.
   + now rw direct_positivity_fix_head_trans.
   + pose proof(direct_positivity_trans_nonempty f) as nonempty.
     destruct f; cbn[trans] in *; try exact I;
       try (exfalso; eapply lambda_no_step; exact step).
     * destruct(trans f3); cbn in *; try exact I. destruct args; exact I.
     * destruct args; exact I.
     * destruct args; exact I.
     * destruct prim as [tag value]; destruct value; exact I.
   + exact(IHstep _ (annotated_app_head typed)).
 - destruct(ComputationalSoundness.annotated_case_parts typed)
     as [ps [md [body [declared [returned [scrutinee [side branches]]]]]]].
   pose proof(direct_positivity_step_trans wfΣ view _ _ _ step _ scrutinee) as reduced.
   pose proof(direct_positivity_reduct_nonvalue _ _ _ reduced) as nonvalue.
   cbn[trans nested_template_reduction_guard].
   destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(IHstep _ scrutinee).
 - destruct(annotated_projection_inversion typed)
     as [md [body [cd [pd [declared [consistent [scrutinee rest]]]]]]].
   pose proof(direct_positivity_step_trans wfΣ view _ _ _ step _ scrutinee) as reduced.
   pose proof(direct_positivity_reduct_nonvalue _ _ _ reduced) as nonvalue.
   cbn[trans nested_template_reduction_guard].
   destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(IHstep _ scrutinee).
Qed.

Theorem nested_positivity_step_trans Γ t u (step:positivity_step Σ Γ t u)
 T (typed:typing Σ Γ t T) :
 nested_template_reduct declarations (trans t)=Some(trans u).
Proof.
 unfold nested_template_reduct. rw (nested_typed_reduction_guard _ _ _ step _ typed).
 exact(direct_positivity_step_trans wfΣ view _ _ _ step _ typed).
Qed.
(** On typed input, the guarded and ordinary reducers agree even when no
    step is available. Symbolic fields use the separate reflection theorem. *)
Theorem nested_typed_reduct_agrees (hInj:Property1 Σ) Γ t T (typed:typing Σ Γ t T) :
 nested_template_reduct declarations (trans t)=direct_positivity_reduct declarations (trans t).
Proof.
 destruct(direct_positivity_reduct declarations (trans t)) as [raw|] eqn:selected.
 - destruct(direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed selected)
     as [[next [step erased]]].
   rw (nested_positivity_step_trans _ _ _ step _ typed) erased. reflexivity.
 - unfold nested_template_reduct. rw selected.
   now destruct nested_template_reduction_guard.
Qed.
End Simulation.

(** * TemplateNestedPositivityStructuralSimulation *)

(** Exact forward simulation for symbolic positivity steps whose existing
    reduction guard passes. No typing judgment is required for the source.
    Combined with saturated readback, this characterizes guarded execution;
    it does not assert that the guard passes on every symbolic term. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICPositivityReduction PCUICGuardSpecification.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectPositivity TemplateDirectPositivityReduction TemplateDirectPositivityReflection PCUICNestedPositivitySpec TemplateNestedPositivityChecker.
Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment
 TemplateConversionHeadReduction TemplateConversionCase TemplateConversionSimulation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_erased_nonvalue t : Prop :=
 match fst(AstUtils.decompose_app t) with Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => False | _=>True end.
Lemma nested_erased_nonvalue_apps f args : nested_erased_nonvalue(Ast.mkApps f args)=nested_erased_nonvalue f.
Proof. destruct f,args; reflexivity. Qed.
Lemma nested_step_erased_nonvalue Σ Γ t u (step:positivity_step Σ Γ t u) :
 nested_erased_nonvalue(trans t).
Proof.
 induction step; cbn[trans]; try exact I.
 - rw trans_mkApps. cbn[trans]. rw nested_erased_nonvalue_apps. exact I.
 - rw trans_mkApps. cbn[trans]. rw nested_erased_nonvalue_apps. exact I.
 - rw nested_erased_nonvalue_apps. exact IHstep.
Qed.
Lemma nested_step_erased_app_shape Σ Γ f f' (step:positivity_step Σ Γ f f') :
 match trans f with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _=>True end.
Proof.
 pose proof(direct_positivity_trans_nonempty f) as nonempty.
 destruct f; cbn[trans] in *; try exact I;
   try(exfalso;eapply lambda_no_step;exact step).
 - destruct(trans f3); cbn in *; try exact I. destruct args; exact I.
 - destruct args; exact I.
 - destruct args; exact I.
 - destruct prim as [tag value]; destruct value; exact I.
Qed.

Section Simulation.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Let view:=template_completed_environment_view wfΣ declarations translated.
Theorem nested_structural_step_trans Γ t u (step:positivity_step Σ Γ t u) :
 nested_template_reduction_guard declarations (trans t)=true ->
 direct_positivity_reduct declarations (trans t)=Some(trans u).
Proof.
 induction step; intro guard.
 - cbn[trans direct_positivity_reduct Ast.mkApps]. now rw trans_subst.
 - cbn[trans direct_positivity_reduct]. now rw trans_subst.
 - cbn[trans direct_positivity_reduct].
   rw(template_view_constant _ _ view _ _ (declared_constant_from_gen e)).
   cbn[trans_constant_body Ast.Env.cst_body]. rw e0 /= trans_subst_instance. reflexivity.
 - assert(declared:declared_inductive Σ ci.(ci_ind) mdecl idecl).
   { apply declared_inductive_from_gen. exact(lookup_inductive_declared _ _ _ _ e). }
   destruct(template_declared_inductive wfΣ translated declared) as [rawmd [rawbody [[block body] lookup]]].
   pose proof guard as constraints. cbn[trans nested_template_reduction_guard] in constraints.
   rw AstUtils.decompose_app_mkApps in constraints; [reflexivity|]. rw lookup in constraints.
   cbn in constraints.
   apply andb_and in constraints as [front count]. apply andb_and in front as [front params].
   apply andb_and in front as [npars universe].
   change(is_true(eqb (subst_instance p.(puinst)(nested_template_instance rawmd)) p.(puinst))) in universe.
   apply eqb_eq in universe.
   destruct(nested_translated_block_data _ _ _ block) as [_ [instance _]]. rw instance in universe.
   assert(parameters:#|p.(pparams)|=context_assumptions mdecl.(ind_params)).
   { rw e4. exact(declared_minductive_ind_npars (wfΣ:=wfΣ)(proj1 declared)). }
   cbn[trans direct_positivity_reduct]. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e0.
   rw AstUtils.decompose_app_mkApps; [reflexivity|]. rw /= eqb_refl.
   eapply(nested_declared_iota_trans declarations ci p args brs mdecl idecl cdecl br k rawmd rawbody); eassumption.
 - cbn[trans]. rw trans_mkApps. cbn[trans direct_positivity_reduct].
   rw AstUtils.decompose_app_mkApps; [reflexivity|]. rw /= trans_unfold_cofix e /=. now rw trans_mkApps.
 - cbn[trans direct_positivity_reduct]. rw AstUtils.decompose_app_mkApps; [reflexivity|].
   rw /= eqb_refl /= nth_error_map e. reflexivity.
 - eapply direct_positivity_step_fix; eassumption.
 - eapply direct_positivity_step_fix_arg; try eassumption. apply IHstep.
   assert(selected:nth_error(pre++a::suffix) narg=Some a).
   { rw -e1 (nth_error_app_ge pre (a::suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
   rw(nested_reduction_guard_fix_trans _ _ _ _ _ _ e e0) selected in guard.
   pose proof(nested_step_erased_nonvalue _ _ _ _ step) as nonvalue.
   unfold nested_erased_nonvalue in nonvalue.
   destruct(AstUtils.decompose_app(trans a.(aa_arg))) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; exact guard.
 - eapply direct_positivity_step_app; [exact e|exact step|]. apply IHstep.
   cbn[trans] in guard. rw nested_reduction_guard_app in guard.
   + now rw direct_positivity_fix_head_trans.
   + exact(nested_step_erased_app_shape _ _ _ _ step).
   + exact guard.
 - assert(declared:declared_inductive Σ ci.(ci_ind) mdecl idecl).
   { apply declared_inductive_from_gen. exact(lookup_inductive_declared _ _ _ _ e). }
   destruct(template_declared_inductive wfΣ translated declared) as [rawmd [rawbody [[block body] lookup]]].
   pose proof(nested_step_erased_nonvalue _ _ _ _ step) as nonvalue.
   unfold nested_erased_nonvalue in nonvalue.
   assert(child_guard:nested_template_reduction_guard declarations(trans c)=true).
   { cbn[trans nested_template_reduction_guard] in guard.
     destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
     cbn[fst] in nonvalue. destruct head; try contradiction; exact guard. }
   specialize(IHstep child_guard).
   cbn[trans direct_positivity_reduct]. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e0.
   destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; now rw IHstep.
 - pose proof(nested_step_erased_nonvalue _ _ _ _ step) as nonvalue.
   unfold nested_erased_nonvalue in nonvalue.
   assert(child_guard:nested_template_reduction_guard declarations(trans c)=true).
   { cbn[trans nested_template_reduction_guard] in guard.
     destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
     cbn[fst] in nonvalue. destruct head; try contradiction; exact guard. }
   specialize(IHstep child_guard).
   cbn[trans direct_positivity_reduct].
   destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; now rw IHstep.
Qed.
Corollary nested_guarded_structural_step_trans Γ t u (step:positivity_step Σ Γ t u)
 (guard:nested_template_reduction_guard declarations(trans t)=true) :
 nested_template_reduct declarations(trans t)=Some(trans u).
Proof.
 unfold nested_template_reduct. rw guard.
 exact(nested_structural_step_trans _ _ _ step guard).
Qed.

Theorem nested_structural_reduct_iff signature
 (models:nested_signature_models Σ signature) Γ t raw
 (saturated:nested_head_saturated signature t) :
 nested_template_reduct declarations(trans t)=Some raw <->
 (nested_template_reduction_guard declarations(trans t)=true /\
  ∥ ∑ u, positivity_step Σ Γ t u * (trans u=raw) ∥).
Proof.
 split.
 - intro reduced. split.
   + exact (nested_reduct_unfold _ _ _ reduced).1.
   + exact(nested_positivity_reduct_reflect wfΣ translated signature models t Γ raw saturated reduced).
 - intros [guard [[u [step erased]]]]. rw -erased.
   exact(nested_guarded_structural_step_trans _ _ _ step guard).
Qed.
End Simulation.
