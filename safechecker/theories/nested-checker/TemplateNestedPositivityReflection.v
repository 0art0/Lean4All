(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityUniformReflection *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
  TemplateConversionEnvironmentModel TemplateDirectPositivity
 PCUICNestedPositivitySpec TemplateNestedPositivityChecker.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionSimulations TemplateDirectPositivity.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConstructorReadback TemplateBlockReadback TemplateConversionAgreements.
From MetaRocq.PCUIC Require PCUICAstUtils PCUICNestedPositivity PCUICTelescopeWf PCUICAnnotatedSpine PCUICGuardSpecification PCUICCaseInstantiation PCUICLiftSubst PCUICClosed PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICCases PCUICSize PCUICAnnotatedProjection PCUICEquality PCUICBranchInstantiation.
From Stdlib Require Lia ssreflect ssrbool Wf_nat Relation_Operators Wellfounded.Transitive_Closure.
From MetaRocq.Template Require Ast AstUtils.
From Equations Require Equations.
From Equations.Prop Require DepElim.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateOccurrence.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalComplete PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
Import TemplateConversionEnvironment.
Local Open Scope type_scope.

(** Erasure forgets root lifts (TO_REVIEW.md, 56). *)
Lemma nested_up_of_trans p r : up_of p r -> trans r = trans p.
Proof. induction 1; [reflexivity|exact IHup_of|exact IHup_of]. Qed.
Section TypedUniformReduction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (view : template_positivity_view Σ declarations).

Lemma nested_uniform_reduction_trans a b c :
 nested_uniform_reduction declarations a b -> nested_uniform_reduction declarations b c ->
 nested_uniform_reduction declarations a c.
Proof.
 induction 1 as [a|a next b step rest ih]; intros last; [exact last|].
 eapply nur_step; [exact step|exact (ih last)].
Qed.

Lemma nested_positivity_reduction_typing Γ t u (reduces : positivity_reduction Σ Γ t u) :
 forall T, typing Σ Γ t T -> typing Σ Γ u T.
Proof.
 induction reduces as [t|t next u step rest ih]; intros T typed; [exact typed|].
 exact (ih T (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ typed).1).
Qed.
Theorem nested_uniform_reduction_simulate Γ t result
 (reduces : positivity_reduction Σ Γ t result) :
 forall T, typing Σ Γ t T ->
 nested_uniform_reduction declarations (trans t) (trans result).
Proof.
 induction reduces as [t|t next result step rest ih]; intros T typed.
 - constructor.
 - pose proof (direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ typed) as simulated.
   pose proof (ih T (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ typed).1) as tail.
   revert simulated. destruct (positivity_drop step); intro simulated.
   + rewrite <- simulated. exact tail.
   + eapply nur_step; [exact simulated|exact tail].
Qed.

Theorem nested_up_reduct_simulate Γ t result (reduces : up_reduct Σ Γ t result) :
 forall T, typing Σ Γ t T ->
 nested_uniform_reduction declarations (trans t) (trans result) * ∑ U, typing Σ Γ result U.
Proof.
 induction reduces as [a b red|s s' a b red ih|upT s' a b red ih|a b c ab ihab bc ihbc]; intros T typed.
 - split; [exact (nested_uniform_reduction_simulate _ _ _ red _ typed)|].
   exists T. exact (nested_positivity_reduction_typing _ _ _ red _ typed).
 - exact (ih _ (PCUICConversionBoundary.inversion_tUp typed).1).
 - destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
     as (na0&sA0&sB0&A0&B0&s0&sT0&sU0&_&body&_).
   exact (ih _ body).
 - destruct (ihab T typed) as [first [U typedb]]. destruct (ihbc U typedb) as [second last].
   split; [exact (nested_uniform_reduction_trans _ _ _ first second)|exact last].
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
Import TemplateConversionReduction TemplateConversionSpine.

(** Erasure forgets lifts, so the raw head and arguments are read through
    [template_origin_parts]; saturation bounds the arguments below the head
    by its signature count, and an exact count leaves no application. *)
Lemma nested_saturated_origin_inductive signature t ind u pre expected :
 nested_head_saturated signature t -> signature ind None = Some expected ->
 template_origin_parts t = (Ast.tInd ind u, pre) ->
 (expected <= #|pre|) * (#|pre| = expected -> (source_surface_core t = tInd ind u pre)).
Proof.
 revert pre. induction t; intros pre saturated signature_count parts;
  cbn [template_origin_parts nested_head_saturated source_surface_core trans] in *;
  try discriminate.
 all: try exact (IHt pre saturated signature_count parts).
 all: try exact (IHt2 pre saturated signature_count parts).
 all: try (destruct (template_origin_parts t3) as [h pre'] eqn:inner;
   injection parts as -> <-; apply andb_true_iff in saturated as [saturated _];
   destruct (IHt3 pre' saturated signature_count eq_refl) as [bound _];
   rewrite length_app; cbn; split; [lia|intro; lia]).
 all: try (injection parts as -> -> <-; apply andb_true_iff in saturated as [count _];
   unfold nested_head_count in count; rewrite signature_count in count; apply Nat.eqb_eq in count;
   split; [lia|reflexivity]).
 all: match goal with |- context [tPrim ?q] => destruct q as [tag value]; destruct value; cbn in parts; discriminate end.
Qed.

Lemma nested_saturated_origin_constructor signature t ind c u pre expected :
 nested_head_saturated signature t -> signature ind (Some c) = Some expected ->
 template_origin_parts t = (Ast.tConstruct ind c u, pre) ->
 (expected <= #|pre|) * (#|pre| = expected -> (source_surface_core t = tConstruct ind c u pre)).
Proof.
 revert pre. induction t; intros pre saturated signature_count parts;
  cbn [template_origin_parts nested_head_saturated source_surface_core trans] in *;
  try discriminate.
 all: try exact (IHt pre saturated signature_count parts).
 all: try exact (IHt2 pre saturated signature_count parts).
 all: try (destruct (template_origin_parts t3) as [h pre'] eqn:inner;
   injection parts as -> <-; apply andb_true_iff in saturated as [saturated _];
   destruct (IHt3 pre' saturated signature_count eq_refl) as [bound _];
   rewrite length_app; cbn; split; [lia|intro; lia]).
 all: try (injection parts as -> -> -> <-; apply andb_true_iff in saturated as [count _];
   unfold nested_head_count in count; rewrite signature_count in count; apply Nat.eqb_eq in count;
   split; [lia|reflexivity]).
 all: match goal with |- context [tPrim ?q] => destruct q as [tag value]; destruct value; cbn in parts; discriminate end.
Qed.

Lemma nested_origin_decompose t :
 AstUtils.decompose_app (trans t) =
 (fst (template_origin_parts t), map trans (snd (template_origin_parts t))).
Proof.
 destruct (template_origin_parts_spec t) as [head rebuilt]. rewrite rebuilt.
 apply AstUtils.decompose_app_mkApps. rewrite head. reflexivity.
Qed.

Lemma nested_saturated_inductive_readback signature t ind u rawargs expected :
 nested_head_saturated signature t -> signature ind None = Some expected -> #|rawargs|=expected ->
 AstUtils.decompose_app (trans t) = (Ast.tInd ind u,rawargs) ->
 ∑ args, (source_surface_core t=tInd ind u args) * (map trans args=rawargs).
Proof.
 intros saturated signature_count rawcount decomposed.
 rewrite nested_origin_decompose in decomposed.
 destruct (template_origin_parts t) as [h pre] eqn:parts. cbn in decomposed.
 injection decomposed as -> arguments. subst rawargs. rewrite length_map in rawcount.
 exists pre. split; [|reflexivity].
 exact (snd (nested_saturated_origin_inductive signature t ind u pre expected saturated signature_count parts) rawcount).
Qed.
Lemma nested_saturated_constructor_readback signature t ind c u rawargs expected :
 nested_head_saturated signature t -> signature ind (Some c) = Some expected -> #|rawargs|=expected ->
 AstUtils.decompose_app (trans t) = (Ast.tConstruct ind c u,rawargs) ->
 ∑ args, (source_surface_core t=tConstruct ind c u args) * (map trans args=rawargs).
Proof.
 intros saturated signature_count rawcount decomposed.
 rewrite nested_origin_decompose in decomposed.
 destruct (template_origin_parts t) as [h pre] eqn:parts. cbn in decomposed.
 injection decomposed as -> arguments. subst rawargs. rewrite length_map in rawcount.
 exists pre. split; [|reflexivity].
 exact (snd (nested_saturated_origin_constructor signature t ind c u pre expected saturated signature_count parts) rawcount).
Qed.

(** * TemplateNestedPositivityAbstractionReflection *)

(** Reflect successful raw constructor abstraction to PCUIC. Original
    constructor types and parameter arguments must be typed in the source
    environment; the abstracted marker need not be declared there. *)
Import PCUICGlobalEnv PCUICPositivityReduction.
Import TemplateDirectPositivity PartialFixpoint.
Import Equations.
Import DepElim.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity PCUICTelescopeWf PCUICAnnotatedSpine.
Import PCUICNormalInjectivity PCUICNormalCertificate.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateDirectPositivity PCUICNestedPositivitySpec TemplateNestedPositivityChecker.
Import Util Partial PFix.
Export TemplateDirectPositivity.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.

Lemma nested_root_not_up t :
 match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end ->
 match t with tUp _ _ _ => False | _ => True end.
Proof. destruct t; intro root; first [exact I|contradiction]. Qed.

Lemma nested_trans_lambda_inv t na A body :
 match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end -> trans t = Ast.tLambda na A body ->
 ∑ sa sb C D b, (t = tLambda na sa sb C D b) * (trans C = A) * (trans b = body).
Proof.
 intros root. destruct t; cbn [trans]; try discriminate; try contradiction.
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
Import TemplateDirectPositivity PartialFixpoint.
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

(* The body of a typed arity lift is typed at its stored arity. *)
Lemma nested_typed_upA_body {cf:checker_flags}{gc:GuardChecker}{Σ:global_env_ext}{Γ T s' f X} :
 typing Σ Γ (tUpA T s' f) X -> typing Σ Γ f T.
Proof.
 intro typed.
 destruct(PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
   as (?&?&?&?&?&?&?&?&_&hf&_). exact hf.
Qed.

Section Typed.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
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
 |parameters Γ t next output reduction rest
 |parameters Γ s s' A A' rest |
 parameters Γ upT ups upf upf' rest].
 - apply nra_closed. now rw no_ind_occ_trans.
 - cbn[trans]. rw -skipn_map. eapply nra_recursive.
   + apply AstUtils.decompose_app_mkApps. reflexivity.
   + rw firstn_map. apply All2_map.
     pose proof(All2_All_mix_left (All_firstn (n:=nrec) (nested_inductive_arguments typed)) uniform) as paired.
     eapply All2_impl; [exact paired|]. intros a b [[U valid] [r [reduced up]]].
     have erased := nested_up_of_trans _ _ up.
     rw -erased. exact(nested_up_reduct_simulate wfΣ hInj hHeads hNorm view _ _ _ reduced _ valid).1.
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
   + exact(nested_uniform_reduction_simulate wfΣ hInj hHeads hNorm view _ _ _ reduction _ typed).
   + exact(reflect _ _ _ _ rest _ (positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)).
 - cbn[trans]. exact(reflect _ _ _ _ rest _ (PCUICConversionBoundary.inversion_tUp typed).1).
 - cbn[trans]. exact(reflect _ _ _ _ rest _ (nested_typed_upA_body typed)).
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
   |parameters Γ t reduct result reduces rest
   |parameters Γ s s' A A' rest
   |parameters Γ upT ups upf upf' rest]; cbn [closedn] in *.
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
 - move/andP: ready => [arity_closed body_closed]. apply/andP. split; [exact arity_closed|].
   exact (preserve _ _ _ _ rest k body_closed).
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
Import PartialFixpoint.
Import PCUICToTemplateOccurrence.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine PCUICNestedPositivity PCUICAstUtils.
Import PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateNestedPositivityChecker TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateDirectPositivity PCUICNestedPositivitySpec PartialFixpoint.
Import TemplateNestedPositivityChecker.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Import Relation_Operators.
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
 nested_source_descent Σ (Γ,next) (Γ,t)
| nsd_up Γ s s' A :
 nested_source_descent Σ (Γ,A) (Γ,tUp s s' A)
| nsd_upA Γ T s' f :
 nested_source_descent Σ (Γ,f) (Γ,tUpA T s' f).

(** Head reduction reads a term below its root lifts, as [trans] does. *)
Definition nested_head_descent {cf:checker_flags} (Σ:global_env_ext) Γ (next source : term) : Prop :=
 ∥ positivity_step Σ Γ (source_surface_core source) next ∥.

Section Reflection.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext}
 (wfΣ:wf Σ) (hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations}
 (view:template_environment_view Σ declarations).

Lemma nested_normalization_surface_unlifted t :
 match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end -> source_surface_core t = t.
Proof. destruct t; cbn; tauto. Qed.

(** A raw step from the erasure of a term with no lift at its root is
    matched by a source descent, except that a silent source step (a lift
    dropped or pushed, erasure unchanged) hands the raw step over to its
    reduct, which has a smaller lift debt. *)
Lemma nested_abstraction_descent_reflect_unlifted source raw
 (step:nested_abstraction_descent declarations raw source) :
 forall Γ original T, typing Σ Γ original T -> trans original=source ->
 match original with tUp _ _ _ | tUpA _ _ _ => False | _ => True end ->
 (forall result U, (lift_debt result < lift_debt original)%nat ->
   typing Σ Γ result U -> trans result = source ->
   ∥ ∑ Δ child V, clos_trans _ (nested_source_descent Σ) (Δ,child) (Γ,result) *
     typing Σ Δ child V * (trans child=raw) ∥) ->
 ∥ ∑ Δ child U, clos_trans _ (nested_source_descent Σ) (Δ,child) (Γ,original) *
   typing Σ Δ child U * (trans child=raw) ∥.
Proof.
 destruct step; intros Γ original T typed erased root silent.
 all: pose proof (nested_normalization_surface_unlifted original root) as core.
 - destruct(template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [domain [body [[shape left] right]]]]].
   rw core in shape. subst original.
   apply sq. exists Γ,domain,(tSort sa). split; [split|].
   + apply t_step. constructor.
   + exact(unlift_TypUniv(annotated_prod_decl typed)).
   + exact left.
 - destruct(template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [domain [body [[shape left] right]]]]].
   rw core in shape. subst original.
   apply sq. exists (vass na sa domain::Γ),body,(tSort sb). split; [split|].
   + apply t_step. constructor.
   + exact(inversion_Prod_codom typed).
   + exact right.
 - destruct(nested_trans_lambda_inv _ _ _ _ root erased)
     as [sa [sb [domain [cache [body [[-> left] right]]]]]].
   destruct(nested_lambda_inputs typed) as [domain_typed body_typed].
   apply sq. exists Γ,domain,(tSort sa). split; [split|].
   + apply t_step. constructor.
   + exact(unlift_TypUniv domain_typed).
   + exact left.
 - destruct(nested_trans_lambda_inv _ _ _ _ root erased)
     as [sa [sb [domain [cache [body [[-> left] right]]]]]].
   destruct(nested_lambda_inputs typed) as [domain_typed body_typed].
   apply sq. exists (vass na sa domain::Γ),body,cache. split; [split|].
   + apply t_step. constructor.
   + exact body_typed.
   + exact right.
 - rw -erased in H.
   destruct(template_trans_inductive_inv wfΣ hInj hNorm typed H) as [actual [shape arguments]].
   rw core in shape. subst original.
   rw -arguments in H0. apply in_map_iff in H0.
   destruct H0 as [child_arg [same member]].
   destruct(All_In _ _ _ member (nested_inductive_arguments typed)) as [[U arg_typed]].
   apply sq. exists Γ,child_arg,U. split; [split|].
   + apply t_step. now constructor.
   + exact arg_typed.
   + exact same.
 - rw -erased in H.
   destruct(direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ typed (nested_root_not_up _ root) H)
     as [[next_term [reduced next_erased]]].
   pose proof (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ reduced _ typed).1 as next_typed.
   pose proof (positivity_silent_debt reduced) as debt.
   revert next_erased debt. destruct (positivity_drop reduced); intros next_erased debt.
   + destruct (silent next_term T (proj1 (debt eq_refl)) next_typed (eq_trans next_erased erased))
       as [[Δ [child [U [[smaller child_typed] same]]]]].
     apply sq. exists Δ, child, U. split; [split|].
     * eapply t_trans; [exact smaller|]. apply t_step. now constructor.
     * exact child_typed.
     * exact same.
   + apply sq. exists Γ,next_term,T. split; [split|].
     * apply t_step. now constructor.
     * exact next_typed.
     * exact next_erased.
Qed.

(** The root lifts are peeled ([nsd_up], [nsd_upA]); the induction is on
    the lift debt, which a silent step decreases. *)
Lemma nested_abstraction_descent_reflect source raw
 (step:nested_abstraction_descent declarations raw source) :
 forall Γ t T, typing Σ Γ t T -> trans t=source ->
 ∥ ∑ Δ child U, clos_trans _ (nested_source_descent Σ) (Δ,child) (Γ,t) *
   typing Σ Δ child U * (trans child=raw) ∥.
Proof.
 intros Γ t T typed erased.
 pose (n := S (lift_debt t)).
 assert (bound : (lift_debt t < n)%nat) by (subst n; lia). clearbody n.
 revert t T typed erased bound.
 induction n as [|n outer]; intros t; [intros; lia|].
 induction t; intros T typed erased bound.
 all: try (apply (nested_abstraction_descent_reflect_unlifted _ _ step Γ _ T typed erased I);
   intros result U smaller result_typed result_erased;
   apply (outer result U result_typed result_erased); lia).
 - assert (inner : (lift_debt t < S n)%nat) by (cbn [lift_debt] in bound; lia).
   destruct (IHt _ (PCUICConversionBoundary.inversion_tUp typed).1 erased inner)
     as [[Δ [child [U [[smaller child_typed] same]]]]].
   apply sq. exists Δ, child, U. split; [split; [|exact child_typed]|exact same].
   eapply t_trans; [exact smaller|apply t_step; apply nsd_up].
 - destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
     as (? & ? & ? & ? & ? & ? & ? & ? & -> & hf & _).
   assert (inner : (lift_debt t2 < S n)%nat) by (cbn [lift_debt] in bound; lia).
   destruct (IHt2 _ hf erased inner) as [[Δ [child [U [[smaller child_typed] same]]]]].
   apply sq. exists Δ, child, U. split; [split; [|exact child_typed]|exact same].
   eapply t_trans; [exact smaller|apply t_step; apply nsd_upA].
Qed.

Theorem nested_source_accessibility_trans Γ t
 (accessible:Acc(nested_source_descent Σ) (Γ,t)) :
 forall T, typing Σ Γ t T -> Acc(nested_abstraction_descent declarations) (trans t).
Proof.
 remember (Γ,t) as state eqn:state_eq in accessible.
 revert Γ t state_eq.
 apply Transitive_Closure.Acc_clos_trans in accessible.
 induction accessible as [state children ih]. intros Γ t state_eq T typed. subst state.
 constructor. intros raw step.
 destruct(nested_abstraction_descent_reflect _ _ step Γ t T typed eq_refl)
   as [[Δ [child [U [[smaller child_typed] child_erased]]]]].
 rw -child_erased. exact(ih (Δ,child) smaller Δ child eq_refl U child_typed).
Qed.

(** Uniformity only needs head-reduction accessibility, without the stronger
    descent through computational children required by abstraction. *)
Lemma nested_surface_core_typed Γ t T : typing Σ Γ t T ->
 ∑ U, typing Σ Γ (source_surface_core t) U.
Proof.
 revert T. induction t; intros T typed; try (exists T; exact typed).
 - destruct (source_surface_core_sorted wfΣ hInj hNorm typed) as [s0 sorted]. exists (tSort s0). exact sorted.
 - destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
     as (? & ? & ? & ? & ? & ? & ? & ? & -> & hf & _).
   exact (IHt2 _ hf).
Qed.

Lemma nested_reduction_accessibility_trans Γ t
 (accessible:Acc (nested_head_descent Σ Γ) t) :
 forall T, typing Σ Γ t T ->
 Acc (fun next source => direct_positivity_reduct declarations source=Some next) (trans t).
Proof.
 induction accessible as [t children ih]. intros T typed.
 destruct (nested_surface_core_typed Γ t T typed) as [U core_typed].
 constructor. intros raw step.
 rw -(template_trans_source_surface_core t) in step.
 destruct(direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ core_typed
   (nested_root_not_up _ (source_surface_core_not_lift t)) step)
   as [[next [reduced erased]]].
 pose proof (ih next (sq reduced) U
   (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ reduced _ core_typed).1) as next_acc.
 revert erased. destruct (positivity_drop reduced); intro erased.
 - rw erased in next_acc. exact (Acc_inv next_acc step).
 - rw -erased. exact next_acc.
Qed.

End Reflection.

(** * TemplateNestedPositivityHeadNormalization *)

(** Selected head-reduction accessibility from the existing normalization
    certificates, for terms whose type is not in SProp. *)
Import TemplateDirectPositivity PartialFixpoint.
Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWfUniverses PCUICAnnotatedTypingBoundary.
Import PCUICToTemplate.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
Import PCUICNestedPositivitySpec TemplateNestedPositivityChecker TemplateConversionFoundations TemplateConversionEnvironmentModel.
Import TemplateConversionSimulations.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Module C:=TypingCertificates.
Local Open Scope type_scope.
Import TemplateConversionEnvironment.
Set Default Goal Selector "!".
Section Normalization.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)(hNorm:C.DeepNormalizationIn Σ).

Lemma positivity_head_chain_accessible Γ : forall t u,
 C.whred Σ Γ t u -> C.whnf Σ Γ u -> forall T, typing Σ Γ t T ->
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 fix build 3. intros t u steps head T typed. unfold C.whred in steps. depelim steps.
 - constructor. intros next [step]. exfalso.
   exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj head
     (positivity_step_certified wfΣ hInj hHeads hNorm _ _ _ step _ typed)).
 - constructor. intros next [step].
   pose proof(PCUICNormalComplete.weak_head_step_unique wfΣ hNorm hInj _ _ _ _ steps1
     (positivity_step_certified wfΣ hInj hHeads hNorm _ _ _ step _ typed)) as same.
   subst next. eapply build; [exact steps2|exact head|].
   exact(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ typed).1.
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

(** * Head descent through lifts

    [nested_head_descent] reads a term below its root lifts. Its
    accessibility is measured by the weak-head reduction to a weak-head
    normal form, counting only the steps that the surface core takes:
    dropping, merging and pushing a lift are not counted. *)
Fixpoint up_step_weight (t u : term) : nat :=
 match t with
 | tUp _ _ A =>
   match A with
   | tUp _ _ _ => 0
   | _ => match u with tUp _ _ A' => up_step_weight A A' | _ => 0 end
   end
 | tUpA _ _ f => match u with tUpA _ _ f' => up_step_weight f f' | _ => 0 end
 | _ => 1
 end.

Inductive counted_red Γ : term -> nat -> Type :=
| cr_whnf t : C.whnf Σ Γ t -> counted_red Γ t 0
| cr_step t u n : C.whred1 Σ Γ t u -> counted_red Γ u n -> counted_red Γ t (up_step_weight t u + n).

Lemma counted_red_of_whred Γ t u : C.whred Σ Γ t u -> C.whnf Σ Γ u -> ∑ n, counted_red Γ t n.
Proof.
 intros steps head. unfold C.whred in steps. depind steps.
 - exists 0. now constructor.
 - destruct (IHsteps2 head) as [n rest].
   eexists. exact(cr_step _ _ _ _ steps1 rest).
Qed.

Definition term_unlifted (t : term) : Prop := match t with tUp _ _ _ => False | _ => True end.

Lemma mkApps_up_nil f l a b c : mkApps f l = tUp a b c -> l = [].
Proof.
 destruct l using rev_ind; [reflexivity|]. rewrite PCUICAstUtils.mkApps_app. cbn. discriminate.
Qed.

Lemma mkApps_up_head f l a b c : mkApps f l = tUp a b c -> f = tUp a b c.
Proof. intros e. pose proof(mkApps_up_nil _ _ _ _ _ e). subst l. exact e. Qed.

Lemma whne_not_up Γ a b t : C.certified_derivation Σ (C.nj_whne Γ (tUp a b t)) -> False.
Proof.
 intros h. inversion h; subst.
 all: match goal with
   | H : mkApps _ _ = tUp _ _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ H)
   | H : tUp _ _ _ = mkApps _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ (eq_sym H))
   end.
Qed.

Lemma mkApps_upA_nil f l a b c : mkApps f l = tUpA a b c -> l = [].
Proof.
 destruct l using rev_ind; [reflexivity|]. rewrite PCUICAstUtils.mkApps_app. cbn. discriminate.
Qed.

Lemma mkApps_upA_head f l a b c : mkApps f l = tUpA a b c -> f = tUpA a b c.
Proof. intros e. pose proof(mkApps_upA_nil _ _ _ _ _ e). subst l. exact e. Qed.

Lemma whne_not_upA Γ a b t : C.certified_derivation Σ (C.nj_whne Γ (tUpA a b t)) -> False.
Proof.
 intros h. inversion h; subst.
 all: match goal with
   | H : mkApps _ _ = tUpA _ _ _ |- _ => discriminate(mkApps_upA_head _ _ _ _ _ H)
   | H : tUpA _ _ _ = mkApps _ _ |- _ => discriminate(mkApps_upA_head _ _ _ _ _ (eq_sym H))
   end.
Qed.

(** An arity lift steps only below it, and is a weak head normal form
    exactly when the lifted function is one. *)
Lemma upA_step_cases Γ T s' f u : C.whred1 Σ Γ (tUpA T s' f) u ->
 ∑ f', (u = tUpA T s' f') * C.whred1 Σ Γ f f'.
Proof.
 intros h. unfold C.whred1 in h. inversion h; subst.
 all: try (exfalso; match goal with
   | H : mkApps _ _ = tUpA _ _ _ |- _ => discriminate(mkApps_upA_head _ _ _ _ _ H)
   | H : tUpA _ _ _ = mkApps _ _ |- _ => discriminate(mkApps_upA_head _ _ _ _ _ (eq_sym H))
   end).
 eexists. split; [reflexivity|eassumption].
Qed.

Lemma whnf_upA_inv Γ T s' f : C.whnf Σ Γ (tUpA T s' f) -> C.whnf Σ Γ f.
Proof.
 intros head. unfold C.whnf in head. inversion head; subst.
 all: try (exfalso; match goal with
   | H : C.certified_derivation _ (C.nj_whne _ (tUpA _ _ _)) |- _ => exact(whne_not_upA _ _ _ _ H)
   | H : mkApps _ _ = tUpA _ _ _ |- _ => discriminate(mkApps_upA_head _ _ _ _ _ H)
   | H : tUpA _ _ _ = mkApps _ _ |- _ => discriminate(mkApps_upA_head _ _ _ _ _ (eq_sym H))
   end).
 assumption.
Qed.

Lemma up_step_cases Γ s s' A u : C.whred1 Σ Γ (tUp s s' A) u ->
 (u = A) +
 (∑ s0 A0, (A = tUp s0 s A0) * (u = tUp s0 s' A0)) +
 (∑ na sA sB A0 B, (A = tProd na sA sB A0 B) * (u = tProd na sA s' A0 (tUp sB s' B))) +
 ((term_unlifted A) * ∑ A', (u = tUp s s' A') * C.whred1 Σ Γ A A').
Proof.
 intros h. unfold C.whred1 in h. inversion h; subst.
 all: try (exfalso; match goal with
   | H : mkApps _ _ = tUp _ _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ H)
   | H : tUp _ _ _ = mkApps _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ (eq_sym H))
   end).
 - left. left. left. reflexivity.
 - left. left. right. do 2 eexists. split; reflexivity.
 - left. right. do 5 eexists. split; reflexivity.
 - right. split; [|eexists; split; [reflexivity|eassumption]].
   destruct A; cbn in *; first [exact I | contradiction].
Qed.

Lemma surface_core_idem t : source_surface_core (source_surface_core t) = source_surface_core t.
Proof. induction t; try reflexivity; [exact IHt|exact IHt2]. Qed.

Lemma whnf_surface_core_nostep Γ t : C.whnf Σ Γ t -> forall v, C.whred1 Σ Γ (source_surface_core t) v -> False.
Proof.
 induction t; intros head v step; try (exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj head step)).
 2:{ exact (IHt2 (whnf_upA_inv _ _ _ _ head) v step). }
 clear IHt. unfold C.whnf in head. depelim head.
 all: try (exfalso; match goal with H:C.certified_derivation _ (C.nj_whne _ (tUp _ _ _)) |- _ => exact(whne_not_up _ _ _ _ H) end).
 all: try (exfalso; match goal with H : tUp _ _ _ = mkApps _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ (eq_sym H)) end).
 all: cbn in step.
 all: try (eapply(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj); [|exact step];
   first [apply C.dn_whnf_ind|apply C.dn_whnf_sort]).
 assert(inner:C.whnf Σ Γ t) by (apply C.dn_whnf_ne; exact head).
 assert(core:source_surface_core t = t).
 { destruct t; try reflexivity; exfalso;
     [exact(whne_not_up _ _ _ _ head)|exact(whne_not_upA _ _ _ _ head)]. }
 rewrite core in step.
 exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj inner step).
Qed.

Lemma term_up_shape t : (∑ a b t0, t = tUp a b t0) + (term_unlifted t).
Proof. destruct t; try (right; exact I). left. do 3 eexists. reflexivity. Qed.

Lemma surface_core_unlifted t :
 match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end -> source_surface_core t = t.
Proof. destruct t; try reflexivity; contradiction. Qed.

Lemma up_step_weight_unlifted t u :
 match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end -> up_step_weight t u = 1.
Proof. destruct t; try reflexivity; contradiction. Qed.

Lemma up_step_weight_drop a b t : up_step_weight (tUp a b t) t = 0.
Proof. destruct t; reflexivity. Qed.

Lemma up_step_weight_inner a b t t' : term_unlifted t ->
 up_step_weight (tUp a b t) (tUp a b t') = up_step_weight t t'.
Proof. destruct t; try reflexivity. contradiction. Qed.

Lemma prod_nostep Γ na sA sB A B v : C.whred1 Σ Γ (tProd na sA sB A B) v -> False.
Proof. exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj (C.dn_whnf_prod _ _ _ _ _ _ _)). Qed.

(** A step of a term under its root lifts either leaves the surface core
    alone (a lift dropped or merged), or pushes a lift into a product, or is
    a step of the surface core. Only the last is counted. *)
Lemma up_step_shape Γ W : forall W', C.whred1 Σ Γ W W' ->
 ((source_surface_core W' = source_surface_core W) * (up_step_weight W W' = 0)) +
 ((forall v, C.whred1 Σ Γ (source_surface_core W') v -> False) *
  (forall v, C.whred1 Σ Γ (source_surface_core W) v -> False) * (up_step_weight W W' = 0)) +
 (∑ X', C.whred1 Σ Γ (source_surface_core W) X' *
   (source_surface_core W' = source_surface_core X') * (up_step_weight W W' = 1)).
Proof.
 induction W; intros W' step.
 all: try (right; exists W'; split; [split; [exact step|reflexivity]|reflexivity]).
 - destruct(up_step_cases _ _ _ _ _ step) as [[[same'|[s0 [A0 [-> ->]]]]|[na [sA [sB [A0 [B [-> ->]]]]]]]|[notup [A' [-> inner]]]].
   + subst W'. left. left. split; [reflexivity|apply up_step_weight_drop].
   + left. left. split; reflexivity.
   + left. right. split; [split|reflexivity]; cbn; apply prod_nostep.
   + rewrite up_step_weight_inner; [exact notup|]. exact (IHW _ inner).
 - destruct (upA_step_cases _ _ _ _ _ step) as [f' [-> inner]].
   exact (IHW2 _ inner).
Qed.

Lemma counted_red_core_stuck Γ W m : counted_red Γ W m ->
 (forall v, C.whred1 Σ Γ (source_surface_core W) v -> False) -> m = 0.
Proof.
 intros cr. induction cr as [W head|W W' m step rest IH]; intros stuck; [reflexivity|].
 destruct (up_step_shape _ _ _ step) as [[[core weight]|[[stuck' _] weight]]|[X' [[stepX _] _]]].
 - rewrite weight. apply IH. rewrite core. exact stuck.
 - rewrite weight. apply IH. exact stuck'.
 - exfalso. exact (stuck _ stepX).
Qed.

Lemma counted_red_core_unique Γ U n : counted_red Γ U n ->
 forall W m, counted_red Γ W m -> source_surface_core U = source_surface_core W -> n = m.
Proof.
 intros cr. induction cr as [U head|U U' n step rest IH]; intros W m crW same.
 - symmetry. apply(counted_red_core_stuck _ _ _ crW). rewrite -same. exact(whnf_surface_core_nostep _ _ head).
 - destruct (up_step_shape _ _ _ step) as [[[core weight]|[[stuck stuckU] weight]]|[X' [[stepX coreU'] weight]]].
   + rewrite weight. cbn. eapply IH; [exact crW|]. rewrite core. exact same.
   + rewrite weight. cbn. rewrite(counted_red_core_stuck _ _ _ rest stuck).
     symmetry. apply(counted_red_core_stuck _ _ _ crW). rewrite -same. exact stuckU.
   + rewrite weight. clear weight. rewrite same in stepX. clear same step.
     induction crW as [W headW|W W' m stepW restW IHW].
     * exfalso. exact(whnf_surface_core_nostep _ _ headW _ stepX).
     * destruct (up_step_shape _ _ _ stepW) as [[[coreW weightW]|[[_ stuckW] _]]|[X'' [[stepX'' coreW'] weightW]]].
       -- rewrite weightW. apply IHW. rewrite coreW. exact stepX.
       -- exfalso. exact (stuckW _ stepX).
       -- pose proof(PCUICNormalComplete.weak_head_step_unique wfΣ hNorm hInj _ _ _ _ stepX stepX'') as e. subst X''.
          rewrite weightW. f_equal. eapply IH; [exact restW|]. rewrite coreU' coreW'. reflexivity.
Qed.

(** The sort of an arity is never [sSProp]. *)
Lemma nested_sort_wf Γ s T : typing Σ Γ (tSort s) T -> wf_sort Σ s.
Proof. intro h. depind h; eauto. Qed.

Lemma arity_sorted_nonproof T : forall Γ s sT, arity_concl T = Some s ->
 typing Σ Γ T (tSort sT) -> Sort.is_sprop sT = false.
Proof.
 induction T; intros Γ s0 sT concl typed; cbn [arity_concl] in concl; try discriminate concl.
 - rewrite (PCUICNormalComplete.sort_is_prop_unique wfΣ hNorm hInj typed
     (type_Sort Σ Γ _ (typing_wf_local typed) (nested_sort_wf _ _ _ typed))).
   match goal with |- Sort.is_sprop (Sort.super ?k) = false => destruct k; reflexivity end.
 - pose proof (PCUICTelescopeWf.inversion_Prod_codom typed) as cod.
   rewrite (PCUICNormalComplete.sort_is_prop_unique wfΣ hNorm hInj typed
     (type_Prod _ _ _ _ _ _ _ (PCUICAnnotatedSpine.annotated_prod_decl typed) cod)).
   match goal with |- Sort.is_sprop (Sort.sort_of_product ?a ?b) = false =>
     transitivity (Sort.is_sprop b); [destruct a, b; reflexivity|] end.
   exact (IHT2 _ _ _ concl cod).
Qed.

Definition head_typed_nonproof Γ t :=
 ∑ A s, typing Σ Γ t A * typing Σ Γ A (tSort s) * (Sort.is_sprop s = false).

Lemma counted_red_of_typed Γ t : head_typed_nonproof Γ t -> ∑ n, counted_red Γ t n.
Proof.
 intros [A [s [[typed sorted] nonproof]]].
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ typed sorted) as [nA [n normal]].
 unfold C.deep_normal in normal. depelim normal; [|discriminate].
 unfold C.deep_red_term in normal2. depelim normal2.
 eapply counted_red_of_whred; eassumption.
Qed.

Lemma surface_core_typed_nonproof Γ t : head_typed_nonproof Γ t -> head_typed_nonproof Γ (source_surface_core t).
Proof.
 induction t; intros typed; try exact typed.
 - destruct typed as [A [s0 [[typed _] _]]].
   destruct(source_surface_core_sorted wfΣ hInj hNorm typed) as [k core_sorted].
   exists (tSort k), (Sort.super k). split; [split|].
   + exact core_sorted.
   + exact(type_Sort Σ Γ k (typing_wf_local core_sorted) (typing_wf_sort wfΣ core_sorted)).
   + destruct k; reflexivity.
 - destruct typed as [A [s0 [[typed _] _]]].
   destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
     as (na' & sA' & sB' & A' & B' & s1 & sT & sU & -> & hf & hP & hc & _).
   apply IHt2. exists (tProd na' sA' sB' A' B'), sT. split; [split|]; [exact hf|exact hP|].
   exact (arity_sorted_nonproof (tProd na' sA' sB' A' B') _ _ _ hc hP).
Qed.

(** The body of a typed arity lift is a typed non-proof: its type is the
    stored arity, whose sort is never [sSProp] (TO_REVIEW note 108). *)
Lemma upA_body_typed_nonproof Γ T s' f X : typing Σ Γ (tUpA T s' f) X ->
 ∑ sT, typing Σ Γ f T * typing Σ Γ T (tSort sT) * (sT <> sSProp).
Proof.
 intro typed.
 destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
   as (na' & sA' & sB' & A' & B' & s1 & sT & sU & -> & hf & hP & hc & _).
 exists sT. split; [split|]; [exact hf|exact hP|].
 pose proof (arity_sorted_nonproof (tProd na' sA' sB' A' B') _ _ _ hc hP) as nonproof.
 intros ->. discriminate nonproof.
Qed.

Theorem nested_head_typed_accessible Γ t : head_typed_nonproof Γ t -> Acc (nested_head_descent Σ Γ) t.
Proof.
 intros typed. destruct(counted_red_of_typed _ _ typed) as [n counted].
 revert t typed counted. induction n as [n IH] using (well_founded_induction_type lt_wf).
 intros t typed counted. constructor. intros next [step].
 pose proof(surface_core_typed_nonproof _ _ typed) as core_typed.
 destruct core_typed as [A [s [[core_t sorted] nonproof]]].
 pose proof(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ core_t).1 as next_t.
 assert(next_typed:head_typed_nonproof Γ next) by (exists A, s; split; [split|]; assumption).
 destruct(counted_red_of_typed _ _ next_typed) as [m next_counted].
 pose proof(cr_step _ _ _ _ (positivity_step_certified wfΣ hInj hHeads hNorm _ _ _ step _ core_t) next_counted) as core_counted.
 rewrite up_step_weight_unlifted in core_counted.
 { exact (source_surface_core_not_lift t). }
 pose proof(counted_red_core_unique _ _ _ counted _ _ core_counted (eq_sym (surface_core_idem t))) as weight.
 apply(IH m); [lia|exact next_typed|exact next_counted].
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
Import TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateNestedPositivityChecker PCUICNestedPositivitySpec TemplateDirectPositivity TemplateConversionAgreements.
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
(** The erasures that an applied function is waiting at: a lambda, and a
    fixpoint spine that does not have its recursive argument yet. The
    Template reduct of an application of anything else reduces the function. *)
Definition rigid_erasure (x:Ast.term) : bool :=
 match AstUtils.decompose_app x with
 | (Ast.tLambda _ _ _,[]) => true
 | (Ast.tFix ds idx,args) =>
   match template_unfold false ds idx with Some(narg,_) => #|args| <=? narg | None => false end
 | _ => false
 end.
Lemma nested_fix_head_shape x ds idx args
 (nonempty:match x with Ast.tApp _ [] => False | _ => True end) :
 AstUtils.decompose_app x=(Ast.tFix ds idx,args) -> x=Ast.mkApps (Ast.tFix ds idx) args.
Proof.
 destruct x; cbn; intro dec; inversion dec; subst; try reflexivity.
 destruct args; [exact(False_rect _ nonempty)|reflexivity].
Qed.
Lemma nested_reduct_extra_fix declarations ds idx args a raw
 (reduces:nested_template_reduct declarations (Ast.mkApps (Ast.mkApps (Ast.tFix ds idx) args) [a])=Some raw) :
 (rigid_erasure (Ast.mkApps (Ast.tFix ds idx) args)=true) +
 (∑ raw', (nested_template_reduct declarations (Ast.mkApps (Ast.tFix ds idx) args)=Some raw') *
   (raw=Ast.mkApps raw' [a])).
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 rewrite AstUtils.mkApps_app in selected. rewrite AstUtils.mkApps_app in guard.
 rewrite direct_positivity_reduct_fix in selected. unfold direct_positivity_fix in selected.
 destruct(template_fix_relevance ds idx) as [[|]|] eqn:relevance; try discriminate selected.
 destruct(template_unfold false ds idx) as [[narg body]|] eqn:unfolding; try discriminate selected.
 destruct(#|args| <=? narg) eqn:compared;
  [apply Nat.leb_le in compared; rename compared into short
  |apply Nat.leb_gt in compared; rename compared into long].
 - left. unfold rigid_erasure. rewrite (AstUtils.decompose_app_mkApps (Ast.tFix ds idx) args eq_refl).
   cbn beta iota. rewrite unfolding. cbn beta iota. now apply Nat.leb_le.
 - right.
   assert(guard':nested_template_reduction_guard declarations (Ast.mkApps (Ast.tFix ds idx) args)=true).
   { rewrite (nested_reduction_guard_fix _ _ _ _ _ _ relevance unfolding).
     rewrite (nested_reduction_guard_fix _ _ _ _ _ _ relevance unfolding) in guard.
     rewrite !direct_positivity_select_nth. rewrite !direct_positivity_select_nth in guard.
     rewrite (nth_error_app1 args [a] long) in guard. exact guard. }
   unfold nested_template_reduct. rewrite guard'.
   rewrite direct_positivity_reduct_fix. unfold direct_positivity_fix. rewrite relevance unfolding.
   rewrite direct_positivity_select_nth. rewrite direct_positivity_select_nth in selected.
   rewrite (nth_error_app1 args [a] long) in selected.
   destruct(nth_error args narg) as [arg|] eqn:chosen; [|discriminate selected].
   cbn [option_map] in selected |- *.
   rewrite firstn_app skipn_app in selected.
   replace (narg - #|args|) with 0 in selected by lia.
   replace (S narg - #|args|) with 0 in selected by lia.
   change (firstn 0 [a]) with (@nil Ast.term) in selected.
   change (skipn 0 [a]) with [a] in selected.
   rewrite app_nil_r in selected.
   destruct(AstUtils.decompose_app arg) as [head arguments].
   destruct head; cbn [fst] in selected |- *.
   all: try (destruct(direct_positivity_reduct declarations arg) as [next|]; [|discriminate selected]).
   all: injection selected as <-; eexists; split; [reflexivity|].
   all: rewrite AstUtils.mkApps_app -?app_assoc; reflexivity.
Qed.
Definition template_is_lambda (x:Ast.term) : bool :=
 match x with Ast.tLambda _ _ _ => true | _ => false end.
Lemma nested_reduct_extra declarations x a raw
 (nonempty:match x with Ast.tApp _ [] => False | _ => True end)
 (reduces:nested_template_reduct declarations (Ast.mkApps x [a])=Some raw) :
 (rigid_erasure x=true) +
 (∑ raw', (nested_template_reduct declarations x=Some raw') * (raw=Ast.mkApps raw' [a])).
Proof.
 destruct(direct_positivity_fix_head x) eqn:fixhead.
 - unfold direct_positivity_fix_head in fixhead.
   destruct(AstUtils.decompose_app x) as [h args] eqn:dec. cbn [fst] in fixhead.
   destruct h; try discriminate fixhead.
   lazymatch type of dec with _=(Ast.tFix ?ds ?idx,_) =>
     rewrite (nested_fix_head_shape x ds idx args nonempty dec) in reduces |- *;
     exact(nested_reduct_extra_fix declarations ds idx args a raw reduces)
   end.
 - destruct(template_is_lambda x) eqn:lambda.
   + left. destruct x; try discriminate lambda. reflexivity.
   + right.
     assert(shape:match x with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _=>True end).
     { destruct x; first [exact I|discriminate lambda|exact nonempty]. }
     rewrite (nested_reduct_app declarations x [a] fixhead shape) in reduces.
     destruct(nested_template_reduct declarations x) as [raw'|]; [|discriminate reduces].
     injection reduces as <-. exists raw'. split; reflexivity.
Qed.
Lemma template_decompose_app_snoc x a :
 AstUtils.decompose_app (Ast.mkApps x [a])=
 (fst (AstUtils.decompose_app x), snd (AstUtils.decompose_app x) ++ [a]).
Proof. destruct x; reflexivity. Qed.
Lemma rigid_erasure_app x a : rigid_erasure (Ast.mkApps x [a])=true -> rigid_erasure x=true.
Proof.
 unfold rigid_erasure. rewrite template_decompose_app_snoc.
 destruct(AstUtils.decompose_app x) as [h l]. cbn [fst snd].
 destruct h; try discriminate.
 all: try (destruct l; discriminate).
 destruct(template_unfold false _ _) as [[narg body]|]; [|discriminate].
 rewrite length_app. cbn [length]. intro short. apply Nat.leb_le in short. apply Nat.leb_le. lia.
Qed.
Definition template_cofix_head (x:Ast.term) : bool :=
 match fst (AstUtils.decompose_app x) with Ast.tCoFix _ _ => true | _ => false end.
Lemma template_cofix_head_app x a : template_cofix_head (Ast.mkApps x [a])=template_cofix_head x.
Proof. unfold template_cofix_head. now rewrite template_decompose_app_snoc. Qed.
(** The guard of an application and the guard of its function. A real step
    may sit under an arity lift, whose erasure is the erasure of its body, so
    the erased function of an application that steps can be a fixpoint
    spine: the two lemmas below cover every head. *)
Lemma nested_fix_head_view x
 (nonempty:match x with Ast.tApp _ [] => False | _ => True end) :
 direct_positivity_fix_head x=true -> ∑ ds idx args, x=Ast.mkApps (Ast.tFix ds idx) args.
Proof.
 unfold direct_positivity_fix_head.
 destruct(AstUtils.decompose_app x) as [head args] eqn:parts. cbn[fst].
 destruct head; intro fixhead; try discriminate fixhead.
 do 3 eexists. exact(nested_fix_head_shape _ _ _ _ nonempty parts).
Qed.
Lemma nested_reduction_guard_fix_snoc declarations ds idx args a :
 nested_template_reduction_guard declarations (Ast.mkApps (Ast.tFix ds idx) (args++[a]))=true ->
 nested_template_reduction_guard declarations (Ast.mkApps (Ast.tFix ds idx) args)=true.
Proof.
 destruct(template_fix_relevance ds idx) as [[|]|] eqn:relevance;
 destruct(template_unfold false ds idx) as [[narg body]|] eqn:unfolding.
 all: try (intros _; destruct args as [|b args]; [reflexivity|];
   cbn[Ast.mkApps nested_template_reduction_guard]; rewrite relevance ?unfolding; reflexivity).
 rewrite !(nested_reduction_guard_fix _ _ _ _ _ _ relevance unfolding).
 rewrite !direct_positivity_select_nth.
 destruct(nth_error args narg) as [arg|] eqn:chosen; [|intros _; reflexivity].
 pose proof(long:=nth_error_Some_length chosen).
 rewrite (nth_error_app1 args [a] long) chosen. exact id.
Qed.
Lemma nested_reduction_guard_unapp declarations x a
 (nonempty:match x with Ast.tApp _ [] => False | _ => True end) :
 nested_template_reduction_guard declarations (Ast.mkApps x [a])=true ->
 nested_template_reduction_guard declarations x=true.
Proof.
 destruct(direct_positivity_fix_head x) eqn:fixhead.
 - destruct(nested_fix_head_view x nonempty fixhead) as [ds [idx [args ->]]].
   rewrite AstUtils.mkApps_app. apply nested_reduction_guard_fix_snoc.
 - destruct(template_is_lambda x) eqn:lambda.
   + intros _. destruct x; cbn in lambda; try discriminate lambda. reflexivity.
   + assert(shape:match x with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _ => True end).
     { destruct x; cbn in lambda; try discriminate lambda; try exact I; exact nonempty. }
     pose proof(nested_reduction_guard_app declarations x [a] fixhead shape) as same.
     rewrite same. exact id.
Qed.
Lemma nested_reduction_guard_snoc declarations x a raw
 (nonempty:match x with Ast.tApp _ [] => False | _ => True end)
 (reduced:direct_positivity_reduct declarations x=Some raw) :
 nested_template_reduction_guard declarations (Ast.mkApps x [a])=
 nested_template_reduction_guard declarations x.
Proof.
 destruct(direct_positivity_fix_head x) eqn:fixhead.
 - destruct(nested_fix_head_view x nonempty fixhead) as [ds [idx [args ->]]].
   rewrite direct_positivity_reduct_fix in reduced. unfold direct_positivity_fix in reduced.
   destruct(template_fix_relevance ds idx) as [[|]|] eqn:relevance; try discriminate reduced.
   destruct(template_unfold false ds idx) as [[narg body]|] eqn:unfolding; try discriminate reduced.
   rewrite AstUtils.mkApps_app.
   rewrite !(nested_reduction_guard_fix _ _ _ _ _ _ relevance unfolding).
   rewrite !direct_positivity_select_nth.
   destruct(nth_error args narg) as [arg|] eqn:chosen; [|discriminate reduced].
   pose proof(long:=nth_error_Some_length chosen).
   rewrite (nth_error_app1 args [a] long) chosen. reflexivity.
 - assert(shape:match x with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _ => True end).
   { destruct x; try exact I; try discriminate reduced. exact nonempty. }
   exact(nested_reduction_guard_app declarations x [a] fixhead shape).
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
Lemma trans_telescope_binder_eq k t :
 template_telescope_binder k (trans t)=telescope_binder k t.
Proof.
 induction t in k |- *; cbn; auto; try (destruct k; auto; fail).
 all: lazymatch goal with
 | |- context [match trans ?f with _ => _ end] => destruct (trans f); reflexivity
 | |- context [Ast.mkApps _ ?l] => destruct l; reflexivity
 | |- context [trans_prim _ ?p] => destruct p as [? []]; reflexivity end.
Qed.
Lemma trans_fix_relevance_eq ds idx :
 template_fix_relevance (map template_erased_definition ds) idx=fix_recursive_relevance ds idx.
Proof.
 unfold template_fix_relevance, fix_recursive_relevance. rw nth_error_map.
 destruct(nth_error ds idx) as [d|]; [|reflexivity]. cbn. now rw trans_telescope_binder_eq.
Qed.
(** One Template reduct step, read back on the annotated term. Erasure
    forgets lifts, so the annotated term may first have to move a lift out of
    the way: a silent step keeps the erasure and lowers [lift_debt]. A lift
    at the root of the term has no step and is peeled by the caller. *)
Section LiftDrops.
Context (Σ:global_env_ext).
Lemma spine_unlifted_fix t : fix_spine t=true -> spine_unlifted t.
Proof. unfold fix_spine,spine_unlifted. destruct(fst(decompose_app t)); try discriminate; intros _; exact I. Qed.
Lemma fix_spine_erasure s : fix_spine s=true -> direct_positivity_fix_head(trans s)=true.
Proof. intro fixed. now rw (direct_positivity_fix_head_trans s (spine_unlifted_fix s fixed)). Qed.
Lemma spine_lifted_nofix t : ~spine_unlifted t -> fix_spine t=false.
Proof.
 unfold fix_spine,spine_unlifted. destruct(fst(decompose_app t)); intro lifted; try reflexivity.
 exfalso; now apply lifted.
Qed.
Lemma spine_unlifted_dec t : {spine_unlifted t}+{~spine_unlifted t}.
Proof.
 unfold spine_unlifted. destruct(fst(decompose_app t)); (left; exact I) || (right; intro absurd; exact absurd).
Qed.
Lemma core_unlifted t : spine_unlifted t -> source_surface_core t=t.
Proof. destruct t; intro unlifted; try reflexivity; unfold spine_unlifted in unlifted; cbn in unlifted; contradiction. Qed.
Lemma size_core t : size(source_surface_core t)<=size t.
Proof. induction t; cbn [source_surface_core size]; lia. Qed.
Lemma saturated_core signature t :
 nested_head_saturated signature (source_surface_core t)=nested_head_saturated signature t.
Proof. induction t; try reflexivity; assumption. Qed.
(** A lift in an application spine drops by one step below the root. *)
Lemma core_mkApps h l : match h with tUp _ _ _ | tUpA _ _ _ => False | _ => True end ->
 source_surface_core(mkApps h l)=mkApps h l.
Proof. induction l in h|-*; intro root; [now destruct h|cbn [mkApps]; apply IHl; exact I]. Qed.
(** A spine whose erasure has a cofixpoint head and no lift at its head is
    a cofixpoint spine. *)
Lemma nested_cofix_spine_readback t rawds idx rawargs (unlifted:spine_unlifted t)
 (decomposed:AstUtils.decompose_app (trans t)=(Ast.tCoFix rawds idx,rawargs)) :
 ∑ ds args, (t=mkApps (tCoFix ds idx) args) * (map template_erased_definition ds=rawds) *
   (map (fun a=>trans a.(aa_arg)) args=rawargs).
Proof.
 destruct (decompose_app t) as [h args] eqn:source.
 pose proof (not_app := decompose_app_notApp _ _ _ source).
 pose proof (rebuilt := decompose_app_inv source).
 assert (root : match h with tUp _ _ _ | tUpA _ _ _ => False | _ => True end).
 { unfold spine_unlifted in unlifted. rewrite source in unlifted. exact unlifted. }
 rw (template_decompose_trans source) in decomposed.
 injection decomposed as heads arguments.
 destruct h; cbn [template_origin_head] in heads; try discriminate; try discriminate not_app;
   try contradiction.
 - injection heads as definitions index.
   subst idx. exists mfix, args. split; [split|].
   + exact rebuilt.
   + exact definitions.
   + exact arguments.
 - destruct prim as [tag value]. destruct value; discriminate heads.
Qed.
Definition root_up (c:term) : Type := ∑ s s' A, c=tUp s s' A.
Definition silent_step (Γ:context) (c:term) : Type :=
 ∑ c' (step:positivity_step Σ Γ c c'), (trans c'=trans c) * (positivity_drop step=true).
Inductive nested_progress (Γ:context) (t:term) (raw:Ast.term) : Type :=
| np_silent u (step:positivity_step Σ Γ t u) :
   trans u=trans t -> positivity_drop step=true -> nested_progress Γ t raw
| np_real u : positivity_step Σ Γ t u -> trans u=raw -> nested_progress Γ t raw.
Lemma np_of_silent Γ t raw : silent_step Γ t -> nested_progress Γ t raw.
Proof. intros [u [step [same drop]]]. exact(np_silent Γ t raw u step same drop). Qed.
Lemma silent_upA Γ T s' g : root_up g + silent_step Γ g -> silent_step Γ (tUpA T s' g).
Proof.
 intros [[s1 [s2 [A ->]]]|[g' [step [same drop]]]].
 - exists (tUpA T s' A), (pos_upA_up Σ Γ T s' s1 s2 A). split; reflexivity.
 - exists (tUpA T s' g'), (pos_step_upA Σ Γ T s' g g' step). split; [exact same|exact drop].
Qed.
Lemma silent_app Γ na sA sB A B f a : fix_spine f=false ->
 root_up f + silent_step Γ f -> silent_step Γ (tApp na sA sB A B f a).
Proof.
 intros nofix [[s1 [s2 [A0 ->]]]|[f' [step [same drop]]]].
 - exists (tApp na sA sB A B A0 a), (pos_up_app Σ Γ na sA sB A B s1 s2 A0 a). split; reflexivity.
 - exists (tApp na sA sB A B f' a), (pos_step_app Σ Γ na sA sB A B f f' a nofix step).
   split; [cbn [trans]; now rewrite same|exact drop].
Qed.
Lemma silent_app_upA Γ na sA sB A B T s' g a :
 pos_lift_value g || pos_cofix_value g=true -> silent_step Γ (tApp na sA sB A B (tUpA T s' g) a).
Proof.
 intro value. destruct(arity_pushable T) eqn:pushable.
 - unfold arity_pushable in pushable.
   destruct(arity_core T) eqn:core; try discriminate pushable.
   destruct(arity_concl _) eqn:concl; try discriminate pushable.
   destruct(pos_lift_value g) eqn:lifted.
   + eexists _, (pos_upA_beta Σ Γ na sA sB A B T _ _ _ _ _ _ s' g a core concl lifted).
     split; [now rewrite trans_up_at|reflexivity].
   + eexists _, (pos_upA_cofix Σ Γ na sA sB A B T _ _ _ _ _ _ s' g a core concl value).
     split; [now rewrite trans_up_at|reflexivity].
 - eexists _, (pos_upA_app Σ Γ na sA sB A B T s' g a pushable value). split; reflexivity.
Qed.
Lemma lift_value_cases f : pos_lift_value f=true ->
 (∑ na sA sB A B b, f=tLambda na sA sB A B b) +
 (∑ T s' g, (f=tUpA T s' g) * (pos_lift_value g=true)) + (fix_spine f=true).
Proof.
 intro value. destruct f.
 all: try (left; left; do 6 eexists; reflexivity).
 all: try (left; right; do 3 eexists; split; [reflexivity|exact value]).
 all: right; destruct(pos_lift_value_fix_inv _ value I) as [mfix' [idx' [args' [d' [[shape _] _]]]]];
   rewrite shape; apply fix_spine_fix.
Qed.
Lemma head_cofix_app na sA sB A B f a :
 PCUICNormalSyntax.head_cofix (tApp na sA sB A B f a)=PCUICNormalSyntax.head_cofix f.
Proof.
 unfold PCUICNormalSyntax.head_cofix, head. cbn [decompose_app decompose_app_rec].
 now rewrite fst_decompose_app_rec.
Qed.
Lemma rigid_fix_spine t : fix_spine t=true -> rigid_erasure (trans t)=true -> pos_lift_value t=true.
Proof.
 intros fixed rigid. unfold fix_spine in fixed.
 destruct(decompose_app t) as [h args] eqn:dec. cbn [fst] in fixed.
 destruct h; try discriminate fixed.
 pose proof(decompose_app_inv dec) as shape.
 unfold rigid_erasure in rigid. rewrite (template_decompose_trans dec) in rigid.
 cbn [template_origin_head template_origin_prefix map app] in rigid.
 change (trans (tFix mfix idx)) with (Ast.tFix (map template_erased_definition mfix) idx) in rigid.
 cbn beta iota in rigid. rewrite trans_unfold_fix in rigid.
 rewrite shape pos_lift_value_fix. unfold unfold_fix in rigid.
 destruct(nth_error mfix idx) as [d|]; [|discriminate rigid].
 cbn [option_map fst snd] in rigid. rewrite length_map in rigid. exact rigid.
Qed.
(** A term that erases to a waiting function is a lift value, or moves. *)
Lemma rigid_value_app Γ na sA sB A B f a
 (IH:rigid_erasure (trans f)=true -> (pos_lift_value f=true) + root_up f + silent_step Γ f)
 (rigid:rigid_erasure (trans (tApp na sA sB A B f a))=true) :
 (pos_lift_value (tApp na sA sB A B f a)=true) + root_up (tApp na sA sB A B f a) +
 silent_step Γ (tApp na sA sB A B f a).
Proof.
 destruct(fix_spine f) eqn:fixed.
 - left; left. apply rigid_fix_spine; [now rewrite fix_spine_app|exact rigid].
 - right. pose proof rigid as rigid'. cbn [trans] in rigid'. apply rigid_erasure_app in rigid'.
   destruct(IH rigid') as [[value|up]|silent].
   + destruct(lift_value_cases _ value) as [[lambda|[T0 [s0 [g0 [shape lifted]]]]]|absurd].
     * exfalso. destruct lambda as [na' [sA' [sB' [A' [B' [b' shape]]]]]]. subst f.
       unfold rigid_erasure in rigid. cbn [trans Ast.mkApps AstUtils.decompose_app] in rigid.
       discriminate rigid.
     * subst f. apply silent_app_upA. now rewrite lifted.
     * congruence.
   + apply silent_app; [exact fixed|left; exact up].
   + apply silent_app; [exact fixed|right; exact silent].
Qed.
Lemma rigid_value Γ f : rigid_erasure (trans f)=true ->
 (pos_lift_value f=true) + root_up f + silent_step Γ f.
Proof.
 induction f; intro rigid.
 all: try (left; left; reflexivity).
 all: try (left; right; do 3 eexists; reflexivity).
 all: try (left; left; apply rigid_fix_spine; [reflexivity|exact rigid]).
 all: try match goal with
 | IH : _ -> _ + silent_step _ ?g |- _ + silent_step _ (tUpA _ _ ?g) =>
   destruct(IH rigid) as [[value|up]|silent];
   [left; left; exact value|right; apply silent_upA; left; exact up
   |right; apply silent_upA; right; exact silent]
 end.
 all: try match goal with
 | IH : _ -> _ + silent_step ?G ?g |- _ + silent_step _ (tApp ?na ?sA ?sB ?A ?B ?g ?a) =>
   exact(rigid_value_app G na sA sB A B g a IH rigid)
 end.
 all: exfalso; revert rigid; unfold rigid_erasure;
   match goal with |- context [AstUtils.decompose_app (trans ?c)] =>
     rewrite (template_decompose_trans (t:=c) (h:=c) (args:=[]) eq_refl) end;
   cbn [template_origin_head trans fst snd]; intro absurd; try discriminate absurd;
   destruct prim as [tag value]; destruct value; discriminate absurd.
Qed.
(** A term that erases to a cofixpoint spine is a cofixpoint value, or moves. *)
Lemma cofix_head_nofix f : template_cofix_head (trans f)=true -> fix_spine f=false.
Proof.
 intro cohead. destruct(fix_spine f) eqn:fixed; [|reflexivity].
 pose proof(fix_spine_erasure f fixed) as head.
 unfold direct_positivity_fix_head in head. unfold template_cofix_head in cohead.
 destruct(fst(AstUtils.decompose_app(trans f))); discriminate.
Qed.
Lemma cofix_value_app Γ na sA sB A B f a
 (IH:template_cofix_head (trans f)=true -> (pos_cofix_value f=true) + root_up f + silent_step Γ f)
 (cohead:template_cofix_head (trans (tApp na sA sB A B f a))=true) :
 (pos_cofix_value (tApp na sA sB A B f a)=true) + root_up (tApp na sA sB A B f a) +
 silent_step Γ (tApp na sA sB A B f a).
Proof.
 cbn [trans] in cohead. rewrite template_cofix_head_app in cohead.
 pose proof(cofix_head_nofix f cohead) as nofix.
 destruct(IH cohead) as [[value|up]|silent].
 - destruct(pos_cofix_value_cases _ value) as [head|[T0 [s0 [g0 [shape lifted]]]]].
   + left; left. apply pos_cofix_value_head. now rewrite head_cofix_app.
   + right. subst f. apply silent_app_upA. rewrite lifted. apply orb_true_r.
 - right. apply silent_app; [exact nofix|left; exact up].
 - right. apply silent_app; [exact nofix|right; exact silent].
Qed.
Lemma cofix_value_progress Γ c : template_cofix_head (trans c)=true ->
 (pos_cofix_value c=true) + root_up c + silent_step Γ c.
Proof.
 induction c; intro cohead.
 all: try (left; left; reflexivity).
 all: try (left; right; do 3 eexists; reflexivity).
 all: try match goal with
 | IH : _ -> _ + silent_step _ ?g |- _ + silent_step _ (tUpA _ _ ?g) =>
   destruct(IH cohead) as [[value|up]|silent];
   [left; left; exact value|right; apply silent_upA; left; exact up
   |right; apply silent_upA; right; exact silent]
 end.
 all: try match goal with
 | IH : _ -> _ + silent_step ?G ?g |- _ + silent_step _ (tApp ?na ?sA ?sB ?A ?B ?g ?a) =>
   exact(cofix_value_app G na sA sB A B g a IH cohead)
 end.
 all: exfalso; revert cohead; unfold template_cofix_head;
   match goal with |- context [AstUtils.decompose_app (trans ?c)] =>
     rewrite (template_decompose_trans (t:=c) (h:=c) (args:=[]) eq_refl) end;
   cbn [template_origin_head trans fst snd]; intro absurd; try discriminate absurd;
   destruct prim as [tag value]; destruct value; discriminate absurd.
Qed.
(** A term whose core is a constructor is that constructor under arity
    lifts only, or moves. *)
Inductive construct_view (Γ:context) (c:term) : Type :=
| cv_construct ind k u args : c=tConstruct ind k u args -> construct_view Γ c
| cv_upA T s' g : c=tUpA T s' g -> pos_elim_value g=true -> construct_view Γ c
| cv_up : root_up c -> construct_view Γ c
| cv_silent : silent_step Γ c -> construct_view Γ c.
Lemma construct_progress Γ c ind k u args :
 source_surface_core c=tConstruct ind k u args -> construct_view Γ c.
Proof.
 induction c; intro core; try discriminate core.
 all: try (apply cv_up; do 3 eexists; reflexivity).
 all: try (eapply cv_construct; reflexivity).
 match goal with
 | IH : _ -> construct_view Γ ?g |- construct_view Γ (tUpA ?T ?s' ?g) =>
   destruct(IH core) as [i0 k0 u0 a0 shape|T0 s0 g0 shape value|up|silent];
   [eapply cv_upA; [reflexivity|now rewrite shape]
   |eapply cv_upA; [reflexivity|now rewrite shape]
   |apply cv_silent, silent_upA; left; exact up
   |apply cv_silent, silent_upA; right; exact silent]
 end.
Qed.
(** The same view for a scrutinee that erases to a cofixpoint spine. *)
Inductive cofix_view (Γ:context) (c:term) : Type :=
| cfv_spine mfix idx args : c=mkApps (tCoFix mfix idx) args -> cofix_view Γ c
| cfv_upA T s' g : c=tUpA T s' g -> pos_elim_value g=true -> cofix_view Γ c
| cfv_up : root_up c -> cofix_view Γ c
| cfv_silent : silent_step Γ c -> cofix_view Γ c.
Lemma cofix_progress Γ c : template_cofix_head (trans c)=true -> cofix_view Γ c.
Proof.
 intro cohead. destruct(cofix_value_progress Γ c cohead) as [[value|up]|silent].
 - destruct(pos_cofix_value_cases _ value) as [head|[T0 [s0 [g0 [shape lifted]]]]].
   + destruct(head_cofix_inv _ head) as [mfix [idx [args shape]]].
     exact(cfv_spine Γ c mfix idx args shape).
   + exact(cfv_upA Γ c T0 s0 g0 shape (pos_cofix_elim_value _ lifted)).
 - exact(cfv_up Γ c up).
 - exact(cfv_silent Γ c silent).
Qed.
(** A reduction that may also peel a universe lift at the root. *)
Inductive positivity_peel_reduction (Γ:context) : term -> term -> Type :=
| ppr_refl t : positivity_peel_reduction Γ t t
| ppr_peel s s' A v : positivity_peel_reduction Γ A v -> positivity_peel_reduction Γ (tUp s s' A) v
| ppr_step t u v : positivity_step Σ Γ t u -> positivity_peel_reduction Γ u v ->
   positivity_peel_reduction Γ t v.
End LiftDrops.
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
 ∑ source, (source_surface_core t=tConstruct ind k u source) * (map trans source=args).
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
Lemma nested_case_progress Γ ci p c brs raw
 (saturated:nested_head_saturated signature c)
 (recursive:forall rawc, nested_template_reduct declarations (trans c)=Some rawc ->
    ∥ root_up c + nested_progress Σ Γ c rawc ∥)
 (reduces:nested_template_reduct declarations (trans(tCase ci p c brs))=Some raw) :
 ∥ nested_progress Σ Γ (tCase ci p c brs) raw ∥.
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 cbn [trans direct_positivity_reduct] in selected.
 destruct(template_inductive declarations ci.(ci_ind)) as [[rawmd rawbody]|] eqn:lookup; [|discriminate].
 destruct rawbody.(Ast.Env.ind_relevance) eqn:relevant; [|discriminate].
 destruct(nested_inductive_lookup_reflect translated _ _ _ lookup) as [md [body [[declared block] erased_body]]].
 pose proof(declared_inductive_lookup_gen(declared_inductive_to_gen (wfΣ:=wfΣ) declared)) as found.
 rw (template_translated_relevance _ _ _ _ _ _ erased_body) in relevant.
 assert(up_case:root_up c -> ∥ nested_progress Σ Γ (tCase ci p c brs) raw ∥).
 { intros [s1 [s2 [A0 ->]]]. apply sq.
   exact(np_silent Σ Γ _ raw _ (pos_up_case Σ Γ ci p s1 s2 A0 brs md body found relevant) eq_refl eq_refl). }
 assert(silent_case:silent_step Σ Γ c -> ∥ nested_progress Σ Γ (tCase ci p c brs) raw ∥).
 { intros [c' [step [same drop]]]. apply sq.
   refine(np_silent Σ Γ _ raw (tCase ci p c' brs)
     (pos_step_case Σ Γ ci p c c' brs md body found relevant step) _ drop).
   cbn [trans]. now rewrite same. }
 destruct(AstUtils.decompose_app (trans c)) as [head args] eqn:shape.
 assert (fallback: nested_template_reduction_guard declarations (trans c) ->
  option_map (fun t => Ast.tCase ci (template_erased_predicate p) t (map template_erased_branch brs))
   (direct_positivity_reduct declarations (trans c))=Some raw ->
  ∥ nested_progress Σ Γ (tCase ci p c brs) raw ∥).
 { intros accepted ready. destruct(direct_positivity_reduct declarations (trans c)) as [next|] eqn:step; [|discriminate].
   assert(run:nested_template_reduct declarations (trans c)=Some next) by now unfold nested_template_reduct; rw accepted.
   destruct(recursive _ run) as [[up|[x step' same drop|x step' erased]]];
     [exact(up_case up)|exact(silent_case (x;(step';(same,drop))))|].
   injection ready as <-. apply sq.
   refine(np_real Σ Γ _ _ (tCase ci p x brs)
     (pos_step_case Σ Γ ci p c x brs md body found relevant step') _).
   cbn[trans]; now rw erased. }
 cbn [trans nested_template_reduction_guard] in guard. rw shape in guard.
 destruct head; try solve [eapply fallback; eassumption].
 destruct(eqb_spec ind ci.(ci_ind)); [subst ind|discriminate].
 cbn in guard. rw lookup in guard. apply andb_and in guard as [_ full].
 destruct(nested_guarded_constructor_readback _ _ _ _ _ saturated shape full) as [source [core erased]].
 destruct(construct_progress Σ Γ c _ _ _ _ core) as [i0 k0 u0 a0 cshape|T0 s0 g0 cshape value|up|silent].
 - subst c. cbn [source_surface_core] in core. injection core as ei ek eu ea. subst i0 k0 u0 a0.
   destruct(nested_case_constructor_reflect Γ ci p _ _ _ brs raw reduces) as [[result [step erased']]].
   apply sq. exact(np_real Σ Γ _ _ result step erased').
 - subst c. apply sq.
   exact(np_silent Σ Γ _ raw _ (pos_upA_case Σ Γ ci p T0 s0 g0 brs md body found relevant value) eq_refl eq_refl).
 - exact(up_case up).
 - exact(silent_case silent).
Qed.
Lemma nested_projection_progress Γ pr u params sort c raw
 (saturated:nested_head_saturated signature c)
 (recurse:forall answer, nested_template_reduct declarations (trans c)=Some answer ->
   ∥ root_up c + nested_progress Σ Γ c answer ∥)
 (reduces:nested_template_reduct declarations (trans(tProj pr u params sort c))=Some raw) :
 ∥ nested_progress Σ Γ (tProj pr u params sort c) raw ∥.
Proof.
 assert(up_proj:root_up c -> ∥ nested_progress Σ Γ (tProj pr u params sort c) raw ∥).
 { intros [s1 [s2 [A0 ->]]]. apply sq.
   exact(np_silent Σ Γ _ raw _ (pos_up_proj Σ Γ pr u params sort s1 s2 A0) eq_refl eq_refl). }
 assert(silent_proj:silent_step Σ Γ c -> ∥ nested_progress Σ Γ (tProj pr u params sort c) raw ∥).
 { intros [c' [step [same drop]]]. apply sq.
   refine(np_silent Σ Γ _ raw (tProj pr u params sort c')
     (pos_step_proj Σ Γ pr u params sort c c' step) _ drop).
   cbn [trans]. now rewrite same. }
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 cbn [trans nested_template_reduction_guard] in guard.
 cbn [trans direct_positivity_reduct] in selected.
 destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:spine. destruct head.
 all: try (destruct(direct_positivity_reduct declarations (trans c)) as [next|] eqn:step; [|discriminate];
   assert (substep:nested_template_reduct declarations (trans c)=Some next) by
    (unfold nested_template_reduct; now rw guard step);
   destruct(recurse _ substep) as [[up|[x step' same drop|x step' erased]]];
   [exact(up_proj up)|exact(silent_proj (x;(step';(same,drop))))|];
   injection selected as <-; apply sq;
   refine(np_real Σ Γ _ _ (tProj pr u params sort x) (pos_step_proj Σ Γ pr u params sort c x step') _);
   cbn [trans]; now rw erased).
 - destruct(eqb_spec ind pr.(proj_ind)); [subst ind|discriminate].
   destruct idx; [|discriminate].
   destruct(nested_guarded_constructor_readback _ _ _ _ _ saturated spine guard)
     as [source [core erased]].
   cbn in selected. rw -erased nth_error_map in selected.
   destruct(nth_error source (pr.(proj_npars)+pr.(proj_arg))) as [argument|] eqn:found; [|discriminate].
   injection selected as <-.
   destruct(construct_progress Σ Γ c _ _ _ _ core) as [i0 k0 u1 a0 cshape|T0 s0 g0 cshape value|up|silent].
   + subst c. cbn [source_surface_core] in core. injection core as ei ek eu ea. subst i0 k0 u1 a0.
     apply sq. eapply np_real; [eapply pos_proj; exact found|reflexivity].
   + subst c. apply sq.
     exact(np_silent Σ Γ _ _ _ (pos_upA_proj Σ Γ pr u params sort T0 s0 g0 value) eq_refl eq_refl).
   + exact(up_proj up).
   + exact(silent_proj silent).
 - assert(cohead:template_cofix_head (trans c)=true) by (unfold template_cofix_head; now rewrite spine).
   destruct(cofix_progress Σ Γ c cohead) as [mfix0 idx0 args0 cshape|T0 s0 g0 cshape value|up|silent].
   + subst c. rewrite trans_mkApps in spine.
     change (trans (tCoFix mfix0 idx0)) with (Ast.tCoFix (map template_erased_definition mfix0) idx0) in spine.
     rewrite (AstUtils.decompose_app_mkApps (Ast.tCoFix (map template_erased_definition mfix0) idx0) _ eq_refl) in spine.
     injection spine as definitions index arguments. subst mfix idx args.
     rw trans_unfold_cofix in selected.
     destruct(unfold_cofix mfix0 idx0) as [[narg body]|] eqn:unfolding; [|discriminate].
     injection selected as <-. apply sq.
     refine(np_real Σ Γ _ _ (tProj pr u params sort (mkApps body args0))
       (pos_cofix_proj Σ Γ pr u params sort mfix0 idx0 args0 narg body unfolding) _).
     cbn [trans]. now rw trans_mkApps.
   + subst c. apply sq.
     exact(np_silent Σ Γ _ _ _ (pos_upA_proj Σ Γ pr u params sort T0 s0 g0 value) eq_refl eq_refl).
   + exact(up_proj up).
   + exact(silent_proj silent).
Qed.
Lemma nested_fix_progress Γ ds idx args raw
 (saturated:forallb (fun a=>nested_head_saturated signature a.(aa_arg)) args)
 (recurse:forall n a rawarg, nth_error args n=Some a ->
   nested_template_reduct declarations (trans a.(aa_arg))=Some rawarg ->
   ∥ root_up a.(aa_arg) + nested_progress Σ Γ a.(aa_arg) rawarg ∥)
 (reduces:nested_template_reduct declarations (trans(mkApps (tFix ds idx) args))=Some raw) :
 ∥ nested_progress Σ Γ (mkApps (tFix ds idx) args) raw ∥.
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 rw trans_mkApps direct_positivity_reduct_fix /direct_positivity_fix trans_fix_relevance_eq trans_unfold_fix in selected.
 try fold(fix_recursive_relevance ds idx) in selected.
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
   rw trans_fix_relevance_eq trans_unfold_fix in guard. try fold(fix_recursive_relevance ds idx) in guard.
   assert(chosen_raw:nth_error (map (fun a=>trans a.(aa_arg)) (a0::args)) narg=Some(trans a.(aa_arg))) by now rw nth_error_map chosen.
   rw relevance unfolding in guard. cbn [option_map fst snd] in guard. rw chosen_raw in guard. cbn [option_map fst snd] in guard.
   destruct(AstUtils.decompose_app (trans a.(aa_arg))) as [head arguments]. destruct head; try exact guard.
   all: rw direct_positivity_select_nth chosen_raw /= in guard; exact guard. }
 destruct(nth_error_split_at args narg a chosen) as [split_args prefix].
 set(Fargs:=fun x=>firstn narg args ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) x :: skipn (S narg) args).
 assert(wholeArgs:Fargs a.(aa_arg)=args).
 { unfold Fargs. clear -split_args. destruct a. symmetry. exact split_args. }
 assert(Ferase:forall x, trans x=trans a.(aa_arg) ->
   trans(mkApps (tFix ds idx) (Fargs x))=trans(mkApps (tFix ds idx) (Fargs a.(aa_arg)))).
 { intros x e. unfold Fargs. rw !trans_mkApps !map_app /= e. reflexivity. }
 assert(finish:forall result, nested_progress Σ Γ (mkApps (tFix ds idx) (Fargs a.(aa_arg))) result ->
   ∥ nested_progress Σ Γ (mkApps (tFix ds idx) args) result ∥).
 { rewrite wholeArgs. intros result progress. exact(sq progress). }
 set(a0:=mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) a.(aa_arg)).
 assert(up_arg:forall result, root_up a.(aa_arg) ->
   ∥ nested_progress Σ Γ (mkApps (tFix ds idx) args) result ∥).
 { intros result [s1 [s2 [B0 shape]]]. apply finish.
   refine(np_silent Σ Γ _ result (mkApps (tFix ds idx) (Fargs B0))
     (pos_up_fix_arg Σ Γ ds idx (firstn narg args) a0 (skipn (S narg) args) s1 s2 B0 narg body
        relevance unfolding prefix shape) (Ferase B0 _) eq_refl).
   now rewrite shape. }
 assert(silent_arg:forall result, silent_step Σ Γ a.(aa_arg) ->
   ∥ nested_progress Σ Γ (mkApps (tFix ds idx) args) result ∥).
 { intros result [x [step [same drop]]]. apply finish.
   exact(np_silent Σ Γ _ result (mkApps (tFix ds idx) (Fargs x))
     (pos_fix_arg Σ Γ ds idx (firstn narg args) a0 (skipn (S narg) args) x narg body
        relevance unfolding prefix step) (Ferase x same) drop). }
 destruct(AstUtils.decompose_app (trans a.(aa_arg))) as [head arguments] eqn:decomposed.
 destruct head; try (cbn [fst] in selected).
 all: lazymatch type of selected with
 | context [direct_positivity_select _ _ _] =>
   rw direct_positivity_select_nth nth_error_map chosen /= in selected;
   destruct(direct_positivity_reduct declarations (trans a.(aa_arg))) as [next|] eqn:step;
   [|discriminate];
   assert(run:nested_template_reduct declarations (trans a.(aa_arg))=Some next) by
     (unfold nested_template_reduct; now rw guarded step);
   destruct(recurse _ _ _ chosen run) as [[up|[x step' same drop|x step' erased]]];
   [exact(up_arg _ up)|exact(silent_arg _ (x;(step';(same,drop))))|];
   injection selected as <-; apply finish;
   refine(np_real Σ Γ _ _ (mkApps(tFix ds idx) (Fargs x))
     (pos_fix_arg Σ Γ ds idx (firstn narg args) a0 (skipn (S narg) args) x narg body
        relevance unfolding prefix step') _);
   unfold Fargs; cbn [trans]; rw trans_mkApps map_app firstn_map /= skipn_map erased; reflexivity
 | _ => idtac
 end.
 assert(argument:nested_head_saturated signature a.(aa_arg)).
 { pose proof(forallb_nth_error _ _ narg saturated) as valid. now rw chosen in valid. }
 destruct(nested_guarded_constructor_readback _ _ _ _ _ argument decomposed guarded)
   as [source [core erased]].
 injection selected as <-.
 destruct(construct_progress Σ Γ a.(aa_arg) _ _ _ _ core) as [i0 k0 u0 c0 cshape|T0 s0 g0 cshape value|up|silent].
 - apply sq. eapply np_real.
   + eapply pos_fix; [exact relevance|exact unfolding|].
     unfold is_constructor. rw nth_error_map chosen /=. exact (eq_ind_r (fun x => isConstruct_app x = true) (eq_refl : isConstruct_app (tConstruct i0 k0 u0 c0) = true) cshape).
   + rw trans_mkApps. reflexivity.
 - apply finish.
   refine(np_silent Σ Γ _ _ (mkApps (tFix ds idx) (Fargs g0))
     (pos_upA_fix_arg Σ Γ ds idx (firstn narg args) a0 (skipn (S narg) args) T0 s0 g0 narg body
        relevance unfolding prefix cshape value) (Ferase g0 _) eq_refl).
   now rewrite cshape.
 - exact(up_arg _ up).
 - exact(silent_arg _ silent).
Qed.

Theorem nested_positivity_reduct_progress t : forall Γ raw,
 nested_head_saturated signature t ->
 nested_template_reduct declarations (trans t)=Some raw ->
 ∥ root_up t + nested_progress Σ Γ t raw ∥.
Proof.
 induction t as [t ih] using(well_founded_induction(well_founded_ltof term size)).
 intros Γ raw saturated reduces.
 destruct(fix_spine t) eqn:fixhead.
 - unfold fix_spine in fixhead. destruct(decompose_app t) as [head args] eqn:spine.
   destruct head; try discriminate fixhead.
   pose proof(decompose_app_inv spine) as shape. subst t.
   rw nested_head_saturated_spine in saturated. apply andb_and in saturated as [_ arguments].
   assert(progress:∥ nested_progress Σ Γ (mkApps (tFix mfix idx) args) raw ∥).
   { eapply nested_fix_progress; [exact arguments| |exact reduces].
     intros n a answer chosen step. eapply ih; [| |exact step].
     + unfold ltof. rw size_mkApps. pose proof(nth_error_size (annot_size size) chosen).
       unfold annot_size in *. lia.
     + pose proof(forallb_nth_error _ _ n arguments) as valid. now rw chosen in valid. }
   destruct progress as [progress]. apply sq. right. exact progress.
 - destruct t as [n|name|e args|s|s s' A|na sa sb A B|na sa sb A B b|na sb b A body B|
      na sa sb A B f a|kn inst|ind inst args|ind k inst args|ci p c brs|
      pr inst pars s c|ds idx|ds idx|prim|T s' g| native_ind native_value ].
   all: try (cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct] in reduces; discriminate).
   + apply sq. left. do 3 eexists. reflexivity.
   + cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct] in reduces.
     injection reduces as <-. apply sq. right. eapply np_real; [apply pos_zeta|now rw trans_subst].
   + rw fix_spine_app in fixhead. cbn [nested_head_saturated] in saturated.
     apply andb_and in saturated as [sf sa0]. cbn [trans] in reduces.
     assert(moves:root_up f + silent_step Σ Γ f ->
       ∥ root_up (tApp na sa sb A B f a) + nested_progress Σ Γ (tApp na sa sb A B f a) raw ∥).
     { intro moving. apply sq. right. apply np_of_silent.
       exact(silent_app Σ Γ na sa sb A B f a fixhead moving). }
     destruct(nested_reduct_extra declarations (trans f) (trans a) raw
       (direct_positivity_trans_nonempty f) reduces) as [rigid|[next [step produced]]].
     * destruct(rigid_value Σ Γ f rigid) as [[value|up]|silent];
         [|exact(moves (inl up))|exact(moves (inr silent))].
       destruct(lift_value_cases f value)
         as [[[na' [sA' [sB' [A' [B' [b' shape]]]]]]|[T0 [s0 [g0 [shape lifted]]]]]|absurd].
       -- subst f.
          cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct Ast.mkApps] in reduces.
          injection reduces as <-. apply sq. right. eapply np_real; [apply pos_beta|now rw trans_subst].
       -- subst f. apply sq. right. apply np_of_silent. apply silent_app_upA. now rewrite lifted.
       -- congruence.
     * subst raw.
       destruct(ih f ltac:(unfold ltof; cbn; lia) Γ _ sf step) as [[up|[x step' same drop|x step' erased]]].
       -- exact(moves (inl up)).
       -- exact(moves (inr (x;(step';(same,drop))))).
       -- apply sq. right.
          refine(np_real Σ Γ _ _ (tApp na sa sb A B x a) (pos_step_app Σ Γ na sa sb A B f x a fixhead step') _).
          cbn[trans]; now rw erased.
   + cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct] in reduces.
     destruct(template_lookup declarations kn) as [[rawcb|rawmd]|] eqn:lookup; try discriminate.
     destruct(nested_lookup_reflect translated _ _ lookup) as [[cb|md] [found translated_decl]];
       [|cbn [trans_global_decl] in translated_decl; destruct(trans_minductive_body kn md); discriminate].
     cbn [trans_global_decl] in translated_decl. injection translated_decl as <-.
     change (option_map (subst_instance inst) (option_map trans cb.(cst_body))=Some raw) in reduces.
     destruct cb.(cst_body) as [body|] eqn:defined; [|discriminate]. injection reduces as <-.
     assert(declared:declared_constant Σ kn cb) by now apply declared_constant_from_gen.
     apply sq. right. eapply np_real.
     * eapply pos_delta; [exact found|exact defined|exact(declared_constant_closed_body _ _ _ _ wfΣ declared defined)].
     * now rw trans_subst_instance.
   + destruct args; discriminate reduces.
   + destruct args; discriminate reduces.
   + cbn [nested_head_saturated] in saturated. apply andb_and in saturated as [front _].
     apply andb_and in front as [_ scrutinee].
     assert(progress:∥ nested_progress Σ Γ (tCase ci p c brs) raw ∥).
     { eapply nested_case_progress; [exact scrutinee| |exact reduces].
       intros answer step. eapply ih; [unfold ltof; cbn; lia|exact scrutinee|exact step]. }
     destruct progress as [progress]. apply sq. right. exact progress.
   + assert(progress:∥ nested_progress Σ Γ (tProj pr inst pars s c) raw ∥).
     { eapply nested_projection_progress; [exact saturated| |exact reduces].
       intros answer step. eapply ih; [unfold ltof; cbn; lia|exact saturated|exact step]. }
     destruct progress as [progress]. apply sq. right. exact progress.
   + destruct prim as [tag value]. destruct value; discriminate reduces.
   + cbn [nested_head_saturated] in saturated. cbn [trans] in reduces.
     destruct(ih g ltac:(unfold ltof; cbn; lia) Γ raw saturated reduces) as [[up|[x step same drop|x step erased]]].
     * apply sq. right. apply np_of_silent, silent_upA. left. exact up.
     * apply sq. right. apply np_of_silent, silent_upA. right. exact(x;(step;(same,drop))).
     * apply sq. right. exact(np_real Σ Γ _ _ (tUpA T s' x) (pos_step_upA Σ Γ T s' g x step) erased).
Qed.
End StructuralReflection.

(** Iterating the progress step: the silent steps and the root peels lower
    [lift_debt], so they end at the one step that the Template reduct
    performs. *)
Section IteratedReflection.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext} (wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (signature:nested_head_signature) (models:nested_signature_models Σ signature).
Theorem nested_positivity_reduct_reflect t : forall Γ raw,
 nested_head_saturated signature t ->
 nested_template_reduct declarations (trans t)=Some raw ->
 ∥ ∑ u result, positivity_peel_reduction Σ Γ t u * (trans u=trans t) *
     positivity_step Σ Γ u result * (trans result=raw) ∥.
Proof.
 induction t as [t ih] using(well_founded_induction(well_founded_ltof term lift_debt)).
 intros Γ raw saturated reduces.
 destruct(nested_positivity_reduct_progress wfΣ translated signature models t Γ raw saturated reduces)
   as [[[s1 [s2 [A0 shape]]]|[u step same drop|u step erased]]].
 - subst t. cbn [nested_head_saturated] in saturated. cbn [trans] in reduces.
   destruct(ih A0 ltac:(unfold ltof; cbn [lift_debt]; lia) Γ raw saturated reduces)
     as [[u [result [[[chain same] step] erased]]]].
   apply sq. exists u, result. split; [split; [split|]|].
   + apply ppr_peel. exact chain.
   + exact same.
   + exact step.
   + exact erased.
 - destruct(positivity_silent_debt step drop) as [smaller _].
   assert(reduces':nested_template_reduct declarations (trans u)=Some raw) by now rewrite same.
   assert(saturated':nested_head_saturated signature u)
     by (eapply nested_head_saturated_step; eassumption).
   destruct(ih u smaller Γ raw saturated' reduces') as [[v [result [[[chain same'] step'] erased]]]].
   apply sq. exists v, result. split; [split; [split|]|].
   + exact(ppr_step Σ Γ t u v step chain).
   + now rewrite same'.
   + exact step'.
   + exact erased.
 - apply sq. exists t, u. split; [split; [split|]|].
   + apply ppr_refl.
   + reflexivity.
   + exact step.
   + exact erased.
Qed.
End IteratedReflection.
(** A chain of root peels and steps keeps closedness and saturation. *)
Lemma positivity_peel_closed {cf:checker_flags} (Σ:global_env_ext) Γ t u :
 positivity_peel_reduction Σ Γ t u -> forall k, closedn k t -> closedn k u.
Proof.
 induction 1 as [x|s0 s1 A v chain ih|x y v first chain ih]; intros k closed.
 - exact closed.
 - apply ih. exact closed.
 - apply ih. exact(positivity_step_closed _ _ _ _ first k closed).
Qed.
Lemma positivity_peel_saturated {cf:checker_flags} {gc:GuardChecker} {pc:PositivityCriterion} {pst:PositivityStable}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext} (wfΣ:wf Σ)
 (signature:nested_head_signature) (models:nested_signature_models Σ signature) Γ t u :
 positivity_peel_reduction Σ Γ t u -> nested_head_saturated signature t -> nested_head_saturated signature u.
Proof.
 induction 1 as [x|s0 s1 A v chain ih|x y v first chain ih]; intro saturated.
 - exact saturated.
 - apply ih. exact saturated.
 - apply ih. exact(nested_head_saturated_step wfΣ signature models _ _ _ first saturated).
Qed.

(** * TemplateNestedPositivityReductionSimulation *)

Set Default Goal Selector "1".
(** The structural reduction guard preserves reductions of typed inputs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICCases PCUICEquality PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICBranchInstantiation.
Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectPositivity PCUICNestedPositivitySpec TemplateNestedPositivityChecker.
Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment
 TemplateConversionHeadReduction TemplateConversionCase TemplateConversionSimulation.
Local Open Scope type_scope.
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
   (ltac:(rw trans_fix_relevance_eq; exact relevant))
   (ltac:(now rw trans_unfold_fix unfolded))).
 rw nth_error_map direct_positivity_select_nth nth_error_map.
 destruct(nth_error args narg) as [a|]; cbn; [|reflexivity].
 destruct(AstUtils.decompose_app(trans a.(aa_arg))) as [head actual].
 destruct head; reflexivity.
Qed.

Section Simulation.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext}
 (wfΣ:wf Σ) (hInj:DeepTypeCtorInjStatement Σ) (hNorm:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations}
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
(** A typed step that is not silent is simulated by the ordinary reducer. *)
Lemma nested_real_step_trans Γ t u (step:positivity_step Σ Γ t u) T (typed:typing Σ Γ t T)
 (real:positivity_drop step=false) :
 direct_positivity_reduct declarations (trans t)=Some(trans u).
Proof.
 pose proof(direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ typed) as simulated.
 rw real in simulated. exact simulated.
Qed.
(** The guard passes at the source of every typed step that is not silent.
    A silent step (the drop or the push of an arity lift, TO_REVIEW notes 98
    and 101) leaves the erasure alone and says nothing about its guard. *)
Theorem nested_typed_reduction_guard Γ t u (step:positivity_step Σ Γ t u) :
 forall T, typing Σ Γ t T -> positivity_drop step=false ->
 nested_template_reduction_guard declarations (trans t)=true.
Proof.
 induction step; intros result_type typed real; cbn[positivity_drop] in real; try discriminate real.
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
   pose proof(nested_real_step_trans _ _ _ step _ argument real) as reduced.
   pose proof(direct_positivity_reduct_nonvalue _ _ _ reduced) as nonvalue.
   rw (nested_reduction_guard_fix_trans _ _ _ _ _ _ e e0) selected.
   destruct(AstUtils.decompose_app(trans a.(aa_arg))) as [head actual] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(IHstep _ argument real).
 - pose proof(nested_real_step_trans _ _ _ step _ (annotated_app_head typed) real) as reduced.
   cbn[trans].
   rw (nested_reduction_guard_snoc declarations _ (trans a) _ (direct_positivity_trans_nonempty f) reduced).
   exact(IHstep _ (annotated_app_head typed) real).
 - destruct(ComputationalSoundness.annotated_case_parts typed)
     as [ps [md [body [declared [returned [scrutinee [side branches]]]]]]].
   pose proof(nested_real_step_trans _ _ _ step _ scrutinee real) as reduced.
   pose proof(direct_positivity_reduct_nonvalue _ _ _ reduced) as nonvalue.
   cbn[trans nested_template_reduction_guard].
   destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(IHstep _ scrutinee real).
 - destruct(annotated_projection_inversion typed)
     as [md [body [cd [pd [declared [consistent [scrutinee rest]]]]]]].
   pose proof(nested_real_step_trans _ _ _ step _ scrutinee real) as reduced.
   pose proof(direct_positivity_reduct_nonvalue _ _ _ reduced) as nonvalue.
   cbn[trans nested_template_reduction_guard].
   destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(IHstep _ scrutinee real).
 - destruct(ComputationalSoundness.inversion_tUpA_parts typed)
     as (na' & sA' & sB' & A' & B' & s & sT & sU & eP & hg & rest).
   exact(IHstep _ hg real).
Qed.

(** A silent step keeps the erasure; every other typed step is a step of the
    guarded reducer. *)
Theorem nested_positivity_step_trans Γ t u (step:positivity_step Σ Γ t u)
 T (typed:typing Σ Γ t T) :
 if positivity_drop step then trans u=trans t
 else nested_template_reduct declarations (trans t)=Some(trans u).
Proof.
 pose proof(direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ typed) as simulated.
 pose proof(nested_typed_reduction_guard _ _ _ step _ typed) as guarded.
 destruct(positivity_drop step); [exact simulated|].
 unfold nested_template_reduct. rw (guarded eq_refl). exact simulated.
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
Import TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectPositivity PCUICNestedPositivitySpec TemplateNestedPositivityChecker.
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
 positivity_drop step=false -> nested_erased_nonvalue(trans t).
Proof.
 induction step; cbn[positivity_drop]; intro real; try discriminate real; cbn[trans]; try exact I.
 - rw trans_mkApps. cbn[trans]. rw nested_erased_nonvalue_apps. exact I.
 - rw trans_mkApps. cbn[trans]. rw nested_erased_nonvalue_apps. exact I.
 - rw nested_erased_nonvalue_apps. exact(IHstep real).
 - exact(IHstep real).
Qed.
Lemma positivity_drop_erasure Σ Γ t u (step:positivity_step Σ Γ t u) :
 positivity_drop step=true -> trans u=trans t.
Proof.
 induction step; cbn[positivity_drop]; intro drop; try discriminate drop.
 all: try specialize (IHstep drop).
 all: first
  [reflexivity
  |cbn[trans]; rw IHstep; reflexivity
  |rw !trans_mkApps !map_app; cbn[map aa_arg]; rw IHstep; reflexivity
  |rw !trans_mkApps !map_app; cbn[map aa_arg];
   match goal with e : aa_arg _ = _ |- _ => rw e end; reflexivity
  |rw trans_up_at; reflexivity
  |match goal with |- context [up_at ?X _ _] => generalize X end;
   let arity := fresh "arity" in intro arity; destruct arity; reflexivity].
Qed.

Section Simulation.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Let view:=template_completed_environment_view wfΣ declarations translated.
Theorem nested_structural_step_trans Γ t u (step:positivity_step Σ Γ t u) :
 positivity_drop step=false ->
 nested_template_reduction_guard declarations (trans t)=true ->
 direct_positivity_reduct declarations (trans t)=Some(trans u).
Proof.
 induction step; cbn[positivity_drop]; intros real guard; try discriminate real.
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
 - eapply direct_positivity_step_fix_arg; try eassumption. apply (IHstep real).
   assert(selected:nth_error(pre++a::suffix) narg=Some a).
   { rw -e1 (nth_error_app_ge pre (a::suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
   rw(nested_reduction_guard_fix_trans _ _ _ _ _ _ e e0) selected in guard.
   pose proof(nested_step_erased_nonvalue _ _ _ _ step real) as nonvalue.
   unfold nested_erased_nonvalue in nonvalue.
   destruct(AstUtils.decompose_app(trans a.(aa_arg))) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; exact guard.
 - assert(child:nested_template_reduction_guard declarations(trans f)=true).
   { cbn[trans] in guard.
     exact(nested_reduction_guard_unapp declarations _ _ (direct_positivity_trans_nonempty f) guard). }
   cbn[trans].
   exact(direct_positivity_reduct_apps declarations _ _ [trans a] (IHstep real child)
     (direct_positivity_trans_nonempty f)).
 - assert(declared:declared_inductive Σ ci.(ci_ind) mdecl idecl).
   { apply declared_inductive_from_gen. exact(lookup_inductive_declared _ _ _ _ e). }
   destruct(template_declared_inductive wfΣ translated declared) as [rawmd [rawbody [[block body] lookup]]].
   pose proof(nested_step_erased_nonvalue _ _ _ _ step real) as nonvalue.
   unfold nested_erased_nonvalue in nonvalue.
   assert(child_guard:nested_template_reduction_guard declarations(trans c)=true).
   { cbn[trans nested_template_reduction_guard] in guard.
     destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
     cbn[fst] in nonvalue. destruct head; try contradiction; exact guard. }
   specialize(IHstep real child_guard).
   cbn[trans direct_positivity_reduct]. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e0.
   destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; now rw IHstep.
 - pose proof(nested_step_erased_nonvalue _ _ _ _ step real) as nonvalue.
   unfold nested_erased_nonvalue in nonvalue.
   assert(child_guard:nested_template_reduction_guard declarations(trans c)=true).
   { cbn[trans nested_template_reduction_guard] in guard.
     destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
     cbn[fst] in nonvalue. destruct head; try contradiction; exact guard. }
   specialize(IHstep real child_guard).
   cbn[trans direct_positivity_reduct].
   destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; now rw IHstep.
 - exact(IHstep real guard).
Qed.
Corollary nested_guarded_structural_step_trans Γ t u (step:positivity_step Σ Γ t u)
 (real:positivity_drop step=false) (guard:nested_template_reduction_guard declarations(trans t)=true) :
 nested_template_reduct declarations(trans t)=Some(trans u).
Proof.
 unfold nested_template_reduct. rw guard.
 exact(nested_structural_step_trans _ _ _ step real guard).
Qed.

End Simulation.
