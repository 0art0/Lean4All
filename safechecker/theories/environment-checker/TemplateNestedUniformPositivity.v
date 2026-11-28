(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedUniformPositivity *)

(** The positivity check of the public nested kernel combines nested
    positivity with declaration uniformity on the completed block.
    Its soundness link concludes the uniform comparison criterion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary
 PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectInductiveCorrectness TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel TemplateNestedPositivityTypedChecker.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction TemplateDirectPositivity PCUICNestedPositivitySpec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require PCUICUniformParameters PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICComparisonPositivity PCUICLiftSubst PCUICUniformDeclaration.
From MetaRocq.SafeChecker Require Import TemplateDirectInductive.
From MetaRocq.SafeChecker Require TemplateDeclarationUniformityKernel TemplateNestedPositivityLinks TemplateDeclarationUniformity TemplateNestedPositivitySoundness TemplateStaged TemplateNestedPositivityChecker PCUICNestedPositivityNormalization TemplateDirectPositivity.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateNestedPositivityTermination TemplateUniformityPrimitives.
From MetaRocq.Template Require Ast AstUtils.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import PCUICUniformParameters.
Import TemplateDeclarationUniformity TemplateNestedPositivitySoundness.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectInductiveCorrectness TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel TemplateNestedPositivityTypedChecker PartialFixpoint TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction TemplateDirectPositivity PCUICNestedPositivitySpec.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICUniformParameters PCUICGuardSpecification PCUICTelescopeWf PCUICPositivityDefault PCUICComparisonPositivity PCUICLiftSubst.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateUniformityPrimitives TemplateDeclarationUniformity TemplateStaged TemplateNestedPositivityReflection TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.SafeChecker Require TemplateConstructorReadback TemplateIndCheck TemplateBlockReadback.
From MetaRocq.PCUIC Require PCUICUniformPositivity.
Import TemplateDeclarationUniformityKernel TemplateNestedPositivityLinks PCUICPrimitiveFree PCUICUniformPositivity.
Import TemplateIndCheck TemplateConstructorReadback TemplateBlockReadback TemplateStaged TemplateNestedPositivityChecker.

(** ** The executable check *)

(** [declaration_uniform_source], read from a block signature. *)
Definition declaration_uniform_signature_source kn (signature:template_mutual_signature) i
 (cd:Ast.Env.constructor_body) :=
 let u := Instance.of_level_instance (Universes.abstract_instance signature.(signature_universes)) in
 let params := signature.(signature_params) in
 let members := #|signature.(signature_bodies)| in
 let fields := name_block_context kn members #|params| u cd.(Ast.Env.cstr_args) in
 let indices := map (name_inductive_block kn members (#|params| + #|fields|) u)
   cd.(Ast.Env.cstr_indices) in
 template_expand_lets params (template_products fields
   (Ast.mkApps (Ast.tInd (mkInd kn i) u) (template_variables params #|fields| ++ indices))).

(** The universes the uniformity check of a block reads with: the block's
    own constraints over the global ones, and the quotient names of the
    staged environment. They do not depend on the constructor, so the check
    of a body prepares them once for all of its constructors. *)
Definition declaration_uniform_signature_universes declarations environment kn
 (signature:template_mutual_signature) :=
 template_environment_universes
   (UnivConstraintSet.union (constraints_of_udecl signature.(signature_universes))
     environment.(nested_global_constraints)) environment.(nested_retroknowledge)
   (staged_summary_of (stage_arities declarations kn signature)).

(** [declaration_uniform_constructor], read from a block signature, with the
    universes of the block already prepared. *)
Definition declaration_uniform_signature_constructor_with declarations universes kn
 (signature:template_mutual_signature) i cd : partial bool :=
 if Nat.leb signature.(signature_npars_rec) signature.(signature_npars) then
 let nrec := signature.(signature_npars_rec) in
 let staged := stage_arities declarations kn signature in
 let source_declarations := staged_completed_view staged in
 let run := nested_staged_reader staged universes in
 let parameters := firstn nrec (map Ast.tRel (List.rev (seq 0 signature.(signature_npars)))) in
 p_bind (declaration_uniform_abstraction source_declarations run (mkInd kn i) (mkInd kn i)
   (Instance.of_level_instance (Universes.abstract_instance signature.(signature_universes)))
   #|signature.(signature_bodies)| nrec
   (nested_typed_parameter_context signature.(signature_params)) parameters
   (declaration_uniform_signature_source kn signature i cd))
   (fun result => p_ret (match result with Some _ => true | None => false end))
 else p_ret false.

(** [declaration_uniform_constructor], read from a block signature. *)
Definition declaration_uniform_signature_constructor declarations environment kn
 (signature:template_mutual_signature) i cd : partial bool :=
 declaration_uniform_signature_constructor_with declarations
   (declaration_uniform_signature_universes declarations environment kn signature) kn signature i cd.

Fixpoint declaration_uniform_signature_constructors_with declarations universes kn signature i constructors : partial bool :=
 match constructors with
 | [] => p_ret true
 | cd :: rest => p_bind (declaration_uniform_signature_constructor_with declarations universes kn signature i cd)
   (fun accepted => if accepted then
     declaration_uniform_signature_constructors_with declarations universes kn signature i rest
     else p_ret false)
 end.

(** The universes are prepared once per body, before its constructors are
    checked. *)
Definition declaration_uniform_signature_constructors declarations environment kn signature i constructors : partial bool :=
 match constructors with
 | [] => p_ret true
 | _ :: _ =>
   let universes := declaration_uniform_signature_universes declarations environment kn signature in
   declaration_uniform_signature_constructors_with declarations universes kn signature i constructors
 end.

Lemma declaration_uniform_signature_constructors_cons declarations environment kn signature i cd rest :
 declaration_uniform_signature_constructors declarations environment kn signature i (cd :: rest) =
 p_bind (declaration_uniform_signature_constructor declarations environment kn signature i cd)
   (fun accepted => if accepted then
     declaration_uniform_signature_constructors declarations environment kn signature i rest
     else p_ret false).
Proof.
 assert (same : declaration_uniform_signature_constructors_with declarations
   (declaration_uniform_signature_universes declarations environment kn signature) kn signature i rest =
   declaration_uniform_signature_constructors declarations environment kn signature i rest)
   by (destruct rest; reflexivity).
 cbn [declaration_uniform_signature_constructors declaration_uniform_signature_constructors_with].
 now rw same.
Qed.

Lemma declaration_uniform_constructor_signature declarations environment kn md i cd :
 declaration_uniform_constructor declarations environment kn md i cd =
 declaration_uniform_signature_constructor declarations environment kn (completed_mutual_signature md) i cd.
Proof.
 unfold declaration_uniform_constructor, declaration_uniform_signature_constructor,
   declaration_uniform_signature_constructor_with, declaration_uniform_signature_universes,
   declaration_uniform_source, declaration_uniform_signature_source, nested_template_instance.
 cbn [completed_mutual_signature signature_npars signature_npars_rec signature_params
   signature_bodies signature_universes].
 rw length_map. reflexivity.
Qed.

Lemma declaration_uniform_signature_constructors_accept declarations environment kn signature i constructors
 (each:forall cd,In cd constructors ->
   declaration_uniform_signature_constructor declarations environment kn signature i cd ↦ true) :
 declaration_uniform_signature_constructors declarations environment kn signature i constructors ↦ true.
Proof.
 induction constructors as [|head rest ih]; [apply hasdef_ret|].
 rw declaration_uniform_signature_constructors_cons.
 eapply hasdef_bind; [exact (each head (or_introl eq_refl))|].
 exact (ih (fun cd member=>each cd (or_intror member))).
Qed.

Lemma declaration_uniform_signature_constructors_observations declarations environment kn signature i constructors :
 declaration_uniform_signature_constructors declarations environment kn signature i constructors ↦ true ->
 forall cd, In cd constructors ->
 declaration_uniform_signature_constructor declarations environment kn signature i cd ↦ true.
Proof.
 induction constructors as [|head rest ih]; intros execution cd present; [destruct present|].
 rw declaration_uniform_signature_constructors_cons in execution.
 apply uniform_bind_observation in execution as [[|] [first remaining]];
   [|apply uniform_return_observation in remaining; discriminate].
 destruct present as [<-|present]; [exact first|exact (ih remaining cd present)].
Qed.

(** Refine acceptance by checking recorded uniform parameters against the
    same completed block and environment prefix. *)
Definition nested_uniform_positivity_check (base:nested_positivity_check) : nested_positivity_check :=
 fun declarations environment kn block =>
  p_bind (base declarations environment kn block)
   (fun accepted => if accepted then declaration_uniform_block declarations environment kn block
                    else p_ret false).

(** The production instance of the public nested kernel. *)
Definition template_uniform_positivity_check : nested_positivity_check :=
 nested_uniform_positivity_check template_nested_positivity_check.

(** ** Soundness *)

Definition signature_constructor_source kn md i s (cd:constructor_body) :=
 expand_lets md.(ind_params) (it_mkProd_or_LetIn cd.(cstr_args) s (cstr_concl kn md i cd)).

Lemma declaration_uniform_signature_source_trans kn md i s cd :
 declaration_uniform_signature_source kn (trans_mutual_signature md) i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) =
 trans (signature_constructor_source kn md i s cd).
Proof.
 pose proof (translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) cd) as [fields [indices ctype]].
 assert (field_count :
   #|(trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) cd).(Ast.Env.cstr_args)| = #|trans_local cd.(cstr_args)|).
 { unfold trans_constructor_body, abstract_block_context. cbn. apply mapi_length. }
 rw field_count trans_local_length in indices.
 unfold declaration_uniform_signature_source.
 cbn [trans_mutual_signature signature_params signature_bodies signature_universes].
 fold (abstract_ind_instance md).
 rw length_map trans_local_length fields trans_local_length indices
   template_variables_trans -map_app.
 change (template_expand_lets (trans_local md.(ind_params))
   (template_products (trans_local cd.(cstr_args)) (trans (cstr_concl kn md i cd))) =
   trans (signature_constructor_source kn md i s cd)).
 rw (template_products_trans _ s).
 symmetry. apply trans_expand_lets.
Qed.

Lemma declaration_uniform_signature_setup (Σ:global_env) declarations kn md i s cd
 (prefix:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations):
 declaration_uniform_signature_constructor declarations (nested_positivity_environment_of Σ) kn
   (trans_mutual_signature md) i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) =
 if Nat.leb md.(ind_npars_rec) md.(ind_npars) then
 let staged:=stage_arities declarations kn (trans_mutual_signature md) in
 p_bind (declaration_uniform_abstraction (staged_completed_view staged)
   (nested_staged_reader staged (template_universes (arities_env (Σ,md.(ind_universes)) kn md)))
   (mkInd kn i) (mkInd kn i) (abstract_ind_instance md) #|md.(ind_bodies)| md.(ind_npars_rec)
   (trans_local (smash_context [] md.(ind_params)))
   (map Ast.tRel (firstn md.(ind_npars_rec) (List.rev (seq 0 md.(ind_npars)))))
   (trans (signature_constructor_source kn md i s cd)))
   (fun result=>p_ret(match result with Some _=>true|None=>false end))
 else p_ret false.
Proof.
 unfold declaration_uniform_signature_constructor, declaration_uniform_signature_constructor_with,
   declaration_uniform_signature_universes.
 rw (declaration_uniform_signature_source_trans kn md i s cd).
 cbn [trans_mutual_signature signature_params signature_bodies signature_universes
   signature_npars signature_npars_rec].
 fold (abstract_ind_instance md).
 rw length_map nested_typed_parameter_context_trans firstn_map.
 rw (staged_summary_translated _ _ (stage_arities_translation (Σ,md.(ind_universes)) declarations kn md prefix)).
 reflexivity.
Qed.

(** The body of a telescope determines it, whatever the sorts recorded. *)
Lemma nested_it_mkProd_or_LetIn_body_inj l : forall s s' t t',
 it_mkProd_or_LetIn l s t = it_mkProd_or_LetIn l s' t' -> t = t'.
Proof.
 induction l as [|d l ih]; intros s s' t t' same; [exact same|].
 change (it_mkProd_or_LetIn l (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s t) =
   it_mkProd_or_LetIn l (sort_of_prod_or_LetIn d s') (mkProd_or_LetIn d s' t')) in same.
 apply ih in same. destruct d as [na [b|] A]; cbn in same; now inversion same.
Qed.

Section SignatureConstructors.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 (Σ:global_env) declarations (kn:kername) (md:mutual_inductive_body)
 (prefix:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations)
 (count:context_assumptions md.(ind_params)=md.(ind_npars)).
Let stagedΣ := arities_env (Σ,md.(ind_universes)) kn md.
Context (formed:wf stagedΣ){hretroW:RetroknowledgeWellformed stagedΣ}
 (injectivity:DeepTypeCtorInjStatement stagedΣ)(normalization:TypingCertificates.DeepNormalizationIn stagedΣ)
 (comparison:DeclarativeComparisonInjectivity stagedΣ).
Let staged := stage_arities declarations kn (trans_mutual_signature md).
Let translated := stage_arities_translation (Σ,md.(ind_universes)) declarations kn md prefix.
Let run := nested_staged_reader staged (template_universes stagedΣ).
Let reader := declaration_staged_reader formed injectivity normalization comparison staged translated.
Let view := template_environment_positivity_view (staged_environment_view formed staged translated).
Let variables := firstn md.(ind_npars_rec) (List.rev (seq 0 md.(ind_npars))).

(** Every member of the staged block receives the formal parameter
    instance, which the lift-aware parameter comparison needs. *)
Lemma declaration_signature_member_instances
 (local:wf_local stagedΣ (smash_context [] md.(ind_params))) :
 forall j, j < #|md.(ind_bodies)| ->
 nested_parameter_instance (Σ:=stagedΣ) (mkInd kn j) (abstract_ind_instance md)
   (smash_context [] md.(ind_params)) (map tRel variables).
Proof.
 intros j hj. destruct (nth_error md.(ind_bodies) j) as [b|] eqn:e;
   [|apply nth_error_None in e; lia].
 assert(declared:declared_inductive stagedΣ.1 (mkInd kn j) (arities_decl md) (arities_body b)).
 { split; [left; reflexivity|cbn; rw nth_error_map e; reflexivity]. }
 exact(TemplateNestedPositivitySoundness.nested_formal_parameter_instance_at (Σ:=stagedΣ) formed
   (arities_decl md) (mkInd kn j) (arities_body b) md.(ind_npars_rec) declared count local).
Qed.

Lemma declaration_signature_constructor_sound i cd T
 (typed:stagedΣ ⨾ [] ⊢ cd.(cstr_type) : T)
 (shape:nested_constructor_shape kn md i cd)
 (execution:declaration_uniform_signature_constructor declarations (nested_positivity_environment_of Σ) kn
   (trans_mutual_signature md) i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ true):
 ∥constructor_uniform (convSpec0 typing) (Σ,md.(ind_universes)) kn md cd.(cstr_type)∥.
Proof.
 destruct shape as [s shape].
 rw (declaration_uniform_signature_setup Σ declarations kn md i s cd prefix) in execution.
 destruct(Nat.leb md.(ind_npars_rec) md.(ind_npars));
   [|apply uniform_return_observation in execution;discriminate].
 apply uniform_bind_observation in execution as [[output|][computed returned]];
   [|apply uniform_return_observation in returned;discriminate].
 rw shape in typed.
 destruct (it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ typed) as [U tail].
 pose proof (nested_expand_lets_typed (wfΣ := formed) md.(ind_params) [] _ _ tail) as source_typed.
 rw /app_context app_nil_r in source_typed.
 pose proof(nested_formal_prefix_typed _ md.(ind_npars_rec)(typing_wf_local source_typed))as parameters.
 rw smash_context_length /= count in parameters.
 destruct(declaration_uniform_execution_reflect formed injectivity normalization comparison view run reader
   (mkInd kn i)(mkInd kn i)(abstract_ind_instance md)#|md.(ind_bodies)|md.(ind_npars_rec)
   _ variables _ _ output source_typed
   (declaration_signature_member_instances (typing_wf_local source_typed)) computed)as[certificate].
 apply sq. exists (it_mkProd_or_LetIn cd.(cstr_args) s (cstr_concl kn md i cd)),
   (it_sort_of_prod cd.(cstr_args) s). split.
 - constructor. exact shape.
 - unfold constructor_uniform_source.
   rw (nested_constructor_formal_parameters _ _ _ count). exact certificate.
Qed.
(** Totality: on a typed constructor of the recorded shape, the staged check
    terminates. *)
Lemma declaration_signature_constructor_total i cd T
 (typed:stagedΣ ⨾ [] ⊢ cd.(cstr_type) : T)
 (shape:nested_constructor_shape kn md i cd) :
 exists result, declaration_uniform_signature_constructor declarations (nested_positivity_environment_of Σ) kn
   (trans_mutual_signature md) i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ result.
Proof.
 destruct shape as [s shape].
 rw (declaration_uniform_signature_setup Σ declarations kn md i s cd prefix).
 destruct(Nat.leb md.(ind_npars_rec) md.(ind_npars));[|exists false;apply hasdef_ret].
 rw shape in typed.
 destruct (it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ typed) as [U tail].
 pose proof (nested_expand_lets_typed (wfΣ := formed) md.(ind_params) [] _ _ tail) as source_typed.
 rw /app_context app_nil_r in source_typed.
 pose proof(nested_formal_prefix_typed _ md.(ind_npars_rec)(typing_wf_local source_typed))as parameters.
 rw smash_context_length /= count in parameters.
 destruct(declaration_uniform_total formed injectivity normalization comparison view run reader
   (mkInd kn i)(mkInd kn i)(abstract_ind_instance md)#|md.(ind_bodies)|md.(ind_npars_rec)
   _ _ _ (map tRel variables) source_typed parameters
   (declaration_signature_member_instances (typing_wf_local source_typed)))as[result computed].
 exists(match result with Some _=>true|None=>false end).
 eapply hasdef_bind;[|apply hasdef_ret].
 rw map_map in computed. exact computed.
Qed.

(** Completeness: a constructor whose type is uniform is accepted by every
    completed run of the staged check. *)
Lemma declaration_signature_constructor_complete i cd T result
 (typed:stagedΣ ⨾ [] ⊢ cd.(cstr_type) : T)
 (shape:nested_constructor_shape kn md i cd)
 (uniform:constructor_uniform (convSpec0 typing) (Σ,md.(ind_universes)) kn md cd.(cstr_type))
 (bounded:md.(ind_npars_rec)<=md.(ind_npars))
 (execution:declaration_uniform_signature_constructor declarations (nested_positivity_environment_of Σ) kn
   (trans_mutual_signature md) i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ result):
 result=true.
Proof.
 destruct shape as [s shape]. destruct uniform as [source [r [[same] certificate]]].
 rw shape in same. apply nested_it_mkProd_or_LetIn_body_inj in same. subst source.
 rw (declaration_uniform_signature_setup Σ declarations kn md i s cd prefix) in execution.
 rw (proj2 (Nat.leb_le _ _) bounded) in execution.
 apply uniform_bind_observation in execution as [[output|][computed returned]];
   [apply uniform_return_observation in returned; now subst|exfalso].
 rw shape in typed.
 destruct (it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ typed) as [U tail].
 pose proof (nested_expand_lets_typed (wfΣ := formed) md.(ind_params) [] _ _ tail) as source_typed.
 rw /app_context app_nil_r in source_typed.
 pose proof(nested_formal_prefix_typed _ md.(ind_npars_rec)(typing_wf_local source_typed))as parameters.
 rw smash_context_length /= count in parameters.
 unfold constructor_uniform_source in certificate.
 rw (nested_constructor_formal_parameters _ _ _ count) in certificate.
 refine (declaration_uniform_abstraction_complete formed injectivity normalization comparison view run reader
   (mkInd kn i) (mkInd kn i) (abstract_ind_instance md) #|md.(ind_bodies)| md.(ind_npars_rec)
   _ _ _ _ None certificate source_typed parameters
   (declaration_signature_member_instances (typing_wf_local source_typed)) _ eq_refl).
 rw map_map. exact computed.
Qed.
End SignatureConstructors.

(** ** Criterion transfer *)

Lemma wf_uniform_production {cf:checker_flags}{gc:GuardChecker} (Σ:global_env) :
 wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ ->
 wf (positivity_criterion:=pcuic_positivity_criterion) Σ.
Proof.
 apply on_global_env_criterion_transfer.
 intros Σ' kn md positive.
 eapply Alli_impl; [exact positive|].
 intros i body constructors.
 eapply All_impl; [exact constructors|].
 exact (fun _ certificate => fst certificate).
Qed.

(** Kernel resources depend on the criterion only through well-formedness. *)
Lemma uniform_kernel_assumptions {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {pst:PositivityStable (pc:=pcuic_positivity_criterion)}
 (assumptions:direct_kernel_assumptions (pc:=pcuic_positivity_criterion) (pst:=pst)) :
 direct_kernel_assumptions (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable).
Proof.
 destruct assumptions as [injectivity normalization comparison].
 constructor; intros Σ wfΣ; [apply injectivity|apply normalization|apply comparison];
   exact (wf_uniform_production _ wfΣ).
Qed.

(** ** The soundness link *)

Theorem template_uniform_positivity_sound {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect} :
 nested_positivity_sound (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) template_uniform_positivity_check.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated checked erased inputs own count shapes execution.
 unfold template_uniform_positivity_check, nested_uniform_positivity_check in execution.
 apply uniform_bind_observation in execution as [[|][base uniform]];
   [|apply uniform_return_observation in uniform;discriminate].
 destruct (nested_checked_block_signature Σ kn md checked
   (direct_arities_formation Σ kn md own wfAr) erased) as [instance [bodycount arities]].
 destruct (template_nested_typed_block_sound wfΣ kernel kn md wfAr fresh declarations translated
   checked instance bodycount arities inputs base) as [positive].
 pose proof (completed_mutual_signature_trans kn md checked erased) as signature.
 unfold declaration_uniform_block in uniform. destruct (Nat.leb _ _);
   [|apply uniform_return_observation in uniform; discriminate].
 destruct Σ as [Σ universes]. cbn in own. subst universes.
 pose proof (wf_uniform_production _ wfAr) as formed.
 destruct (kernel_injectivity kernel _ wfAr) as [injective],
   (kernel_normalization kernel _ wfAr) as [normalization],
   (kernel_comparison kernel _ wfAr) as [comparison].
 clear base erased instance bodycount arities.
 unfold positive_inductive, uniform_comparison_positivity_criterion,
   positive_mutual_inductive_body, positive_inductive_body.
 induction inputs as [|i raw body raws bodies inputs tail ih] in shapes, positive, uniform |- *.
 - apply sq. constructor.
 - inversion shapes as [|? ? head_shapes tail_shapes]; subst.
   inversion positive as [|? ? head_positive tail_positive]; subst.
   cbn [declaration_uniform_bodies] in uniform.
   apply uniform_bind_observation in uniform as [[|] [head rest]];
     [|apply uniform_return_observation in rest; discriminate].
   destruct (ih tail_shapes rest tail_positive) as [tail_certified].
   pose proof (declaration_uniform_constructors_observations _ _ _ _ _ _ head) as each.
   assert (head_certified : ∥All (fun cd =>
     comparison_positive_constructor (convSpec0 typing) (Σ,md.(ind_universes)) kn md i [] cd.(cstr_type) *
     constructor_uniform (convSpec0 typing) (Σ,md.(ind_universes)) kn md cd.(cstr_type)) body.(ind_ctors)∥).
   { clear tail_certified ih head tail_shapes tail_positive rest.
     induction inputs as [|raw_ctor cd raw_ctors cds [[[T typed] [encoded]] _] inputs ih]
       in head_shapes, head_positive, each |- *.
     - apply sq. constructor.
     - inversion head_shapes as [|? ? shape remaining]; subst.
       inversion head_positive as [|? ? accepted accepted_tail]; subst.
       pose proof (each _ (in_eq _ _)) as observation.
       rewrite declaration_uniform_constructor_signature signature in observation.
       try rewrite <- encoded in observation.
       destruct (declaration_signature_constructor_sound Σ declarations kn md translated count formed
         injective normalization comparison i cd T typed shape observation) as [certified].
       destruct (ih remaining accepted_tail (fun ctor present => each ctor (in_cons _ _ _ present)))
         as [tail_certified].
       apply sq. constructor; [split; assumption|exact tail_certified]. }
   destruct head_certified as [head_certified].
   apply sq. now constructor.
Qed.

(** ** The completeness link *)

Lemma uniform_hasdef_det {A} (a : partial A) v w : a ↦ v -> a ↦ w -> v = w.
Proof. intros [d first] [_ second]. rewrite <- (first d). exact (second d). Qed.

(** A constructor is accepted when the base condition holds and its type
    satisfies the uniform-parameter half of the uniform criterion; the
    constructor shape and the block's universe context are the ones the
    criterion's [on_constructor] provides. *)
Definition nested_uniform_constructor_condition {cf:checker_flags}{gc:GuardChecker} : nested_constructor_condition :=
 fun Σ _ kn md i cd =>
  (Box (Σ.2 = md.(ind_universes)) * nested_constructor_shape kn md i cd *
   constructor_uniform (convSpec0 typing) (Σ.1,md.(ind_universes)) kn md cd.(cstr_type))%type.

Definition nested_uniform_condition {cf:checker_flags}{gc:GuardChecker}
    (base:nested_positivity_condition) : nested_positivity_condition :=
 fun Σ declarations kn md =>
   (base Σ declarations kn md *
    nested_block_condition nested_uniform_constructor_condition Σ kn md declarations)%type.

(** Completeness of the uniform refinement under the uniform criterion: the
    base check's completeness is lifted, and the uniformity check is complete
    for constructors satisfying [constructor_uniform]. *)
Theorem nested_uniform_positivity_complete {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 base condition
 (complete:nested_positivity_complete (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) base condition) :
 nested_positivity_complete (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable)
   (nested_uniform_positivity_check base) (nested_uniform_condition condition).
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated checked erased inputs
   own result conditions execution.
 unfold nested_uniform_positivity_check in execution.
 apply uniform_bind_observation in execution as [accepted [first rest]].
 destruct conditions as [base_conditions conditions].
 pose proof (complete Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated checked erased inputs
   own accepted base_conditions first) as ->.
 pose proof (nested_block_condition_alli _ _ _ _ _ conditions) as indexed.
 pose proof (completed_mutual_signature_trans kn md checked erased) as signature.
 pose proof (f_equal signature_npars signature) as params.
 pose proof (f_equal signature_npars_rec signature) as recursive_params.
 change (checked.(Ast.Env.ind_npars) = md.(ind_npars)) in params.
 change (checked.(Ast.Env.ind_npars_rec) = md.(ind_npars_rec)) in recursive_params.
 pose proof (direct_arities_formation Σ kn md own wfAr) as formation.
 pose proof (onNpars formation) as count. pose proof (onNparsRec formation) as bounded.
 cbn [arities_decl ind_params ind_npars ind_npars_rec] in count, bounded.
 unfold declaration_uniform_block in rest.
 pose proof (proj2 (Nat.leb_le _ _) bounded) as within.
 rewrite params recursive_params within in rest.
 destruct Σ as [Σ universes]. cbn in own. subst universes.
 pose proof (wf_uniform_production _ wfAr) as formed.
 destruct (kernel_injectivity kernel _ wfAr) as [injective],
   (kernel_normalization kernel _ wfAr) as [normalization],
   (kernel_comparison kernel _ wfAr) as [comparison].
 clear conditions base_conditions first erased.
 induction inputs as [|i raw body raws bodies inputs tail ih] in result, rest, indexed |- *.
 - now apply uniform_return_observation in rest.
 - inversion indexed as [|? ? head_conditions tail_conditions]; subst.
   cbn [declaration_uniform_bodies] in rest.
   apply uniform_bind_observation in rest as [answer [head remaining]].
   assert (answer = true).
   { clear remaining. induction inputs as [|raw_ctor cd raw_ctors cds [[[T typed] [encoded]] _] inputs ih_c]
       in answer, head, head_conditions |- *.
     - now apply uniform_return_observation in head.
     - inversion head_conditions as [|? ? [[_ shape] uniform] tail_conditions']; subst.
       cbn [declaration_uniform_constructors] in head.
       apply uniform_bind_observation in head as [first [observed head]].
       rewrite declaration_uniform_constructor_signature signature in observed.
       try rewrite <- encoded in observed.
       pose proof (declaration_signature_constructor_complete Σ declarations kn md translated count formed
         injective normalization comparison i cd T first typed shape uniform bounded observed) as ->.
       eapply ih_c; eassumption. }
   subst answer. eapply ih; eassumption.
Qed.

(** ** Termination of the uniform refinement

    A check [fine] refines [coarse] when, on the inputs of the soundness
    link, every completed run of [coarse] is matched by a completed run of
    [fine] that accepts only if [coarse] accepts. The template instance and
    body count are not needed. The kernel walk lifts this
    to environments: definedness of the base run implies definedness of the
    uniform run. *)
Definition nested_positivity_refines {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 (fine coarse:nested_positivity_check) : Prop :=
 forall (Σ:global_env_ext) (wfΣ:wf Σ) (hretroW:RetroknowledgeWellformed Σ) (kernel:direct_kernel_assumptions)
  kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None) declarations
  (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
  checked (erased:trans_minductive_body kn md=Some checked)
  (inputs:All2i (fun i raw body=>All2 (nested_typed_constructor_input (Σ:=Σ) kn md i)
    raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 checked.(Ast.Env.ind_bodies) md.(ind_bodies))
  (own:md.(ind_universes)=Σ.2) (count:context_assumptions md.(ind_params)=md.(ind_npars))
  (shapes:Alli (fun i body=>All (nested_constructor_shape kn md i) body.(ind_ctors)) 0 md.(ind_bodies))
  result,
  coarse declarations (nested_positivity_environment_of Σ.1) kn checked ↦ result ->
  exists result', fine declarations (nested_positivity_environment_of Σ.1) kn checked ↦ result' /\
   (result' = true -> result = true).

Theorem template_uniform_positivity_refines {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect} :
 nested_positivity_refines template_uniform_positivity_check template_nested_positivity_check.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated checked erased inputs
   own count shapes result execution.
 unfold template_uniform_positivity_check, nested_uniform_positivity_check.
 destruct result.
 2:{ exists false. split; [eapply hasdef_bind; [exact execution|apply hasdef_ret]|discriminate]. }
 enough (total : exists answer, declaration_uniform_block declarations
   (nested_positivity_environment_of Σ.1) kn checked ↦ answer).
 { destruct total as [answer total]. exists answer.
   split; [eapply hasdef_bind; [exact execution|exact total]|reflexivity]. }
 clear execution.
 pose proof (completed_mutual_signature_trans kn md checked erased) as signature.
 unfold declaration_uniform_block.
 destruct (Nat.leb checked.(Ast.Env.ind_npars_rec) checked.(Ast.Env.ind_npars)) eqn:count_valid;
   [|exists false; apply hasdef_ret].
 destruct Σ as [Σ universes]. cbn in own. subst universes.
 destruct (kernel_injectivity kernel _ wfAr) as [injective],
   (kernel_normalization kernel _ wfAr) as [normalization],
   (kernel_comparison kernel _ wfAr) as [comparison].
 induction inputs as [|i raw body raws bodies inputs tail ih] in shapes |- *.
 - exists true. apply hasdef_ret.
 - inversion shapes as [|? ? head_shapes tail_shapes]; subst.
   destruct (ih tail_shapes) as [tail_answer tail_execution].
   assert (head_total : exists answer, declaration_uniform_constructors declarations
     (nested_positivity_environment_of Σ) kn checked i raw.(Ast.Env.ind_ctors) ↦ answer).
   { induction inputs as [|raw_ctor cd raw_ctors cds [[[T typed] [encoded]] _] inputs ih_c]
       in head_shapes |- *.
     - exists true. cbn [declaration_uniform_constructors]. rw count_valid. apply hasdef_ret.
     - inversion head_shapes as [|? ? shape remaining]; subst.
       destruct (ih_c remaining) as [next next_execution].
       destruct (declaration_signature_constructor_total Σ declarations kn md translated count wfAr
         injective normalization comparison i cd T typed shape) as [first first_execution].
       cbn [declaration_uniform_constructors].
       rewrite declaration_uniform_constructor_signature signature.
       try rewrite <- encoded.
       destruct first.
       + exists next. eapply hasdef_bind; eassumption.
       + exists false. eapply hasdef_bind; [exact first_execution|apply hasdef_ret]. }
   destruct head_total as [[|] head_execution]; cbn [declaration_uniform_bodies].
   + exists tail_answer. eapply hasdef_bind; eassumption.
   + exists false. eapply hasdef_bind; [exact head_execution|apply hasdef_ret].
Qed.

(** ** Ordinary positivity

    The production check accepts every block whose constructors are
    ordinarily positive ([positive_cstr]); the ordinary fragment needs no
    fixpoint-freeness premise. *)
Import TemplateNestedPositivityCompleteness TemplateDirectEnvCheck.
Lemma uniform_staged_completed_prefix decls kn signature :
 direct_freshb kn decls=true -> staged_completed_view(stage_arities decls kn signature)=decls.
Proof.
 intro fresh. unfold stage_arities.
 change (filter (fun kd => negb (eqb kn kd.1))
   (staged_completed_view (stage_completed decls)) = decls).
 rw staged_completed_view_completed.
 unfold direct_freshb in fresh.
 induction decls as [|[name decl] decls ih]; cbn in fresh |- *; [reflexivity|].
 apply andb_and in fresh as [different fresh].
 destruct(eqb_spec kn name) as [same|other].
 - subst name. rw eqb_refl in different. discriminate.
 - cbn. now rw ih.
Qed.
Definition nested_ordinary_constructor_condition {cf:checker_flags} : nested_constructor_condition :=
 fun Σ _ kn md i cd => positive_cstr Σ kn md i [] cd.(cstr_type).

Definition nested_ordinary_condition {cf:checker_flags} : nested_positivity_condition :=
 fun Σ declarations kn md => nested_block_condition nested_ordinary_constructor_condition Σ kn md declarations.

Theorem template_nested_positivity_ordinary_complete {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} :
 nested_positivity_complete (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) template_nested_positivity_check nested_ordinary_condition.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated checked erased inputs own result conditions execution.
 pose proof (wf_uniform_production _ wfAr) as formed.
 destruct (kernel_injectivity kernel _ wfAr) as [hInj], (kernel_comparison kernel _ wfAr) as [hComparison],
   (kernel_normalization kernel _ wfAr) as [hNorm].
 pose (staged := stage_arities declarations kn (trans_mutual_signature md)).
 pose proof (stage_arities_translation Σ declarations kn md translated) as pending.
 assert (freshb : direct_freshb kn declarations = true).
 { apply (proj2 (direct_freshb_spec _ _ _ translated)).
   apply (proj2 (fresh_global_iff_lookup_global_None _ _)). exact fresh. }
 pose proof (staged_environment_view formed staged pending) as view.
 change (staged_completed_view staged) with (staged_completed_view (stage_arities declarations kn (trans_mutual_signature md))) in view.
 rw (uniform_staged_completed_prefix _ kn _ freshb) in view.
 destruct (nested_checked_block_signature Σ kn md checked
   (direct_arities_formation Σ kn md own wfAr) erased) as [instance [bodycount arities]].
 enough (accepted : template_nested_positivity_check declarations
   (nested_positivity_environment_of Σ.1) kn checked ↦ true).
 { exact (nested_partial_result_unique _ _ _ execution accepted). }
 unfold template_nested_positivity_check, template_nested_typed_positive_block.
 rewrite arities.
 pose proof (nested_block_condition_alli _ _ _ _ _ conditions) as indexed.
 clear execution conditions erased arities.
 remember (map ind_realargs md.(ind_bodies)) as block_arities eqn:all_arities.
 induction inputs as [|i raw body raws bodies inputs tail ih] in indexed |- *.
 - apply hasdef_ret.
 - inversion indexed as [|? ? head_conditions tail_conditions]; subst.
   cbn [nested_typed_exhaustive_check_bodies].
   eapply hasdef_bind with (w := true); [|exact (ih tail_conditions)].
   induction inputs as [|raw_ctor cd raw_ctors cds [[[T typed] [encoded]] shape] inputs ih_c]
     in head_conditions |- *; [apply hasdef_ret|].
   inversion head_conditions as [|? ? head tail']; subst.
   cbn [nested_typed_exhaustive_check_constructors]. rw instance bodycount.
   destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
     (abstract_ind_instance md) cd) as [args [indices erased]]. rw erased.
   assert (positive : positive_cstr (arities_env Σ kn md) kn md i [] cd.(cstr_type)).
   { eapply positive_cstr_red_impl; [|exact head].
     intros Γ t u reduction. destruct Σ as [env universes]. eapply weakening_env_positivity_reduction;
       [exact formed|apply extends_add_global_decl|exact reduction]. }
   eapply hasdef_bind.
   + exact (template_nested_typed_exhaustive_ordinary_constructor_complete formed hInj
       (comparison_neutral_injectivity hComparison) hNorm view (nested_positivity_environment_of Σ.1) kn md i _ _ typed positive).
   + exact (ih_c tail').
Qed.
