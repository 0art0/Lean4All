(* Distributed under the terms of the MIT license. *)
(** Declaration provenance for proof-opaque typed abstraction. Classification
    and uniformity are checked by the full reader, but occurrence provenance
    follows only the source typing and reduction in its original prefix.
    No comparison is transported backwards to that prefix. Repeated-opening
    accessibility still requires descent for instantiated parameters. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
 PCUICGuardSpecification PCUICPrimitiveFree PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts
 TemplateNestedPositivityPrefixReflection TemplateNestedPositivityAbstractionReflection
 TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectPositivityReduction
 TemplateDirectPositivityReflection PCUICPositivityTypedReduction
 TemplateNestedPositivityTypedAbstractionSpec TemplateNestedPositivityTypedRawSoundness
 TemplateNestedPositivityRawSoundness
 TemplateNestedPositivityInstantiation TemplateNestedPositivityDeclared TemplateNestedPositivity
 TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityOpeningReflection
 TemplateNestedPositivityFieldReadback PCUICNestedPositivitySaturation
 PCUICNestedPositivitySymbolicSignature
 PCUICNestedPositivityConstructorPrefix PCUICNestedPositivityFreshness
 PCUICPositivityStaged PCUICPositivityPreservation TemplateDirectKernelEnvironment.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_surface_core_no_ind_occ name t :
 no_ind_occ name t -> no_ind_occ name (TemplateConversionReduction.source_surface_core t).
Proof. induction t; cbn; auto. Qed.

Section SourceProvenance.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (valid:wf Σ) (injectivity:Property1 Σ)
 (heads:DeclarativeNeutralInjectivity Σ) (normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations} (view:template_positivity_view Σ declarations)
 (run:forall q,Partial.partial(template_split_response q)) (owner marker:inductive) (u:Instance.t) (nrec:nat).

Lemma nested_provenance_core_typed Γ t T (typed:typing Σ Γ t T) :
 ∑ U,typing Σ Γ(TemplateConversionReduction.source_surface_core t)U.
Proof.
 destruct t; try(exists T;exact typed).
 destruct(source_surface_core_sorted typed)as[s1 h]. exact(tSort s1;h).
Qed.

(** Returning an annotated representative also permits the usual PCUIC
    occurrence/substitution lemmas to be used after parameter instantiation.
    The reader context need not be the prefix context: its evidence is opaque
    here, and is never interpreted as a comparison in the smaller environment. *)
Lemma nested_typed_abstraction_missing_name : forall rawΓ parameters source output,
 nested_typed_raw_abstraction declarations run owner marker u nrec rawΓ parameters source output ->
 forall Γ t T, typing Σ Γ t T -> trans t=source ->
 ∥∑ result, (trans result=output) *
 (forall name, lookup_env Σ name=None -> name<>marker.(inductive_mind) -> no_ind_occ name result)∥.
Proof.
 fix reflect 5. intros rawΓ parameters source output abstracted.
 destruct abstracted as
 [rawΓ parameters raw s classified absent
 |rawΓ parameters raw args s classified nonproof decomposed uniform absent
 |rawΓ parameters raw ind v args output s classified nonproof decomposed foreign fields
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters raw next output s classified nonproof step rest];
 intros Γ original T typed erased.
 - apply sq. exists original. split;[exact erased|].
   intros name missing different.
   exact(typing_undeclared_inductive_absent name Γ original T valid missing typed).
 - rw -erased in decomposed.
   destruct(template_trans_inductive_inv valid injectivity normalization typed decomposed)
     as[inputs[shape arguments]]. subst args.
   apply sq. exists(tInd marker u(skipn nrec inputs)). split.
   + cbn[trans]. now rw skipn_map.
   + intros name missing different.
     pose proof(nested_surface_core_no_ind_occ name original
       (typing_undeclared_inductive_absent name Γ _ T valid missing typed))as free.
     rw shape in free. cbn in free|-*. apply andb_and in free as[_ free]. apply andb_and;split.
     * now apply ReflectEq.neqb.
     * now apply forallb_skipn.
 - rw -erased in decomposed.
   destruct(template_trans_inductive_inv valid injectivity normalization typed decomposed)
     as[inputs[shape arguments]].
   destruct(nested_provenance_core_typed Γ original T typed)as[Ucore core_typed].
   rw shape in core_typed.
   pose proof(nested_inductive_arguments core_typed)as typed_inputs.
   assert(mapped:∥∑ results, (map trans results=output) * (forall name, lookup_env Σ name=None -> name<>marker.(inductive_mind) ->
       forallb(no_ind_occ name)results)∥).
   { clear typed erased decomposed shape core_typed.
     revert inputs typed_inputs arguments. revert args output fields.
     fix list_reflect 3. intros args output fields.
     destruct fields as[|a b args output child children].
     - intros[|t inputs] checked equal;[|discriminate].
       apply sq. exists [];split;[reflexivity|intros;reflexivity].
     - intros[|t inputs] checked equal;[discriminate|].
       cbn in equal. injection equal as first remaining.
       destruct(nested_all_uncons checked)as[[U typed_t] typed_tail].
       destruct(reflect _ _ _ _ child _ _ _ typed_t first)as[[result[erased_result free_result]]].
       destruct(list_reflect _ _ children _ typed_tail remaining)as[[results[erased_results free_results]]].
       apply sq. exists(result::results). split;cbn.
       + now rw erased_result erased_results.
       + intros name missing different. apply andb_and;split;auto. }
   destruct mapped as[[results[erased_results free_results]]].
   apply sq. exists(tInd ind v results). split.
   + cbn[trans]. now rw erased_results.
   + intros name missing different.
     pose proof(nested_surface_core_no_ind_occ name original
       (typing_undeclared_inductive_absent name Γ _ T valid missing typed))as free.
     rw shape in free. cbn in free|-*. apply andb_and in free as[head _]. apply andb_and;split;auto.
 - destruct(template_trans_product_inv _ _ _ _ erased)
     as[sa[sb[A0[B0[[shape left]right]]]]].
   destruct(nested_provenance_core_typed Γ original T typed)as[Ucore core_typed].
   rw shape in core_typed.
   destruct(reflect _ _ _ _ domain _ _ _
     (unlift_TypUniv(annotated_prod_decl core_typed))left)as[[A1[erasedA freeA]]].
   destruct(reflect _ _ _ _ body _ _ _(inversion_Prod_codom core_typed)right)as[[B1[erasedB freeB]]].
   apply sq. exists(tProd na sa sb A1 B1). split.
   + cbn[trans]. now rw erasedA erasedB.
   + intros name missing different. cbn. apply andb_and;split;auto.
 - destruct(nested_trans_lambda_inv(TemplateConversionReduction.source_surface_core original)_ _ _
       (source_surface_core_not_lift original)(eq_trans(template_trans_source_surface_core original)erased))
     as[sa[sb[A0[B0[b0[[shape left]right]]]]]].
   destruct(nested_provenance_core_typed Γ original T typed)as[Ucore core_typed].
   rw shape in core_typed.
   destruct(nested_lambda_inputs core_typed)as[domain_typed body_typed].
   destruct(reflect _ _ _ _ domain _ _ _(unlift_TypUniv domain_typed)left)as[[A1[erasedA freeA]]].
   destruct(reflect _ _ _ _ body _ _ _ body_typed right)as[[b1[erasedB freeB]]].
   apply sq. exists(tLambda na sa sb A1 B0 b1). split.
   + cbn[trans]. now rw erasedA erasedB.
   + intros name missing different. cbn. apply andb_and;split;auto.
 - destruct(nested_provenance_core_typed Γ original T typed)as[Ucore core_typed].
   destruct(direct_positivity_reduct_sound valid injectivity normalization view _ _ _ _ core_typed
     (typed_root_unlifted valid injectivity normalization core_typed(source_surface_core_not_lift original))
     ltac:(now rw template_trans_source_surface_core erased))as[[next_term[reduced next_erased]]].
   exact(reflect _ _ _ _ rest _ _ _
     (positivity_step_typing valid injectivity heads normalization _ _ _ reduced _ core_typed).1 next_erased).
Qed.
End SourceProvenance.

Section DeclaredProvenance.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (valid:wf Σ) (assumptions:direct_kernel_assumptions)
 declarations (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Theorem nested_declared_typed_abstraction_provenance name md body cd c raw marker nrec output
 (constraints:nested_positivity_environment)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (block:trans_minductive_body name md=Some raw)
 (abstraction:nested_typed_constructor_abstraction declarations constraints(mkInd name 0)marker raw nrec
   (nested_template_source(mkInd name 0)raw
     (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd))output):
 ∥∑ prefix:global_env,
 wf_ext(prefix,md.(ind_universes)) * ((lookup_env prefix name=None) *
 (strictly_extends_decls prefix Σ.1 *
 ((#|prefix.(PCUICEnvironment.declarations)| < #|Σ.1.(PCUICEnvironment.declarations)|) *
 (∑ result, (trans result=output) *
 (forall other, lookup_env prefix other=None -> other<>marker.(inductive_mind) ->
 no_ind_occ other result)))))∥.
Proof.
 destruct(nested_declared_constructor_sources_prefix Σ.1 name md body valid(proj1 declared))
   as[prefix[prefix_valid[fresh[extension[staged sources]]]]].
 destruct(All_nth_error _ _ _ _ _ sources(proj2 declared))as[T typed].
 destruct(kernel_injectivity assumptions(arities_env(prefix,md.(ind_universes))name md)staged)as[injectivity].
 destruct(kernel_comparison assumptions(arities_env(prefix,md.(ind_universes))name md)staged)as[comparison].
 destruct(kernel_normalization assumptions(arities_env(prefix,md.(ind_universes))name md)staged)as[normalization].
 pose proof(template_completed_environment_view valid declarations translated)as view.
 pose proof(template_positivity_arities_view (prefix,md.(ind_universes)) name md staged declarations
   (template_positivity_prefix_view (prefix,md.(ind_universes)) Σ valid
     (strictly_extends_decls_extends_subrel _ _ extension) declarations view))as prefix_view.
 unfold nested_typed_constructor_abstraction in abstraction.
 destruct(nested_typed_abstraction_missing_name staged injectivity
   (comparison_neutral_injectivity comparison) normalization prefix_view _ _ _ _ _
   _ _ _ _ abstraction _ _ _ typed
   (eq_sym(nested_constructor_source_trans name md body cd raw block)))as[[result[erased provenance]]].
 apply sq. exists prefix. split;[exact prefix_valid|]. split;[exact fresh|]. split;[exact extension|].
 split.
 - eapply nested_missing_prefix_shorter;[exact extension|exact fresh|].
   exact(proj1(declared_inductive_to_gen(wfΣ:=valid)(proj1 declared))).
 - exists result. split;[exact erased|]. intros other missing different. destruct(eqb_specT other name)as[same|unequal].
   + subst other. rw -no_ind_occ_trans erased.
     eapply (nested_typed_raw_abstraction_absent _ _ (mkInd name 0) marker);[|exact abstraction]. cbn. congruence.
   + assert(absent:lookup_env(arities_env(prefix,md.(ind_universes))name md)other=None).
     { change((if eqb other name then Some(InductiveDecl(arities_decl md))else lookup_env prefix other)=None).
       destruct(eqb_specT other name);[contradiction|exact missing]. }
     exact(provenance other absent different).
Qed.
(** After instantiation, additional names can come from the actual parameters.
    This is an occurrence bound at the opening itself, not a bound on syntax
    subsequently exposed by computation. *)
Corollary nested_declared_typed_instance_provenance name md body cd c raw marker nrec output
 (declared:declared_constructor Σ (mkInd name 0,c) md body cd)
 (block:trans_minductive_body name md=Some raw)
 (constraints:nested_positivity_environment)
 (abstraction:nested_typed_constructor_abstraction declarations constraints(mkInd name 0)marker raw nrec
   (nested_template_source(mkInd name 0)raw
     (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd))output):
 ∥∑ prefix:global_env,
 wf_ext(prefix,md.(ind_universes)) * ((lookup_env prefix name=None) *
 (strictly_extends_decls prefix Σ.1 *
 ((#|prefix.(PCUICEnvironment.declarations)| < #|Σ.1.(PCUICEnvironment.declarations)|) *
 (forall u actual other, lookup_env prefix other=None -> other<>marker.(inductive_mind) ->
 forallb(no_ind_occ other)actual ->
 template_no_ind_occ other
   (Ast.subst0(List.rev(map trans actual))(subst_instance u output))))))∥.
Proof.
 destruct(nested_declared_typed_abstraction_provenance name md body cd c raw marker nrec output
   constraints declared block abstraction)
   as[[prefix[prefix_valid[fresh[extension[shorter[result[erased provenance]]]]]]]].
 apply sq. exists prefix. split;[exact prefix_valid|]. split;[exact fresh|]. split;[exact extension|].
 split;[exact shorter|]. intros u actual other missing different parameters.
 rw -erased -nested_constructor_instance_trans no_ind_occ_trans.
 unfold nested_constructor_instance. apply no_ind_occ_subst.
 - now rw forallb_rev.
 - rw no_ind_occ_subst_instance. exact(provenance other missing different).
Qed.
End DeclaredProvenance.

Section Opening.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(assumptions:direct_kernel_assumptions)
 declarations(translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Theorem nested_typed_opening_provenance (constraints:nested_positivity_environment) signature kn depth t ind u args rawmd rawbody marker nrec source output
 (models:nested_signature_models Σ signature)
 (saturated:nested_head_saturated signature t)
 (shape:AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args))
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody)
 (member:In source(map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)))
 (abstraction:nested_typed_constructor_abstraction declarations constraints ind marker rawmd nrec source output):
 ∥∑ prefix:global_env,
 (lookup_env prefix ind.(inductive_mind)=None) * (strictly_extends_decls prefix Σ.1 *
 ((#|prefix.(PCUICEnvironment.declarations)| < #|Σ.1.(PCUICEnvironment.declarations)|) *
 (forall other, lookup_env prefix other=None -> other<>marker.(inductive_mind) ->
 forallb(template_no_ind_occ other)(firstn rawmd.(Ast.Env.ind_npars)args) ->
 template_no_ind_occ other
   (Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)args))(subst_instance u output)))))∥.
Proof.
 destruct(nested_foreign_field_readback valid translated signature models
   kn depth t ind u args rawmd rawbody saturated shape lookup opened)
 as[container[body[actual[[[[declared block]body_translated]head]arguments]]]].
 destruct(nested_translated_block_data _ _ _ block)as[params[abstract_instance npars]].
 pose proof opened as guards. unfold nested_raw_open_valid in guards. cbn zeta in guards.
 apply andb_and in guards as[guards raw_closed].
 apply andb_and in guards as[guards suffix].
 apply andb_and in guards as[guards independent].
 apply andb_and in guards as[guards full_count].
 apply andb_and in guards as[guards parameters].
 apply andb_and in guards as[guards foreign].
 apply andb_and in guards as[single index]. apply Nat.eqb_eq in index.
 destruct ind as[name idx];cbn in index;subst idx.
 assert(single_source:container.(ind_bodies)=[body]).
 { pose proof(template_translated_block_length _ _ _ block)as dimensions.
   assert(raw_length:#|rawmd.(Ast.Env.ind_bodies)|=1).
   { destruct rawmd.(Ast.Env.ind_bodies)as[|a[|b rest]];cbn in single |- *;try discriminate;reflexivity. }
   rw raw_length in dimensions. pose proof(proj2 declared)as chosen.
   change(nth_error container.(ind_bodies)0=Some body)in chosen.
   destruct container.(ind_bodies)as[|a[|b rest]];cbn in dimensions,chosen|-*;try lia.
   now injection chosen as <-. }
 rw(template_translated_inductive_constructors _ _ _ _ _ _ body_translated)map_map single_source in member.
 apply in_map_iff in member. destruct member as[cd[equal selected]].
 apply In_nth_error in selected. destruct selected as[c selected].
 assert(ctor:declared_constructor Σ(mkInd name 0,c)container body cd)by now split.
 rw -equal in abstraction.
 destruct(nested_declared_typed_instance_provenance valid assumptions declarations translated
   name container body cd c rawmd marker nrec output ctor block constraints abstraction)
 as[[prefix[prefix_valid[fresh[extension[shorter provenance]]]]]].
 apply sq. exists prefix. split;[exact fresh|]. split;[exact extension|]. split;[exact shorter|].
 intros other missing different absent. rw -arguments firstn_map in absent|-*.
 apply provenance;[exact missing|exact different|].
 rw forallb_map in absent. eapply forallb_impl;[|exact absent].
 intros value _ free. now rw no_ind_occ_trans in free.
Qed.
End Opening.

(** An opening records the older declaration prefix and the exact actual
    parameters whose occurrences can survive into the inspected field. The
    marker is recorded in the child request, rather than existentially hidden
    as an arbitrary exception to the occurrence bound. *)
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedRepresentedInspection
 TemplateNestedPositivityTypedOpeningTermination TemplateNestedPositivityOpeningTermination
 TemplateNestedPositivityTypedInspectionTotal TemplateNestedPositivityRepresentedInspection.
From Stdlib Require Import Relations Operators_Properties.
Inductive nested_typed_opening_origin declarations (Σ:global_env_ext) :
 nested_template_request -> nested_template_request -> Prop :=
| nto_origin prefix heads bound depth raw ind u args md body marker output :
 AstUtils.decompose_app raw=(Ast.tInd ind u,args) ->
 template_inductive declarations ind=Some(md,body) ->
 lookup_env prefix ind.(inductive_mind)=None ->
 strictly_extends_decls prefix Σ.1 ->
 #|prefix.(PCUICEnvironment.declarations)| < #|Σ.1.(PCUICEnvironment.declarations)| ->
 (forall other, lookup_env prefix other=None -> other<>marker.(inductive_mind) ->
   forallb(template_no_ind_occ other)(firstn md.(Ast.Env.ind_npars)args) -> template_no_ind_occ other output) ->
 nested_typed_opening_origin declarations Σ
   (nt_constructor((marker,u)::heads) (Some (nested_boundary declarations ind u args)) depth marker u true output)
   (nt_argument heads bound depth raw).

Section InspectionOrigin.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(owner_decl:mutual_inductive_body)
 (staged:wf(arities_env Σ kn owner_decl))(assumptions:direct_kernel_assumptions).
Theorem nested_represented_typed_opening_origin child parent
 (edge:nested_typed_container_descent declarations(nested_positivity_environment_of Σ.1)kn child parent)
 (represented:nested_represented_inspection Σ kn owner_decl parent):
 nested_typed_opening_origin declarations Σ child parent.
Proof.
 destruct represented as[[signature[models represented]]].
 destruct edge as[edge opening]. destruct edge;
 cbn[nested_opens_container]in opening;try discriminate opening.
 destruct represented as[[Γ[witness[depth_eq[erased[saturated represented]]]]]].
 cbn[nested_inspection_term]in erased.
 destruct(nested_typed_opening_provenance valid assumptions declarations translated
   (nested_positivity_environment_of Σ.1)signature kn depth witness ind u args md body
   (mkInd marker 0)nrec source abstracted
   (nested_symbolic_models models)saturated ltac:(now rw erased) ltac:(eassumption)
   ltac:(eassumption) ltac:(eassumption) ltac:(eassumption))
   as[[prefix[missing[extension[shorter origin]]]]].
 eapply nto_origin;[eassumption|eassumption|exact missing|exact extension|exact shorter|exact origin].
Qed.

Corollary nested_represented_typed_frontier_origin child root
 (edge:nested_typed_opening_frontier declarations(nested_positivity_environment_of Σ.1)kn child root)
 (represented:nested_represented_inspection Σ kn owner_decl root):
 exists boundary,
 clos_refl_trans _ (nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)boundary root /\
 nested_typed_opening_origin declarations Σ child boundary.
Proof.
 destruct edge as[boundary[path opened]]. exists boundary. split;[exact path|].
 apply(nested_represented_typed_opening_origin _ _ opened).
 eapply nested_represented_typed_inspection_path;
 [exact valid|exact hretroW|exact translated|exact staged|exact assumptions| |exact represented].
 clear represented opened. induction path.
 - apply rt_step;exact(proj1 H).
 - apply rt_refl.
 - eapply rt_trans;eassumption.
Qed.
End InspectionOrigin.
