(* Distributed under the terms of the MIT license. *)
(** Derive symbolic reduction-guard passage from preserved computational metadata.
    No typing judgment for the stepped term or separate guard premise is needed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
 PCUICInduction PCUICLiftSubst PCUICCases PCUICWeakeningEnvTyp PCUICCompletion PCUICPositivityReduction PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce TemplateDirectPositivityReduction TemplateConversion TemplateConversionFoundations
 TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectPositivity
 TemplateDirectPositivityReduction TemplateNestedPositivityReduction
 TemplateNestedPositivityReductionReflection TemplateNestedPositivityReductionSimulation
 TemplateNestedPositivityStructuralSimulation TemplateNestedPositivityInstantiation
 PCUICNestedPositivitySaturation PCUICNestedPositivityReductionMetadata
 PCUICNestedPositivityUniverseReduction PCUICNestedPositivitySubstitutionReduction
 TemplateNestedPositivityUniform.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Guard.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Let view:=template_completed_environment_view wfΣ declarations translated.
Lemma nested_metadata_constructor_count ind k u args
 (metadata:nested_reduction_metadata Σ.1(tConstruct ind k u args)) :
 nested_template_constructor_count declarations ind k(map trans args)=true.
Proof.
 cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [count rest].
 unfold nested_head_count in count.
 pose proof count as found. unfold nested_declared_signature in found.
 destruct(lookup_constructor Σ.1 ind k) as [[[md body] cd]|] eqn:lookup; [|discriminate].
 assert(declared:declared_constructor Σ (ind,k) md body cd).
 { apply declared_constructor_from_gen. exact(lookup_constructor_declared_gen (id:=(ind,k)) lookup). }
 pose proof(nested_checked_constructor_signature wfΣ _ (nested_declared_signature_models wfΣ)
   ind k md body cd declared) as arity. rw arity in count.
 destruct(template_view_constructor _ _ view _ _ _ _ _ declared)
   as [rawmd [rawbody [[block body_trans] raw_lookup]]].
 unfold nested_template_constructor_count,template_constructor.
 rw raw_lookup(template_translated_inductive_constructors _ _ _ _ _ _ body_trans)
   nth_error_map(proj2 declared). cbn[option_map].
 destruct(nested_translated_block_data _ _ _ block) as [_ [_ npars]].
 rw npars nested_constructor_assumptions length_map. exact count.
Qed.

Theorem nested_metadata_reduction_guard Γ t result (step:positivity_step Σ Γ t result) :
 positivity_drop step=false ->
 nested_reduction_metadata Σ.1 t -> nested_template_reduction_guard declarations(trans t)=true.
Proof.
 induction step as [na sA sB A B na' sA' sB' A' B' b a
 |na sB b B t T
 |c decl body u lookup has_body bodyclosed
 |ci k u args p brs br md idecl cd lookup relevant ctor branch count params closed binders
 |p u pars s defs idx args narg fn unfolds
 |p u pars s args u' arg found
 |defs idx args narg fn fixrel unfolds constructor
 |defs idx pre a suffix a' narg fn fixrel unfolds count step ih
 |na sA sB A B s s' f a
 |ci p s s' c brs md idecl lookup relevant
 |p u pars s0 s s' c
 |defs idx pre a suffix s s' x narg fn fixrel unfolds count harg
 |na sA sB A B head head' a notfix step ih
 |ci p c c' brs md idecl lookup relevant step ih
 |p u pars s c c' step ih]; cbn[positivity_drop]; intros real metadata; try discriminate real; try reflexivity.
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_valid children].
   apply andb_and in children as [main branches]. apply andb_and in main as [predicate scrutinee].
   pose proof(nested_metadata_constructor_count _ _ Instance.empty _ scrutinee) as actual_count.
   unfold nested_case_head_metadata in head_valid. rw lookup in head_valid.
   destruct idecl.(ind_kelim) in head_valid; [|discriminate].
   assert(declared:declared_inductive Σ ci.(ci_ind) md idecl).
   { apply declared_inductive_from_gen. exact(lookup_inductive_declared _ _ _ _ lookup). }
   destruct(template_declared_inductive wfΣ translated declared) as [rawmd [rawbody [[block body_trans] raw_lookup]]].
   destruct(nested_translated_block_data _ _ _ block) as [_ [instance npars]].
   unfold TemplateNestedPositivity.nested_template_instance in instance.
   cbn[trans nested_template_reduction_guard].
   rw AstUtils.decompose_app_mkApps; [reflexivity|].
   rw raw_lookup npars instance actual_count.
   cbn[template_erased_predicate Ast.puinst Ast.pparams]. rw length_map head_valid. reflexivity.
 - cbn[trans]. rw trans_mkApps. cbn[trans nested_template_reduction_guard].
   rw AstUtils.decompose_app_mkApps; reflexivity.
 - cbn[trans nested_template_reduction_guard].
   rw AstUtils.decompose_app_mkApps; [reflexivity|].
   exact(nested_metadata_constructor_count _ _ Instance.empty _ metadata).
 - rw(nested_reduction_guard_fix_trans _ _ _ _ _ _ fixrel unfolds).
   rw nested_reduction_metadata_spine in metadata. apply andb_and in metadata as [definitions arguments].
   unfold is_constructor in constructor. rw nth_error_map in constructor.
   destruct(nth_error args narg) as [a|] eqn:selected; [|discriminate].
   pose proof(nth_error_all selected (forallb_All _ _ arguments)) as argument.
   cbn[option_map] in constructor. destruct a as [na sa sb A B a].
   cbn[aa_arg] in *. destruct a; try discriminate constructor.
   cbn[trans]. rw AstUtils.decompose_app_mkApps; [reflexivity|].
   exact(nested_metadata_constructor_count _ _ Instance.empty _ argument).
 - assert(selected:nth_error(pre++a::suffix) narg=Some a).
   { rw -count(nth_error_app_ge pre (a::suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
   rw nested_reduction_metadata_spine in metadata. apply andb_and in metadata as [head_valid children].
   pose proof(nth_error_all selected (forallb_All _ _ children)) as child.
   rw(nested_reduction_guard_fix_trans _ _ _ _ _ _ fixrel unfolds) selected.
   pose proof(nested_step_erased_nonvalue _ _ _ _ step real) as nonvalue.
   unfold nested_erased_nonvalue in nonvalue.
   destruct(AstUtils.decompose_app(trans a.(aa_arg))) as [head actual].
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(ih real child).
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_metadata arg_metadata].
   cbn[trans]. rw nested_reduction_guard_app.
   + rw (direct_positivity_fix_head_trans head (positivity_step_unlifted step real)). exact notfix.
   + exact(nested_step_erased_app_shape _ _ _ _ step).
   + exact(ih real head_metadata).
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_valid children].
   apply andb_and in children as [main branches_valid]. apply andb_and in main as [predicate_valid child].
   pose proof(nested_step_erased_nonvalue _ _ _ _ step real) as nonvalue.
   unfold nested_erased_nonvalue in nonvalue.
   cbn[trans nested_template_reduction_guard].
   destruct(AstUtils.decompose_app(trans c)) as [head args].
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(ih real child).
 - pose proof(nested_step_erased_nonvalue _ _ _ _ step real) as nonvalue.
   unfold nested_erased_nonvalue in nonvalue.
   cbn[trans nested_template_reduction_guard].
   destruct(AstUtils.decompose_app(trans c)) as [head args].
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(ih real metadata).
Qed.
End Guard.
Section Simulation.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
(** A step that only drops a lift (TO_REVIEW note 61) is invisible after
    erasure; every other step is a raw reduct. *)
Lemma nested_metadata_step_trans Γ t result (step:positivity_step Σ Γ t result)
 (metadata:nested_reduction_metadata Σ.1 t) :
 (trans result=trans t) + (nested_template_reduct declarations(trans t)=Some(trans result)).
Proof.
 destruct(positivity_drop step) eqn:drop; [left; exact(positivity_drop_erasure _ _ _ _ step drop)|right].
 apply(nested_guarded_structural_step_trans wfΣ translated _ _ _ step drop).
 exact(nested_metadata_reduction_guard wfΣ translated _ _ _ step drop metadata).
Qed.
Theorem nested_metadata_reduction_trans Γ t result
 (steps:positivity_reduction Σ Γ t result) (metadata:nested_reduction_metadata Σ.1 t) :
 nested_uniform_reduction declarations (trans t) (trans result).
Proof.
 induction steps as [t|t next result first steps ih].
 - apply nur_refl.
 - pose proof(ih (nested_reduction_metadata_step wfΣ Γ t next first metadata)) as rest.
   destruct(nested_metadata_step_trans Γ t next first metadata) as [same|reduced].
   + rw -same. exact rest.
   + eapply nur_step; [apply nested_template_reduct_selected; exact reduced|exact rest].
Qed.
Lemma nested_metadata_instance_step_trans Γ t result instance
 (step:positivity_step Σ Γ t result) (metadata:nested_reduction_metadata Σ.1 t) :
 (trans(subst_instance instance result)=trans(subst_instance instance t)) +
 (nested_template_reduct declarations(trans(subst_instance instance t))=
 Some(trans(subst_instance instance result))).
Proof.
 eapply nested_metadata_step_trans.
 - exact(nested_positivity_step_instance Σ instance Γ t result step).
 - now apply nested_reduction_metadata_instance.
Qed.
Theorem nested_metadata_instance_reduction_trans Γ t result instance
 (steps:positivity_reduction Σ Γ t result) (metadata:nested_reduction_metadata Σ.1 t) :
 nested_uniform_reduction declarations (trans(subst_instance instance t))
   (trans(subst_instance instance result)).
Proof.
 eapply nested_metadata_reduction_trans.
 - exact(nested_positivity_reduction_instance Σ instance Γ t result steps).
 - now apply nested_reduction_metadata_instance.
Qed.
Lemma nested_metadata_substitution_step_trans Γ t result values offset
 (step:positivity_step Σ Γ t result) (metadata:nested_reduction_metadata Σ.1 t)
 (arguments:forallb(nested_reduction_metadata Σ.1)values) :
 (trans(subst values offset result)=trans(subst values offset t)) +
 (nested_template_reduct declarations(trans(subst values offset t))=
 Some(trans(subst values offset result))).
Proof.
 eapply nested_metadata_step_trans.
 - exact(nested_positivity_step_substitution Σ values offset Γ t result step).
 - now apply nested_reduction_metadata_subst.
Qed.
Theorem nested_metadata_substitution_reduction_trans Γ t result values offset
 (steps:positivity_reduction Σ Γ t result) (metadata:nested_reduction_metadata Σ.1 t)
 (arguments:forallb(nested_reduction_metadata Σ.1)values) :
 nested_uniform_reduction declarations (trans(subst values offset t))
   (trans(subst values offset result)).
Proof.
 eapply nested_metadata_reduction_trans.
 - exact(nested_positivity_reduction_substitution Σ values offset Γ t result steps).
 - now apply nested_reduction_metadata_subst.
Qed.
Theorem nested_metadata_constructor_instance_reduction_trans Γ t result instance actual
 (steps:positivity_reduction Σ Γ t result) (metadata:nested_reduction_metadata Σ.1 t)
 (arguments:forallb(nested_reduction_metadata Σ.1)actual) :
 nested_uniform_reduction declarations (trans(nested_constructor_instance instance actual t))
   (trans(nested_constructor_instance instance actual result)).
Proof.
 eapply nested_metadata_reduction_trans.
 - exact(nested_positivity_reduction_constructor_instance Σ Γ t result instance actual steps).
 - now apply nested_constructor_instance_reduction_metadata.
Qed.
End Simulation.
