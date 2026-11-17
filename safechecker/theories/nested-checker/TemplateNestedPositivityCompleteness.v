(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityGuardConditions *)

(** Derive symbolic reduction-guard passage from preserved computational metadata.
    No typing judgment for the stepped term or separate guard premise is needed. *)
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityChecker.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
 PCUICInduction PCUICLiftSubst PCUICCases PCUICWeakeningEnvTyp PCUICCompletion PCUICPositivityReduction PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectPositivity
 TemplateNestedPositivityChecker
  TemplateNestedPositivityReflection PCUICNestedPositivitySpec PCUICNestedPositivityTransport.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityChecker.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require PCUICTelescopeWf PCUICAnnotatedSpine PCUICPositivityDefault PCUICClosed PCUICCaseInstantiation PCUICPrimitiveFree PCUICNestedPositivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require TemplateDirectPositivity TemplateDirectInductive TemplateDirectConstructorCheck TemplateBlockReadback.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness TemplateConversionTwoContexts PCUICNestedPositivityAbstraction TemplateConstructorReadback TemplateIndCheck TemplateDirectInductiveCorrectness.
From MetaRocq.Template Require AstUtils TemplateBasicAst.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From Equations Require Equations.
From Stdlib Require Program.Equality.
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
 |p u pars s c c' step ih
 |arity s' f f' step ih
 | | | | | | | ]; cbn[positivity_drop]; intros real metadata; try discriminate real; try reflexivity.
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_valid children].
   apply andb_and in children as [main branches]. apply andb_and in main as [predicate scrutinee].
   pose proof(nested_metadata_constructor_count _ _ Instance.empty _ scrutinee) as actual_count.
   unfold nested_case_head_metadata in head_valid. rw lookup in head_valid.
   destruct idecl.(ind_kelim) in head_valid; [|discriminate].
   assert(declared:declared_inductive Σ ci.(ci_ind) md idecl).
   { apply declared_inductive_from_gen. exact(lookup_inductive_declared _ _ _ _ lookup). }
   destruct(template_declared_inductive wfΣ translated declared) as [rawmd [rawbody [[block body_trans] raw_lookup]]].
   destruct(nested_translated_block_data _ _ _ block) as [_ [instance npars]].
   unfold TemplateNestedPositivityChecker.nested_template_instance in instance.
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
   pose proof(nested_structural_step_trans wfΣ translated _ _ _ step real (ih real head_metadata)) as reduced.
   cbn[trans].
   rw (nested_reduction_guard_snoc declarations _ (trans a) _ (direct_positivity_trans_nonempty head) reduced).
   exact(ih real head_metadata).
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
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [_ metadata]. exact(ih real metadata).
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
 - exact(nested_positivity_step_substitution Σ values offset Σ.1 Γ t result step metadata).
 - now apply nested_reduction_metadata_subst.
Qed.
Theorem nested_metadata_substitution_reduction_trans Γ t result values offset
 (steps:positivity_reduction Σ Γ t result) (metadata:nested_reduction_metadata Σ.1 t)
 (arguments:forallb(nested_reduction_metadata Σ.1)values) :
 nested_uniform_reduction declarations (trans(subst values offset t))
   (trans(subst values offset result)).
Proof.
 eapply nested_metadata_reduction_trans.
 - exact(nested_positivity_reduction_substitution wfΣ values offset Γ t result steps metadata).
 - now apply nested_reduction_metadata_subst.
Qed.
Theorem nested_metadata_constructor_instance_reduction_trans Γ t result instance actual
 (steps:positivity_reduction Σ Γ t result) (metadata:nested_reduction_metadata Σ.1 t)
 (arguments:forallb(nested_reduction_metadata Σ.1)actual) :
 nested_uniform_reduction declarations (trans(nested_constructor_instance instance actual t))
   (trans(nested_constructor_instance instance actual result)).
Proof.
 eapply nested_metadata_reduction_trans.
 - exact(nested_positivity_reduction_constructor_instance wfΣ Γ t result instance actual steps metadata).
 - now apply nested_constructor_instance_reduction_metadata.
Qed.
End Simulation.

(** * TemplateNestedPositivityTypedOrdinary *)

Set Default Goal Selector "1".
(** The nested worker preserves acceptance of ordinary positive constructors. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine.
Import PCUICNormalInjectivity.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateNestedPositivityChecker TemplateNestedPositivityReflection TemplateDirectPositivity TemplateDirectInductive TemplateDirectConstructorCheck TemplateBlockReadback TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PartialFixpoint.
Import TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.

Section RawStep.
Context (constraints:nested_positivity_environment)(declarations:Ast.Env.global_declarations) (kn:kername) (instance:Instance.t) (arities:list nat).
Let worker := nested_typed_exhaustive_body declarations constraints kn instance arities.
Lemma nested_typed_argument_step_complete heads bound rec depth t next
 (reduced:nested_inspection_reduct declarations kn heads t=Some next)
 (accepted:graph worker (nt_argument heads bound rec depth next) true) :
 graph worker (nt_argument heads bound rec depth t) true.
Proof.
 pose proof(nested_template_reduct_selected _ _ _ (nested_inspection_reduct_selected _ _ _ _ _ reduced)) as selected.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker (nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities (nested_typed_constructor_search declarations constraints) heads bound rec depth t) true).
 unfold nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth t); [constructor|].
 assert(fallback:orec_returns worker
   (let '(head,args):=AstUtils.decompose_app t in
    match head with
    | Ast.tInd ind u=>
      if existsb(fun h=>eqb h (ind,u)) heads then o_ret(forallb(nested_template_absent kn depth) args)
      else if eqb ind.(inductive_mind) kn then
        o_ret(direct_positive_occurrence kn instance arities t && forallb(nested_template_absent kn depth) args)
      else nested_exhaustive_open_with declarations kn (nested_typed_constructor_search declarations constraints) heads bound rec depth ind u args
    | _=>match nested_inspection_reduct declarations kn heads t with
      | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
      | None=>o_ret false end end) true).
 { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
   destruct head; try (rw reduced; eapply returns_call; [exact accepted|constructor]).
   rw (nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 - cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
Lemma nested_typed_argument_occurrence_complete heads bound rec depth ind u args
 (current:ind.(inductive_mind)=kn)
 (occurs:direct_positive_occurrence kn instance arities (Ast.mkApps(Ast.tInd ind u) args)=true)
 (absent:forallb(nested_template_absent kn depth) args=true) :
 graph worker (nt_argument heads bound rec depth (Ast.mkApps(Ast.tInd ind u) args)) true.
Proof.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker (nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities (nested_typed_constructor_search declarations constraints) heads bound rec depth
   (Ast.mkApps(Ast.tInd ind u) args)) true).
 unfold nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth (Ast.mkApps(Ast.tInd ind u) args)); [constructor|].
 destruct args as [|a args]; cbn[Ast.mkApps AstUtils.decompose_app] in occurs |- *.
 all: destruct(existsb(fun h=>eqb h (ind,u)) heads); [rw absent; constructor|].
 all: rw current eqb_refl occurs absent; constructor.
Qed.
End RawStep.
Section Completeness.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations} (view:template_environment_view Σ declarations)
 (constraints:nested_positivity_environment)(kn:kername) (md:mutual_inductive_body).
Let worker := nested_typed_exhaustive_body declarations constraints kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)).



Lemma nested_typed_exhaustive_ordinary_reduction_complete heads bound rec (closed:nested_opened kn heads=false) Γ t result (red:positivity_reduction Σ Γ t result) :
 forall T, typing Σ Γ t T -> graph worker (nt_argument heads bound rec #|Γ| (trans result)) true ->
 graph worker (nt_argument heads bound rec #|Γ| (trans t)) true.
Proof.
 induction red as [t|t u v reduction red ih]; intros T typed accepted; [exact accepted|].
 pose proof(nested_positivity_step_trans wfΣ hInj hNorm view _ _ _ reduction _ typed) as simulated.
 pose proof(ih _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed).1 accepted) as rest.
 destruct(positivity_drop reduction).
 - (* A silent push leaves the erasure unchanged (TO_REVIEW note 98). *)
   rw -simulated. exact rest.
 - eapply nested_typed_argument_step_complete; [|exact rest].
   rw (nested_inspection_reduct_unopened _ _ _ _ closed). exact simulated.
Qed.

Theorem nested_typed_exhaustive_ordinary_argument_complete heads bound (closed:nested_opened kn heads=false) Γ t (positive:positive_cstr_arg Σ kn md Γ t) :
 forall rec T, typing Σ Γ t T -> graph worker (nt_argument heads bound rec #|Γ| (trans t)) true.
Proof.
 induction positive as
   [Γ ty free|Γ args ind body count free declared|Γ na s b ty ty' T positive ih|
    Γ na sa sb ty ty' free positive ih|Γ ty ty' reduction positive ih|Γ s s' ty positive ih]; intros rec result_type typed.
 - unfold graph,worker. cbn[nested_typed_exhaustive_body]. unfold nested_exhaustive_argument_body_with.
   rw (nested_absent_trans _ _ _ free). constructor.
 - cbn[trans]. apply nested_typed_argument_occurrence_complete.
   + exact(proj1 declared).
   + exact(direct_positive_occurrence_complete kn md Γ ind args body count free declared).
   + exact(nested_free_arguments kn _ _ free).
 - eapply nested_typed_argument_step_complete.
   + rw (nested_inspection_reduct_unopened _ _ _ _ closed). exact(nested_positivity_step_trans wfΣ hInj hNorm view _ _ _ (pos_zeta Σ Γ na s b ty ty' T) _ typed).
   + exact(ih _ _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ (pos_zeta Σ Γ na s b ty ty' T) _ typed).1).
 - pose proof(ih (nested_template_binder_flag declarations rec (trans ty) :: rec) _ (inversion_Prod_codom typed)) as accepted.
   unfold graph,worker. cbn[nested_typed_exhaustive_body]. unfold nested_exhaustive_argument_body_with.
   destruct(nested_template_absent kn #|Γ| (trans(tProd na sa sb ty ty'))); [constructor|].
   cbn[trans]. rw (nested_absent_trans _ _ _ free).
   apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
 - eapply nested_typed_exhaustive_ordinary_reduction_complete; [exact closed|exact reduction|exact typed|].
   exact(ih _ _ (positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)).
 - cbn [trans]. exact (ih rec _ (PCUICConversionBoundary.inversion_tUp typed).1).
Qed.
Theorem nested_typed_exhaustive_ordinary_constructor_complete heads bound (closed:nested_opened kn heads=false) reduce i Γ t
 (positive:positive_cstr Σ kn md i Γ t) :
 forall rec T, typing Σ Γ t T ->
 graph worker (nt_constructor heads bound rec #|Γ| (mkInd kn i) (abstract_ind_instance md) reduce (trans t)) true.
Proof.
 induction positive as [Γ args free|Γ na s b ty ty' T positive ih|Γ na sa sb ty ty' argument positive ih];
 intros rec result_type typed.
 - pose proof(nested_free_arguments kn _ _ free) as absent.
   unfold graph,worker. cbn[nested_typed_exhaustive_body]. unfold nested_template_constructor_body.
   cbn[trans]. destruct args; cbn[map Ast.mkApps AstUtils.decompose_app] in absent |- *;
     rw !eqb_refl absent; constructor.
 - pose proof(ih rec _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _
     (pos_zeta Σ Γ na s b ty ty' T) _ typed).1) as accepted.
   unfold graph,worker. cbn[nested_typed_exhaustive_body nested_template_constructor_body trans].
   unfold TemplateSyntaxSharing.shared_subst1, TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
   rw -(trans_subst ty' [b] 0).
   apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
 - pose proof(nested_typed_exhaustive_ordinary_argument_complete heads bound closed _ _ argument rec _
     (unlift_TypUniv(annotated_prod_decl typed))) as domain.
   pose proof(ih (nested_template_binder_flag declarations rec (trans ty) :: rec) _ (inversion_Prod_codom typed)) as codomain.
   unfold graph,worker. cbn[nested_typed_exhaustive_body nested_template_constructor_body trans].
   apply orec_returns_graph. eapply returns_call; [exact domain|].
   eapply returns_call; [exact codomain|constructor].
Qed.

Corollary template_nested_typed_exhaustive_ordinary_argument_complete Γ t T
 (typed:typing Σ Γ t T) (positive:positive_cstr_arg Σ kn md Γ t) :
 template_nested_typed_exhaustive declarations constraints kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies)) (nt_argument [] None (nested_rec_flags Σ Γ) #|Γ| (trans t)) ↦ true.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)).
 exact(nested_typed_exhaustive_ordinary_argument_complete [] None eq_refl _ _ positive _ _ typed).
Qed.

Corollary template_nested_typed_exhaustive_ordinary_constructor_complete i t T
 (typed:typing Σ [] t T) (positive:positive_cstr Σ kn md i [] t) :
 template_nested_typed_exhaustive_constructor declarations constraints kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies)) i (trans t) ↦ true.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)).
 exact(nested_typed_exhaustive_ordinary_constructor_complete [] None eq_refl false _ _ _ positive _ _ typed).
Qed.
(** Compatibility with the constructor evidence produced by SafeChecker.
    No normalization premise is needed for these successful executions. *)
Theorem template_nested_typed_exhaustive_ordinary_checked_constructors_complete rawmd i cds datas
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (inputs:All2 (direct_positive_constructor_input Σ kn #|rawmd.(Ast.Env.ind_bodies)|
   #|md.(ind_params)| (abstract_ind_instance md)) cds datas)
 (positive:All(fun cd=>positive_cstr Σ kn md i [] cd.(cstr_type)) cds) :
 nested_typed_exhaustive_check_constructors declarations constraints kn rawmd (map ind_realargs md.(ind_bodies))
   i (map direct_constructor_checked datas) ↦ true.
Proof.
 induction inputs as [|cd data cds datas [[[s typed] encoded] shaped] inputs ih]; [apply hasdef_ret|].
 destruct(All_uncons positive) as [head tail].
 cbn[map nested_typed_exhaustive_check_constructors]. rw instance -encoded.
 destruct(translated_constructor_naming kn #|rawmd.(Ast.Env.ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) cd) as [args [indices erased]]. rw erased.
 eapply hasdef_bind.
 - exact(template_nested_typed_exhaustive_ordinary_constructor_complete i _ _ typed head).
 - exact(ih tail).
Qed.
End Completeness.

(** * TemplateNestedPositivityTypedCandidatesComplete *)

(** Coverage of every typed abstraction by a completed candidate enumeration.
    Proof classification is respected even on rejection and fallback paths. *)
Import utils.
Import BasicAst Universes.
Import PCUICToTemplateOccurrence.
Import TemplateConversion TemplateConversionTwoContexts TemplateDirectPositivity TemplateNestedPositivityTypedChecker TemplateNestedPositivityChecker PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Coverage.
Context(declarations:Ast.Env.global_declarations)(run:nested_typed_reader)
 (owner marker:inductive)(u:Instance.t)(nrec:nat).
Let worker:=nested_typed_candidate_body declarations run owner marker u nrec.
Lemma nested_typed_candidate_execution_classified Γ parameters t results s
 (classified:nested_source_sort_with run Γ t ↦ Some s)
 (execution:graph worker(Γ,(parameters,t))results):
 orec_returns worker
   (match s with
    |sSProp=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then [t]else [])
    |_=>orec_bind(nested_typed_candidate_children declarations run owner marker u nrec Γ parameters t)
      (fun choices=>o_ret((if template_no_ind_occ owner.(inductive_mind)t then [t]else [])++choices))
    end)results.
Proof.
 apply orec_graph_returns in execution.
 cbn[worker nested_typed_candidate_body]in execution.
 apply orec_returns_bind_inv in execution as [observed [read returned]].
 apply nested_candidate_lift_inv in read.
 pose proof(nested_partial_result_unique _ _ _ read classified)as same. subst observed.
 destruct s;exact returned.
Qed.
Lemma nested_typed_candidate_execution_parts Γ parameters t results s
 (classified:nested_source_sort_with run Γ t ↦ Some s)(nonproof:s<>sSProp)
 (execution:graph worker(Γ,(parameters,t))results):exists choices,
 orec_returns worker(nested_typed_candidate_children declarations run owner marker u nrec Γ parameters t)choices /\
 results=(if template_no_ind_occ owner.(inductive_mind)t then [t]else [])++choices.
Proof.
 pose proof(nested_typed_candidate_execution_classified _ _ _ _ _ classified execution)as checked.
 destruct s;[contradiction| |].
 all: apply orec_returns_bind_inv in checked as [choices [children returned]];
 apply orec_returns_ret_inv in returned;exists choices;split;[exact children|symmetry;exact returned].
Qed.
Lemma nested_typed_candidate_inductive_children Γ parameters t ind v args
 (shape:AstUtils.decompose_app t=(Ast.tInd ind v,args)) :
 nested_typed_candidate_children declarations run owner marker u nrec Γ parameters t =
 (if eqb ind.(inductive_mind)owner.(inductive_mind) then
    if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
      orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)parameters))
        (fun uniform=>o_ret(match uniform with Some true=>[Ast.mkApps(Ast.tInd marker u)(skipn nrec args)]|_=>[]end))
    else o_ret []
  else orec_bind(nested_typed_candidate_arguments Γ parameters args)(fun results=>o_ret(map(Ast.mkApps(Ast.tInd ind v))results))).
Proof.
 unfold nested_typed_candidate_children. destruct t; cbn[AstUtils.decompose_app]in shape; try discriminate;
 inversion shape; subst; reflexivity.
Qed.
Lemma nested_typed_candidate_reduction_children Γ parameters t next
 (step:direct_positivity_reduct declarations t=Some next) :
 nested_typed_candidate_children declarations run owner marker u nrec Γ parameters t =
 nested_typed_candidate_call Γ parameters next o_ret.
Proof.
 unfold nested_typed_candidate_children. destruct t; try discriminate step;
 cbn[AstUtils.decompose_app]; try now rw step.
 destruct t.
 all: try (now rw step).
 all: discriminate step.
Qed.
Theorem nested_typed_abstraction_candidates_complete : forall Γ parameters source output,
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters source output ->
 forall results,graph worker(Γ,(parameters,source))results -> In output results.
Proof.
 fix complete 5. intros Γ parameters source output abstraction results execution.
 destruct abstraction as [Γ parameters source s classified absent|
   Γ parameters source args s classified nonproof shape uniform absent|
   Γ parameters source ind v args outputs s classified nonproof shape foreign fields|
   Γ parameters na A B A' B' s classified nonproof domain body|
   Γ parameters na A B A' B' s classified nonproof domain body|
   Γ parameters source next output s classified nonproof step rest].
 all: try (destruct(nested_typed_candidate_execution_parts _ _ _ _ _ classified nonproof execution)
     as [choices [checked same]]; subst results).
 - pose proof (nested_typed_candidate_execution_classified _ _ _ _ _ classified execution) as checked.
   destruct s; cbn in checked.
   + rw absent in checked. apply orec_returns_ret_inv in checked. subst results. now left.
   + apply orec_returns_bind_inv in checked as [choices [children returned]].
     apply orec_returns_ret_inv in returned. subst results. apply in_or_app. left. rw absent. now left.
   + apply orec_returns_bind_inv in checked as [choices [children returned]].
     apply orec_returns_ret_inv in returned. subst results. apply in_or_app. left. rw absent. now left.
 - apply in_or_app. right.
   rw(nested_typed_candidate_inductive_children _ _ _ _ _ _ shape)
     !eqb_refl absent in checked.
   apply orec_returns_bind_inv in checked as [accepted [uniform_exec returned]].
   apply nested_candidate_lift_inv in uniform_exec.
   assert(accepted=Some true).
   { exact(nested_partial_result_unique _ _ _ uniform_exec uniform). }
   subst accepted. apply orec_returns_ret_inv in returned. subst choices. now left.
 - apply in_or_app. right.
   rw(nested_typed_candidate_inductive_children _ _ _ _ _ _ shape)in checked.
   destruct(eqb_spec ind.(inductive_mind)owner.(inductive_mind)); [contradiction|].
   apply orec_returns_bind_inv in checked as [candidates [arguments returned]].
   apply orec_returns_ret_inv in returned. subst choices. apply in_map.
   clear shape foreign execution classified nonproof. revert args outputs fields candidates arguments.
   fix traverse 3. intros args outputs fields candidates arguments.
   destruct fields as [|arg output args outputs head tail].
   + cbn[nested_typed_candidate_arguments]in arguments. apply orec_returns_ret_inv in arguments. subst candidates. now left.
   + cbn[nested_typed_candidate_arguments]in arguments.
     apply orec_returns_call_inv in arguments as [first [first_exec continuation]].
     apply orec_returns_bind_inv in continuation as [rest [rest_exec returned]].
     apply orec_returns_ret_inv in returned. subst candidates.
     apply nested_candidate_pairs_member. exists output,outputs. split.
     * exact(complete _ _ _ _ head _ first_exec).
     * split; [exact(traverse _ _ tail _ rest_exec)|reflexivity].
 - apply in_or_app. right. cbn[nested_typed_candidate_children]in checked.
   apply orec_returns_call_inv in checked as [left [first continuation]].
   apply orec_returns_call_inv in continuation as [right [second returned]].
   apply orec_returns_ret_inv in returned. subst choices.
   apply nested_candidate_pairs_member. exists A',B'. split.
   + exact(complete _ _ _ _ domain _ first).
   + split; [exact(complete _ _ _ _ body _ second)|reflexivity].
 - apply in_or_app. right. cbn[nested_typed_candidate_children]in checked.
   apply orec_returns_call_inv in checked as [left [first continuation]].
   apply orec_returns_call_inv in continuation as [right [second returned]].
   apply orec_returns_ret_inv in returned. subst choices.
   apply nested_candidate_pairs_member. exists A',B'. split.
   + exact(complete _ _ _ _ domain _ first).
   + split; [exact(complete _ _ _ _ body _ second)|reflexivity].
 - apply in_or_app. right.
   rw(nested_typed_candidate_reduction_children _ _ _ _ step)in checked.
   apply orec_returns_call_inv in checked as [outputs [next_exec returned]].
   apply orec_returns_ret_inv in returned. subst choices.
   exact(complete _ _ _ _ rest _ next_exec).
Qed.
End Coverage.

(** * TemplateNestedPositivityTypedExecutionPost *)

(** A completed preferred/fallback search covers every typed abstraction. *)
Import utils.
Import BasicAst Universes.
Import PartialFixpoint TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker.
Import Util Partial PFix.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_typed_candidate_preferred_post {Q:Type}{R:Q->Type}(post:forall q,R q->Prop)
 declarations run owner marker u nrec Γ parameters source(check:Ast.term->orec Q R bool)output
 (abstracted:nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters source output)
 (checked:nested_orec_post post(check output)(fun result=>result=true)):
 nested_orec_post post(nested_typed_candidate_preferred declarations run owner marker u nrec Γ parameters source check)
  (fun result=>result=true).
Proof.
 assert(fallback:nested_orec_post post
   (orec_bind(o_lift(nested_typed_candidates declarations run owner marker u nrec Γ parameters source))
     (nested_candidate_search check))(fun result=>result=true)).
 { eapply nested_orec_post_bind with(P:=fun results=>In output results).
   - apply nested_orec_post_lift. intros results enumerated.
     eapply nested_typed_abstraction_candidates_complete;[exact abstracted|].
     exact(proj2(computational_pfix_graph_iff _ _ _)enumerated).
   - intros results member. eapply nested_candidate_search_post;eassumption. }
 unfold nested_typed_candidate_preferred.
 eapply nested_orec_post_bind;[apply nested_orec_post_true|].
 intros[preferred|]unused;[|exact fallback].
 eapply nested_orec_post_bind;[apply nested_orec_post_true|].
 intros[|]unused2;[reflexivity|exact fallback].
Qed.

(** * TemplateNestedPositivityTypedExecutionOpening *)

Import PCUICToTemplateOccurrence.
Import TemplateNestedPositivityChecker PartialFixpoint TemplateConversionSimulations TemplateNestedPositivitySoundness TemplateNestedPositivityReflection PCUICNestedPositivitySpec PCUICNestedPositivityTransport PCUICNestedPositivityAbstraction TemplateDirectConstructorCheck TemplateConstructorReadback.
Import Lia.
Import PCUICAstUtils PCUICClosed PCUICCaseInstantiation.
Import PCUICClosedTyp.
Import PCUICPrimitiveFree.
(** Positive declarative openings imply acceptance whenever their calls return.
    All admissible source abstractions are covered, including earlier failed
    prefixes and the marker chosen by the worker. No accessibility premise is
    needed to establish this postcondition of a completed execution. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICPositivityReduction PCUICGuardSpecification PCUICNestedPositivity.
Import PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateDirectPositivity TemplateNestedPositivityReflection PCUICNestedPositivitySpec PartialFixpoint TemplateBlockReadback TemplateIndCheck PCUICNestedPositivityTransport.
Import TemplateNestedPositivityChecker.
Import TemplateNestedPositivityChecker.
Import TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness TemplateDirectInductiveCorrectness.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateNestedPositivityChecker.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section RawStep.
Context (constraints:nested_positivity_environment)(declarations:Ast.Env.global_declarations) (kn:kername) (instance:Instance.t) (arities:list nat).
Context(post:forall q,nested_template_response q->Prop).
Let search:=nested_typed_constructor_search declarations constraints.
Let worker := nested_typed_exhaustive_body declarations constraints kn instance arities.
Lemma nested_typed_exhaustive_argument_step_post heads bound rec depth t next
 (reduced:nested_inspection_reduct declarations kn heads t=Some next)
 (accepted:nested_orec_post post (nested_template_call (nt_argument heads bound rec depth next) o_ret)(fun result=>result=true)) :
 nested_orec_post post (worker (nt_argument heads bound rec depth t))(fun result=>result=true).
Proof.
 pose proof(nested_template_reduct_selected _ _ _ (nested_inspection_reduct_selected _ _ _ _ _ reduced)) as selected.
 change(nested_orec_post post (nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities search heads bound rec depth t)(fun result=>result=true)).
 unfold nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth t); [constructor|].
 assert(fallback:nested_orec_post post
   (let '(head,args):=AstUtils.decompose_app t in
    match head with
    | Ast.tInd ind u=>
      if existsb(fun h=>eqb h (ind,u)) heads then o_ret(forallb(nested_template_absent kn depth) args)
      else if eqb ind.(inductive_mind) kn then
        o_ret(direct_positive_occurrence kn instance arities t && forallb(nested_template_absent kn depth) args)
      else nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args
    | _=>match nested_inspection_reduct declarations kn heads t with
      | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
      | None=>o_ret false end end)(fun result=>result=true)).
 { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
   destruct head; try (rw reduced; exact accepted).
   rw (nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 - cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
Lemma nested_typed_exhaustive_argument_occurrence_post heads bound rec depth ind u args
 (current:ind.(inductive_mind)=kn)
 (occurs:direct_positive_occurrence kn instance arities (Ast.mkApps(Ast.tInd ind u) args)=true)
 (absent:forallb(nested_template_absent kn depth) args=true) :
 nested_orec_post post (worker (nt_argument heads bound rec depth (Ast.mkApps(Ast.tInd ind u) args)))(fun result=>result=true).
Proof.
 change(nested_orec_post post (nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities search heads bound rec depth
   (Ast.mkApps(Ast.tInd ind u) args))(fun result=>result=true)).
 unfold nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth (Ast.mkApps(Ast.tInd ind u) args)); [constructor|].
 destruct args as [|a args]; cbn[Ast.mkApps AstUtils.decompose_app] in occurs |- *.
 all: destruct(existsb(fun h=>eqb h (ind,u)) heads); [rw absent; constructor|].
 all: rw current eqb_refl occurs absent; constructor.
Qed.
End RawStep.
Section Raw.
Context (constraints:nested_positivity_environment)(declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat).
Context(post:forall q,nested_template_response q->Prop).
Let worker:=nested_typed_exhaustive_body declarations constraints kn instance arities.
Lemma nested_typed_exhaustive_container_step_post heads bound rec depth head u t next
 (reduced:nested_inspection_reduct declarations kn heads t=Some next)
 (accepted:nested_orec_post post (nested_template_call (nt_constructor heads bound rec depth head u true next) o_ret)(fun result=>result=true)) :
 nested_orec_post post (worker (nt_constructor heads bound rec depth head u true t))(fun result=>result=true).
Proof.
 pose proof(nested_template_reduct_selected _ _ _ (nested_inspection_reduct_selected _ _ _ _ _ reduced)) as selected.
 change(nested_orec_post post(nested_template_constructor_body declarations (nested_declared_set declarations) kn heads bound rec depth head u true t)(fun result=>result=true)).
 unfold nested_template_constructor_body.
 assert(fallback:nested_orec_post post
  (let '(h,args):=AstUtils.decompose_app t in
   if match h with Ast.tInd i v=>eqb i head && eqb v u && forallb(nested_template_absent kn depth) args
      | _=>false end then o_ret true else
   match nested_inspection_reduct declarations kn heads t with
   | Some next=>nested_template_call(nt_constructor heads bound rec depth head u true next) o_ret
   | None=>o_ret false end)(fun result=>result=true)).
 { destruct(AstUtils.decompose_app t) as [h args] eqn:shape.
   destruct h; try(rw reduced;exact accepted).
   rw(nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
End Raw.
Section OpeningPost.
Context(constraints:nested_positivity_environment)(declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (post:forall q,nested_template_response q->Prop).
Let search:=nested_typed_constructor_search declarations constraints.
Lemma nested_typed_exhaustive_constructors_post heads bound rec depth ind marker u md nrec actual sources
 (fields:All(fun source=>∑ abstracted,
 nested_typed_constructor_abstraction declarations constraints ind marker md nrec source abstracted *
 nested_orec_post post(nested_template_call(nt_constructor((marker,u)::heads) bound
   (nested_template_open_flags declarations u md nrec actual rec) (md.(Ast.Env.ind_npars) - nrec + depth) marker u true
   (Ast.subst0(List.rev (nested_template_open_arguments md nrec actual))(subst_instance u abstracted)))o_ret)(fun accepted=>accepted=true))sources):
 nested_orec_post post(nested_exhaustive_constructors_with declarations search
   heads bound rec depth ind marker u md nrec actual sources)(fun accepted=>accepted=true).
Proof.
 induction fields as[|source sources [abstracted[abstraction checked]]fields ih];[reflexivity|].
 cbn[nested_exhaustive_constructors_with]. unfold search at 1. rw nested_typed_constructor_search_unfold.
 eapply nested_orec_post_bind.
 - eapply nested_typed_candidate_preferred_post;[exact abstraction|exact checked].
 - intros accepted ->. exact ih.
Qed.
Lemma nested_typed_exhaustive_prefixes_post heads bound rec depth ind marker u md actual sources candidates nrec
 (member:In nrec candidates)
 (accepted:nested_orec_post post(nested_exhaustive_constructors_with declarations search
   heads bound rec depth ind marker u md nrec actual sources)(fun result=>result=true)):
 nested_orec_post post(nested_exhaustive_prefixes_with declarations search
   heads bound rec depth ind marker u md actual sources candidates)(fun result=>result=true).
Proof.
 induction candidates as[|prefix candidates ih];[contradiction|].
 cbn[nested_exhaustive_prefixes_with]. destruct member as[<-|member].
 - eapply nested_orec_post_bind;[exact accepted|]. intros result ->. reflexivity.
 - eapply nested_orec_post_bind;[apply nested_orec_post_true|].
   intros[|]unused;[reflexivity|]. now apply ih.
Qed.
Lemma nested_typed_exhaustive_open_post heads bound rec depth ind u args md body
 (lookup:template_inductive declarations ind=Some(md,body))
 (valid:nested_raw_open_valid kn depth ind u args md body)
 (admits:nested_bound_admits bound (nested_boundary declarations ind u args)=true)
  (captures:nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)=true)
 (freshness:forall selected,post(nt_fresh(kn.1,(kn.2 ++ "_nested")%bs)heads args
  (map(nested_template_source ind md)body.(Ast.Env.ind_ctors)))selected ->
  nested_template_freshb declarations kn selected heads args
   (map(nested_template_source ind md)body.(Ast.Env.ind_ctors))=true)
 (positive:forall selected,nested_template_freshb declarations kn selected heads args
   (map(nested_template_source ind md)body.(Ast.Env.ind_ctors))=true ->
   ∥∑ nrec,In nrec(seq(nested_template_prefix kn(firstn md.(Ast.Env.ind_npars)args))
     (S (nested_template_uniform_bound md)-nested_template_prefix kn(firstn md.(Ast.Env.ind_npars)args))) *
   nested_orec_post post(nested_exhaustive_constructors_with declarations search heads (Some (nested_boundary declarations ind u args)) rec depth ind
     (mkInd selected 0)u md nrec(firstn md.(Ast.Env.ind_npars)args)
     (map(nested_template_source ind md)body.(Ast.Env.ind_ctors)))(fun result=>result=true)∥):
 nested_orec_post post(nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args)
   (fun result=>result=true).
Proof.
 unfold nested_exhaustive_open_with. rw lookup.
 fold(nested_raw_open_valid kn depth ind u args md body).
 rw valid admits captures. cbn[nested_template_call nested_orec_post]. split;[exact I|].
 intros selected fresh. destruct(positive selected(freshness selected fresh))as[[nrec[member accepted]]].
 eapply nested_typed_exhaustive_prefixes_post;eassumption.
Qed.
Lemma nested_typed_exhaustive_argument_open_post heads bound rec depth ind u args
 (present:nested_template_absent kn depth(Ast.mkApps(Ast.tInd ind u)args)=false)
 (inactive:existsb(fun h=>eqb h(ind,u))heads=false)
 (foreign:ind.(inductive_mind)<>kn)
 (opened:nested_orec_post post(nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args)
   (fun result=>result=true)):
 nested_orec_post post(nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities search heads bound rec depth
   (Ast.mkApps(Ast.tInd ind u)args))(fun result=>result=true).
Proof.
 unfold nested_exhaustive_argument_body_with. rw present.
 destruct args as[|a args];cbn[Ast.mkApps AstUtils.decompose_app];rw inactive.
 all:destruct(eqb_spec ind.(inductive_mind)kn);[contradiction|exact opened].
Qed.
End OpeningPost.
Section Execution.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 (kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).
Context(post:forall q,nested_template_response q->Prop)
 (freshness:forall candidate heads args sources selected,post(nt_fresh candidate heads args sources)selected ->
   nested_template_freshb declarations kn selected heads args sources=true).
Let worker:=nested_typed_exhaustive_body declarations (nested_positivity_environment_of Σ.1) kn (abstract_ind_instance md)(map ind_realargs md.(ind_bodies)).

Lemma nested_typed_declarative_exhaustive_open_post
 (Pc:list nesting_head->context->inductive->Instance.t->term->Type) heads bound Γ name u args container body nrec
 (declared:declared_inductive Σ (mkInd name 0) container body)
 (single:container.(ind_bodies)=[body])
 (indices:nested_indices_nonrecursive kn u container.(ind_params)(firstn container.(ind_npars) args) body)
 (foreign:name<>kn)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (bounded:nrec<=container.(ind_npars))
 (recorded:nrec<=container.(ind_npars_rec))
 (arity:#|args|=ind_realargs body)
 (absent:All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term))(skipn nrec args))
 (closed:closedn #|Γ| (tInd (mkInd name 0) u args))
 (present:nested_template_absent kn #|Γ| (trans(tInd (mkInd name 0) u args))=false)
 (inactive:existsb(fun h=>eqb h (mkInd name 0,u)) heads=false)
 (positive:forall marker,
   lookup_env Σ marker.(inductive_mind)=None -> marker.(inductive_mind)<>kn -> marker.(inductive_ind)=0 ->
   All(fun head=>Box(marker.(inductive_mind)<>head.1.(inductive_mind))) heads ->
   All(fun t=>Box(no_ind_occ marker.(inductive_mind) t)) args ->
   All(fun cd=>Box(no_ind_occ marker.(inductive_mind)(nested_constructor_source name container body cd))) body.(ind_ctors) ->
   All(fun cd=>∑ abstracted,
    comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) marker (abstract_ind_instance container) nrec
     (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
    Pc ((marker,u)::heads) (Γ ,,, nested_open_context u container nrec args) marker u
     (nested_constructor_instance u(nested_open_arguments container nrec args) abstracted)) body.(ind_ctors))
 (admits:nested_bound_admits bound (nested_boundary declarations (mkInd name 0) u (map trans args))=true)
 (captures:nested_capture_free Σ Γ (tInd (mkInd name 0) u args))
 (complete:forall selected,
   nested_template_freshb declarations kn selected heads(map trans args)
    (map(fun cd=>trans(nested_constructor_source name container body cd)) body.(ind_ctors)) ->
   forall cd, In cd body.(ind_ctors) -> forall abstracted,
    comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) (mkInd selected 0) (abstract_ind_instance container) nrec
     (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted ->
    Pc ((mkInd selected 0,u)::heads) (Γ ,,, nested_open_context u container nrec args) (mkInd selected 0) u
     (nested_constructor_instance u(nested_open_arguments container nrec args) abstracted) ->
    nested_orec_post post(nested_template_call(nt_constructor((mkInd selected 0,u)::heads) (Some (nested_boundary declarations (mkInd name 0) u (map trans args)))
      (nested_rec_flags Σ (Γ ,,, nested_open_context u container nrec args)) #|Γ ,,, nested_open_context u container nrec args|
      (mkInd selected 0)u true(trans(nested_constructor_instance u(nested_open_arguments container nrec args)abstracted)))o_ret)
     (fun result=>result=true)):
 nested_orec_post post(worker(nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans(tInd(mkInd name 0)u args))))(fun result=>result=true).
Proof.
 eapply nested_typed_exhaustive_argument_open_post;[exact present|exact inactive|exact foreign|].
 destruct(nested_opening_metadata_trans wfΣ translated kn Γ(mkInd name 0)u args container body nrec
   declared single indices eq_refl foreign parameters bounded recorded arity absent closed)
   as[rawmd[rawbody[[[[[block metadata]lookup]valid]candidate]sources]]].
 assert(metadata_one:trans_one_ind_body name 1 #|container.(ind_params)|
   (abstract_ind_instance container)body=Some rawbody)by now rw single in metadata.
 eapply nested_typed_exhaustive_open_post;[exact lookup|exact valid|exact admits|exact (eq_trans (nested_template_capture_free_spec (nested_rec_flags Σ Γ) 0 (tInd (mkInd name 0) u args)) captures)|intros;now eapply freshness|].
 intros selected fresh. pose proof fresh as selected_fresh. rw sources in selected_fresh.
 destruct(nested_selected_fresh_readback translated kn selected heads args _ fresh)
   as[[[missing different]distinct]actuals].
 pose proof(nested_selected_constructor_sources_fresh kn selected heads args name container body rawmd rawbody
   sources fresh)as original_sources.
 pose proof(positive(mkInd selected 0)missing different eq_refl (All_impl distinct (fun _ h=>box h))
     (All_impl actuals (fun _ h=>box h)) (All_impl original_sources (fun _ h=>box h)))as fields.
 apply sq. exists nrec. split;[exact candidate|].
 destruct(nested_translated_block_data _ _ _ block) as [raw_params [_ raw_npars]].
 assert(open_depth:#|Γ ,,, nested_open_context u container nrec args|=(rawmd.(Ast.Env.ind_npars)-nrec+#|Γ|)%nat).
 { rw app_context_length (nested_open_context_length u container nrec args parameters) raw_npars. reflexivity. }
 assert(open_flags:nested_rec_flags Σ (Γ ,,, nested_open_context u container nrec args)=
   nested_template_open_flags declarations u rawmd nrec (firstn rawmd.(Ast.Env.ind_npars) (map trans args)) (nested_rec_flags Σ Γ)).
 { rw nested_template_open_flags_firstn; [rw raw_npars; exact bounded|].
   rw (nested_template_open_flags_agree declarations Σ (nested_declared_agree_translated Σ declarations translated) rawmd container u nrec args Γ raw_params raw_npars).
   reflexivity. }
 assert(open_erased:map trans (nested_open_arguments container nrec args)=
   nested_template_open_arguments rawmd nrec (firstn rawmd.(Ast.Env.ind_npars) (map trans args))).
 { rw nested_template_open_arguments_firstn; [rw raw_npars; exact bounded|].
   rw (nested_template_open_arguments_trans rawmd container nrec args raw_npars). reflexivity. }
 destruct(nested_typed_opening_payload_trans wfΣ kernel translated name u (nested_open_arguments container nrec args) container body rawmd rawbody
   (mkInd selected 0)nrec
   (fun abstracted=>Pc((mkInd selected 0,u)::heads)(Γ ,,, nested_open_context u container nrec args)(mkInd selected 0)u
     (nested_constructor_instance u(nested_open_arguments container nrec args)abstracted))
   (fun output=>nested_orec_post post(nested_template_call(nt_constructor((mkInd selected 0,u)::heads) (Some (nested_boundary declarations (mkInd name 0) u (map trans args)))
      (nested_template_open_flags declarations u rawmd nrec (firstn rawmd.(Ast.Env.ind_npars) (map trans args)) (nested_rec_flags Σ Γ))
      (rawmd.(Ast.Env.ind_npars)-nrec+#|Γ|)
      (mkInd selected 0)u true output)o_ret)(fun result=>result=true))
   declared parameters block metadata_one fields)as[executions].
 - intros cd member output abstraction accepted.
   have done := complete selected selected_fresh cd member output abstraction accepted.
   rw open_depth open_flags in done. exact (sq done).
 - rw open_erased in executions. now apply nested_typed_exhaustive_constructors_post.
Qed.
End Execution.

(** * TemplateNestedPositivityTypedExecutionCompleteness *)

Import PCUICToTemplateOccurrence.
Import TemplateNestedPositivityChecker TemplateConversionSimulations TemplateNestedPositivitySoundness TemplateNestedPositivityReflection PCUICNestedPositivitySpec PCUICNestedPositivityTransport PCUICNestedPositivityAbstraction TemplateDirectConstructorCheck TemplateConstructorReadback.
Import Lia.
Import PCUICAstUtils PCUICClosed PCUICCaseInstantiation.
Import PCUICClosedTyp.
Import PCUICPrimitiveFree.
(** On typed constructor inputs, completed runs reject exactly the nonpositive
    blocks. Functional
    induction on execution uses exhaustive candidate/prefix coverage and carries
    computational metadata through symbolic fields. The final block iff assumes
    only an actual result, not source/inspection accessibility. It does not prove
    that a result exists for every well-typed input. *)
Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICPositivityReduction PCUICGuardSpecification PCUICNestedPositivity.
Import PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateDirectPositivity TemplateNestedPositivityReflection PCUICNestedPositivitySpec PartialFixpoint TemplateBlockReadback TemplateIndCheck PCUICNestedPositivityTransport.
Import TemplateNestedPositivityChecker.
Import TemplateNestedPositivityChecker.
Import PartialFixpoint TemplateNestedPositivityChecker.
Import TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness PCUICNestedPositivityTransport TemplateDirectInductiveCorrectness.
Import TemplateNestedPositivityChecker.
Import Util Partial PFix.
Import ssreflect ssrbool Program.Equality.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Completeness.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 (kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).
Let worker:=nested_typed_exhaustive_body declarations (nested_positivity_environment_of Σ.1) kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies)).
Definition nested_typed_exhaustive_acceptance_post q : nested_template_response q->Prop :=
 match q as q return nested_template_response q->Prop with
 | nt_argument heads bound rec depth raw=>fun result=>forall Γ t,#|Γ|=depth->rec=nested_rec_flags Σ Γ->trans t=raw->
   All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads->
   nested_reduction_metadata Σ.1 t->forall p:comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ t,nested_cargument_fixfree (convSpec0 typing) Σ kn md declarations bound p->result=true
 | nt_constructor heads bound rec depth head u true raw=>fun result=>forall Γ t,#|Γ|=depth->rec=nested_rec_flags Σ Γ->trans t=raw->
   All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads->
   nested_reduction_metadata Σ.1 t->forall p:comparison_positive_container (convSpec0 typing) Σ kn md heads Γ head u t,nested_ccontainer_fixfree (convSpec0 typing) Σ kn md declarations bound p->result=true
 | nt_fresh candidate heads args sources=>fun selected=>nested_template_freshb declarations kn selected heads args sources=true
 | _=>fun _=>True end.
Let post:=nested_typed_exhaustive_acceptance_post.
Lemma nested_typed_executed_argument_call heads bound Γ t
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads)
 (valid:nested_reduction_metadata Σ.1 t)(positive:comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ t)(free:nested_cargument_fixfree (convSpec0 typing) Σ kn md declarations bound positive):
 nested_orec_post post(nested_template_call(nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans t))o_ret)(fun result=>result=true).
Proof.
 cbn[nested_template_call nested_orec_post]. split;[exact I|]. intros value checked.
 exact(checked Γ t eq_refl eq_refl eq_refl missing valid positive free).
Qed.
Lemma nested_typed_executed_container_call heads bound Γ head u t
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads)
 (valid:nested_reduction_metadata Σ.1 t)(positive:comparison_positive_container (convSpec0 typing) Σ kn md heads Γ head u t)(free:nested_ccontainer_fixfree (convSpec0 typing) Σ kn md declarations bound positive):
 nested_orec_post post(nested_template_call(nt_constructor heads bound (nested_rec_flags Σ Γ) #|Γ| head u true(trans t))o_ret)(fun result=>result=true).
Proof.
 cbn[nested_template_call nested_orec_post]. split;[exact I|]. intros value checked.
 exact(checked Γ t eq_refl eq_refl eq_refl missing valid positive free).
Qed.
Lemma nested_typed_executed_declared_head_inactive (heads:list nesting_head) ind (u:Instance.t) container body
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads)
 (declared:declared_inductive Σ ind container body) :
 existsb(fun h=>eqb h(ind,u)) heads=false.
Proof.
 destruct(existsb(fun h=>eqb h(ind,u)) heads) eqn:active; [|reflexivity].
 apply existsb_exists in active as [head [member same]]. apply eqb_eq in same. subst head.
 destruct(All_In _ _ _ member missing) as [absent].
 pose proof(declared_inductive_to_gen (P:=lift_typing typing)(wfΣ:=wfΣ) declared) as [found selected].
 unfold declared_minductive_gen in found. cbn in absent. congruence.
Qed.
Theorem nested_typed_exhaustive_execution_complete:funind worker(fun _=>True)post.
Proof.
 intros request ready. apply nested_orec_post_ind.
 destruct request as [heads bound rec depth raw|heads bound rec depth head u reduce raw|owner marker u nrec parameters raw|args parameters|candidate heads args sources].
 - assert(interpret:forall(incoming_heads:list nesting_head)Γ t,
     incoming_heads=heads->#|Γ|=depth->rec=nested_rec_flags Σ Γ->trans t=raw->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)incoming_heads->
     nested_reduction_metadata Σ.1 t->forall positive:comparison_positive_argument (convSpec0 typing) Σ kn md incoming_heads Γ t,nested_cargument_fixfree (convSpec0 typing) Σ kn md declarations bound positive->
     nested_orec_post post(worker(nt_argument heads bound rec depth raw))(fun result=>result=true)).
   { fix complete 10. intros incoming_heads Γ t heads_equal scoped flags erased missing valid_term positive fixfree. rw flags.
     rw -erased. destruct(nested_template_absent kn depth(trans t))eqn:present.
     { unfold worker;cbn[nested_typed_exhaustive_body];unfold nested_exhaustive_argument_body_with. rw present. reflexivity. }
     destruct positive as
      [heads0 Γ0 t0 free
      |heads0 Γ0 args ind body count free current
      |heads0 Γ0 na sA sB A B free positive
      |heads0 Γ0 na sort b A B T positive
      |heads0 Γ0 t0 reduct reduction positive
      |heads0 Γ0 ind u args member free
      |heads0 Γ0 ind u args container body nrec declared single indices index foreign parameters bounded arity absent closed captures positive
      |heads0 Γ0 s s' A positive
      |heads0 Γ0 upT ups upf positive].
     all:subst heads0. all:cbn[nested_cargument_fixfree]in fixfree.
     + rw -scoped(nested_absent_trans kn Γ0 t0 free)in present;discriminate.
     + cbn[trans]. apply nested_typed_exhaustive_argument_occurrence_post.
       * exact(proj1 current).
       * eapply direct_positive_occurrence_complete;eassumption.
       * rw -scoped. now apply nested_free_arguments.
     + cbn[nested_reduction_metadata]in valid_term. apply andb_and in valid_term as[valid_A valid_B].
       unfold worker;cbn[nested_typed_exhaustive_body];unfold nested_exhaustive_argument_body_with.
       rw present. cbn[trans]. rw -scoped(nested_absent_trans kn Γ0 A free).
       rw (nested_rec_flags_translated_extend Σ declarations translated Γ0 na sA A).
       eapply(nested_typed_executed_argument_call heads bound(vass na sA A::Γ0)B);eassumption.
     + unfold worker;cbn[nested_typed_exhaustive_body];unfold nested_exhaustive_argument_body_with.
       rw present. cbn[trans]. unfold TemplateSyntaxSharing.shared_subst1, TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -(trans_subst B[b]0) -scoped.
       eapply nested_typed_executed_argument_call;try eassumption.
       eapply nested_reduction_metadata_let;exact valid_term.
     + destruct fixfree as[gates bodyfree]. try clear present.
       pose proof(fun e v=>complete heads Γ0 reduct eq_refl scoped flags e missing v positive bodyfree) as base. clear complete.
       revert erased valid_term gates. revert t0 reduct reduction positive bodyfree base.
       fix walk 3. intros t0 reduct reduction positive bodyfree base erased valid_term gates.
       destruct reduction as[t0|t0 next reduct step tail].
       * rw erased -flags. exact(base erased valid_term).
       * cbn[nested_reduction_fixfree] in gates. destruct gates as[gate gates].
         destruct(nested_metadata_step_trans wfΣ translated _ _ _ step valid_term) as[same|reduced].
         -- rw -same. exact(walk next _ tail positive bodyfree base ltac:(now rw same) (nested_reduction_metadata_step wfΣ _ _ _ step valid_term) gates).
         -- eapply nested_typed_exhaustive_argument_step_post.
            ++ erewrite nested_inspection_reduct_ungated by exact gate. exact reduced.
            ++ rw -scoped. refine(nested_typed_executed_argument_call _ _ _ _ missing _(ltac:(eapply cpa_reduction;[exact tail|exact positive]))(conj gates bodyfree)).
               exact(nested_reduction_metadata_step wfΣ _ _ _ step valid_term).
     + assert(found:existsb(fun h=>eqb h(ind,u))heads=true).
       { apply existsb_exists. exists(ind,u). split;[exact member|apply eqb_refl]. }
       pose proof(nested_free_arguments kn Γ0 args free)as absent. rw scoped in absent.
       unfold worker;cbn[nested_typed_exhaustive_body];unfold nested_exhaustive_argument_body_with. rw present.
       cbn[trans]. destruct args;cbn[map Ast.mkApps AstUtils.decompose_app]in absent|-*;rw found absent;reflexivity.
     + destruct ind as[name idx]. cbn in index. subst idx.
       pose proof(nested_typed_executed_declared_head_inactive heads(mkInd name 0)u container body missing declared)as inactive.
       pose proof(nested_declared_body_sources_typed(wfΣ:=wfΣ)name container body declared)as source_types.
       rw -scoped in present|-*.
       eapply(nested_typed_declarative_exhaustive_open_post wfΣ kernel translated kn md post) with (Pc:=nested_cfixfree_container (convSpec0 typing) Σ kn md declarations (Some (nested_boundary declarations (mkInd name 0) u (map trans args))))(admits:=proj2(proj1 fixfree))(recorded:=proj1(proj1 fixfree));
         try eassumption.
       all: try(intros marker h1 h2 h3 h4 h5 h6;exact(nested_cfixfree_opening_pack (convSpec0 typing) Σ kn md declarations _ _ _ _ _ _ _ _(positive marker h1 h2 h3 h4 h5 h6)(proj2 fixfree marker h1 h2 h3 h4 h5 h6))).
       * intros;assumption.
       * intros selected fresh cd member abstracted abstraction field_positive.
         destruct(nested_selected_fresh_readback translated kn selected heads args _ fresh)
           as[[[selected_missing apart]distinct]actual_free].
         refine(nested_typed_executed_container_call _ _ _ _ _ _ _ _(projT1 field_positive)(projT2 field_positive)).
         -- constructor;assumption.
         -- apply nested_constructor_instance_reduction_metadata.
            ++ eapply (nested_comparison_abstraction_reduction_metadata (convSpec0 typing) (Σ:=(Σ.1,container.(ind_universes))));[exact wfΣ|exact abstraction|].
               destruct(All_In _ _ _ member source_types)as[[source_sort source_typed]].
               exact(nested_typed_reduction_metadata(Σ:=(Σ.1,container.(ind_universes)))wfΣ source_typed).
            ++ unfold nested_open_arguments. rw forallb_app !forallb_map. apply andb_and. split.
               ** apply All_forallb,All_firstn. eapply All_impl;[apply forallb_All; exact valid_term|].
                  intros t0 t0_ready. cbv beta. rewrite nested_reduction_metadata_lift. exact t0_ready.
               ** apply forallb_forall. intros t0 _. reflexivity.
     + rw erased -flags. exact(complete heads Γ0 A eq_refl scoped flags erased missing valid_term positive fixfree).
     + cbn[nested_reduction_metadata] in valid_term. move/andP: valid_term => [_ valid_term].
       rw erased -flags. exact(complete heads Γ0 upf eq_refl scoped flags erased missing valid_term positive fixfree).
   }
   change(nested_orec_post post(worker(nt_argument heads bound rec depth raw))
     (fun result=>forall Γ t,#|Γ|=depth->rec=nested_rec_flags Σ Γ->trans t=raw->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads->
     nested_reduction_metadata Σ.1 t->forall p:comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ t,nested_cargument_fixfree (convSpec0 typing) Σ kn md declarations bound p->result=true)).
   apply nested_orec_post_forall;intro Γ. apply nested_orec_post_forall;intro t.
   apply nested_orec_post_forall;intro scoped. apply nested_orec_post_forall;intro flags. apply nested_orec_post_forall;intro erased.
   apply nested_orec_post_forall;intro missing. apply nested_orec_post_forall;intro valid.
   apply nested_orec_post_forall;intro positive. apply nested_orec_post_forall;intro free.
   exact(interpret heads Γ t eq_refl scoped flags erased missing valid positive free).
 - destruct reduce;[|apply nested_orec_post_true].
   assert(interpret:forall(incoming_heads:list nesting_head)incoming_head incoming_u Γ t,
     incoming_heads=heads->incoming_head=head->incoming_u=u->#|Γ|=depth->rec=nested_rec_flags Σ Γ->trans t=raw->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)incoming_heads->
     nested_reduction_metadata Σ.1 t->forall positive:comparison_positive_container (convSpec0 typing) Σ kn md incoming_heads Γ incoming_head incoming_u t,nested_ccontainer_fixfree (convSpec0 typing) Σ kn md declarations bound positive->
     nested_orec_post post(worker(nt_constructor heads bound rec depth head u true raw))(fun result=>result=true)).
   { fix complete 14. intros incoming_heads incoming_head incoming_u Γ t
       heads_equal head_equal instance_equal scoped flags erased missing valid_term positive fixfree. rw flags. rw -erased.
     destruct positive as
      [heads0 Γ0 marker u0 args free
      |heads0 Γ0 marker u0 na sA sB A B positiveA positiveB
      |heads0 Γ0 marker u0 na sort b A B T positive
      |heads0 Γ0 marker u0 t0 reduct reduction positive].
     all:subst heads0 marker u0. all:cbn[nested_ccontainer_fixfree]in fixfree.
     + pose proof(nested_free_arguments kn Γ0 args free)as absent. rw scoped in absent.
       unfold worker;cbn[nested_typed_exhaustive_body];unfold nested_template_constructor_body.
       cbn[trans]. destruct args;cbn[map Ast.mkApps AstUtils.decompose_app]in absent|-*;rw !eqb_refl absent;reflexivity.
     + destruct fixfree as[freeA freeB]. cbn[nested_reduction_metadata]in valid_term. apply andb_and in valid_term as[valid_A valid_B].
       unfold worker;cbn[nested_typed_exhaustive_body nested_template_constructor_body trans]. rw -scoped.
       change(nested_orec_post post(orec_bind(nested_template_call(nt_argument heads bound (nested_rec_flags Σ Γ0) #|Γ0|(trans A))o_ret)
        (fun accepted=>if accepted then nested_template_call(nt_constructor heads bound (nested_template_binder_flag declarations (nested_rec_flags Σ Γ0) (trans A) :: nested_rec_flags Σ Γ0)(S #|Γ0|)head u true(trans B))o_ret else o_ret false))(fun result=>result=true)).
       eapply nested_orec_post_bind.
       * eapply nested_typed_executed_argument_call;eassumption.
       * intros accepted ->. rw (nested_rec_flags_translated_extend Σ declarations translated Γ0 na sA A). eapply(nested_typed_executed_container_call heads bound(vass na sA A::Γ0)head u B);eassumption.
     + unfold worker;cbn[nested_typed_exhaustive_body nested_template_constructor_body trans].
       unfold TemplateSyntaxSharing.shared_subst1, TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -(trans_subst B[b]0) -scoped. eapply nested_typed_executed_container_call;try eassumption.
       eapply nested_reduction_metadata_let;exact valid_term.
     + destruct fixfree as[gates bodyfree]. try clear present.
       pose proof(fun e v=>complete heads head u Γ0 reduct eq_refl eq_refl eq_refl scoped flags e missing v positive bodyfree) as base. clear complete.
       revert erased valid_term gates. revert t0 reduct reduction positive bodyfree base.
       fix walk 3. intros t0 reduct reduction positive bodyfree base erased valid_term gates.
       destruct reduction as[t0|t0 next reduct step tail].
       * rw erased -flags. exact(base erased valid_term).
       * cbn[nested_reduction_fixfree] in gates. destruct gates as[gate gates].
         destruct(nested_metadata_step_trans wfΣ translated _ _ _ step valid_term) as[same|reduced].
         -- rw -same. exact(walk next _ tail positive bodyfree base ltac:(now rw same) (nested_reduction_metadata_step wfΣ _ _ _ step valid_term) gates).
         -- eapply nested_typed_exhaustive_container_step_post.
            ++ erewrite nested_inspection_reduct_ungated by exact gate. exact reduced.
            ++ rw -scoped. refine(nested_typed_executed_container_call _ _ _ _ _ _ missing _(ltac:(eapply cpc_reduction;[exact tail|exact positive]))(conj gates bodyfree)).
               exact(nested_reduction_metadata_step wfΣ _ _ _ step valid_term).
   }
   change(nested_orec_post post(worker(nt_constructor heads bound rec depth head u true raw))
     (fun result=>forall Γ t,#|Γ|=depth->rec=nested_rec_flags Σ Γ->trans t=raw->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads->
     nested_reduction_metadata Σ.1 t->forall p:comparison_positive_container (convSpec0 typing) Σ kn md heads Γ head u t,nested_ccontainer_fixfree (convSpec0 typing) Σ kn md declarations bound p->result=true)).
   apply nested_orec_post_forall;intro Γ. apply nested_orec_post_forall;intro t.
   apply nested_orec_post_forall;intro scoped. apply nested_orec_post_forall;intro flags. apply nested_orec_post_forall;intro erased.
   apply nested_orec_post_forall;intro missing. apply nested_orec_post_forall;intro valid.
   apply nested_orec_post_forall;intro positive. apply nested_orec_post_forall;intro free.
   exact(interpret heads head u Γ t eq_refl eq_refl eq_refl scoped flags erased missing valid positive free).
 - apply nested_orec_post_true.
 - apply nested_orec_post_true.
 - unfold worker. cbn[nested_typed_exhaustive_body]. unfold nested_template_fresh_body.
   destruct(nested_template_freshb declarations kn candidate heads args sources)eqn:fresh;
     cbn[nested_orec_post post].
   + exact fresh.
   + split;[exact I|]. intros selected checked. exact checked.
Qed.
Theorem nested_typed_executed_argument_complete heads bound Γ t result
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads)
 (valid:nested_reduction_metadata Σ.1 t)
 (positive:comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ t)(free:nested_cargument_fixfree (convSpec0 typing) Σ kn md declarations bound positive)
 (execution:graph worker(nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans t))result):result=true.
Proof.
 exact(funind_graph worker(fun _=>True)post _ result nested_typed_exhaustive_execution_complete I execution
   Γ t eq_refl eq_refl eq_refl missing valid positive free).
Qed.
Theorem nested_typed_executed_container_complete heads bound Γ head u t result
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads)
 (valid:nested_reduction_metadata Σ.1 t)
 (positive:comparison_positive_container (convSpec0 typing) Σ kn md heads Γ head u t)(free:nested_ccontainer_fixfree (convSpec0 typing) Σ kn md declarations bound positive)
 (execution:graph worker(nt_constructor heads bound (nested_rec_flags Σ Γ) #|Γ| head u true(trans t))result):result=true.
Proof.
 exact(funind_graph worker(fun _=>True)post _ result nested_typed_exhaustive_execution_complete I execution
   Γ t eq_refl eq_refl eq_refl missing valid positive free).
Qed.

Theorem nested_typed_executed_constructor_complete i Γ t
 (positive:comparison_positive_constructor (convSpec0 typing) Σ kn md i Γ t):nested_couter_fixfree (convSpec0 typing) Σ kn md declarations positive->forall result,
 nested_reduction_metadata Σ.1 t->
 graph worker(nt_constructor [] None (nested_rec_flags Σ Γ) #|Γ|(mkInd kn i)(abstract_ind_instance md)false(trans t))result->result=true.
Proof.
 induction positive as[Γ args free|Γ na sA sB A B domain codomain ih|Γ na s b A B T positive ih];
 intros freeO result valid execution;apply orec_graph_returns in execution;cbn[nested_couter_fixfree]in freeO.
 - pose proof(nested_free_arguments kn Γ args free)as absent.
   cbn[worker nested_typed_exhaustive_body trans]in execution. unfold nested_template_constructor_body in execution.
   destruct args;cbn[map Ast.mkApps AstUtils.decompose_app]in absent,execution;
   rw !eqb_refl absent in execution;
   apply orec_returns_ret_inv in execution;now symmetry.
 - cbn[nested_reduction_metadata]in valid. apply andb_and in valid as[valid_A valid_B].
   cbn[worker nested_typed_exhaustive_body nested_template_constructor_body trans nested_template_call]in execution.
   apply orec_returns_call_inv in execution as[accepted[first rest]].
   destruct freeO as[freeA freeB]. pose proof(nested_typed_executed_argument_complete [] None Γ A accepted All_nil valid_A domain freeA first)as same.
   subst accepted. apply orec_returns_call_inv in rest as[body[checked returned]].
   apply orec_returns_ret_inv in returned. subst body.
   rw (nested_rec_flags_translated_extend Σ declarations translated Γ na sA A) in checked. now apply(ih freeB).
 - cbn[worker nested_typed_exhaustive_body nested_template_constructor_body trans nested_template_call]in execution.
   apply orec_returns_call_inv in execution as[accepted[checked returned]].
   apply orec_returns_ret_inv in returned. subst accepted.
   unfold TemplateSyntaxSharing.shared_subst1, TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal in checked.
   rw -(trans_subst B[b]0)in checked. apply(ih freeO);[|exact checked].
   eapply nested_reduction_metadata_let;exact valid.
Qed.

Context(wfAr:wf(arities_env Σ kn md))(fresh:lookup_env Σ kn=None).
Theorem nested_typed_executed_constructors_complete rawmd i rawconstructors constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2(nested_typed_constructor_input(Σ:=Σ)kn md i)rawconstructors constructors):
 forall result,All(fun cd=>nested_cfixfree_constructor (convSpec0 typing) Σ kn md declarations i [] cd.(cstr_type))constructors->
 nested_typed_exhaustive_check_constructors declarations (nested_positivity_environment_of Σ.1) kn rawmd(map ind_realargs md.(ind_bodies))i rawconstructors ↦ result->result=true.
Proof.
 induction inputs as[|raw cd raws cds[[typed encoded]shape]inputs ih];intros result positive execution.
 - destruct execution as[domain returned]. now symmetry;apply(returned domain).
 - destruct(nested_all_uncons positive)as[first_positive rest_positive].
   apply nested_partial_bind_inv in execution as[first[first_execution rest_execution]].
   assert(first=true).
   { cbn in first_execution. rw instance bodycount -encoded in first_execution.
     destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
       (abstract_ind_instance md)cd)as[args[indices erased]]. rw erased in first_execution.
     unfold template_nested_typed_exhaustive_constructor,template_nested_typed_exhaustive in first_execution.
     pose proof(proj2(computational_pfix_graph_iff worker
       (nt_constructor [] None [] 0(mkInd kn i)(abstract_ind_instance md)false(trans cd.(cstr_type)))first)
       first_execution)as first_graph.
     eapply nested_typed_executed_constructor_complete;[exact(projT2 first_positive)| |exact first_graph].
     destruct typed as[source_sort source_typed].
     exact(nested_typed_arities_reduction_metadata kn md _ _ _ wfAr fresh source_typed). }
   subst first. exact(ih _ rest_positive rest_execution).
Qed.
Theorem nested_typed_executed_bodies_complete rawmd start rawbodies bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))start rawbodies bodies):
 forall result,Alli(fun i body=>All(fun cd=>nested_cfixfree_constructor (convSpec0 typing) Σ kn md declarations i [] cd.(cstr_type))
   body.(ind_ctors))start bodies->
 nested_typed_exhaustive_check_bodies declarations (nested_positivity_environment_of Σ.1) kn rawmd(map ind_realargs md.(ind_bodies))start rawbodies ↦ result->result=true.
Proof.
 induction inputs as[|start raw body raws bodies head inputs ih];intros result positive execution.
 - destruct execution as[domain returned]. now symmetry;apply(returned domain).
 - dependent destruction positive.
   apply nested_partial_bind_inv in execution as[first[first_execution rest_execution]].
   assert(first=true)by(eapply nested_typed_executed_constructors_complete;eassumption).
   subst first. eapply ih;eassumption.
Qed.
Theorem nested_typed_executed_block_complete rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))0 rawmd.(Ast.Env.ind_bodies)md.(ind_bodies))
 result(positive:Alli(fun i body=>All(fun cd=>nested_cfixfree_constructor (convSpec0 typing) Σ kn md declarations i [] cd.(cstr_type))
   body.(ind_ctors))0 md.(ind_bodies))
 (execution:template_nested_typed_positive_block declarations (nested_positivity_environment_of Σ.1) kn rawmd ↦ result):result=true.
Proof.
 unfold template_nested_typed_positive_block in execution. rw arities in execution.
 eapply nested_typed_executed_bodies_complete;eassumption.
Qed.
Theorem nested_typed_executed_block_iff rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))0 rawmd.(Ast.Env.ind_bodies)md.(ind_bodies))
 result(execution:template_nested_typed_positive_block declarations (nested_positivity_environment_of Σ.1) kn rawmd ↦ result):
 (result=true -> ∥Alli(fun i body=>All(fun cd=>comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors))0 md.(ind_bodies)∥) /\
 (∥Alli(fun i body=>All(fun cd=>nested_cfixfree_constructor (convSpec0 typing) Σ kn md declarations i [] cd.(cstr_type))
   body.(ind_ctors))0 md.(ind_bodies)∥ -> result=true).
Proof.
 split.
 - intro accepted. subst result.
   exact(template_nested_typed_block_sound wfΣ kernel kn md wfAr fresh declarations translated rawmd
     instance bodycount arities inputs execution).
 - intros[positive]. eapply nested_typed_executed_block_complete;eassumption.
Qed.
End Completeness.
