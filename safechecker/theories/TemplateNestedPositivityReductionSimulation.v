(* Distributed under the terms of the MIT license. *)
(** The structural reduction guard preserves reductions of typed inputs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICPositivityReduction PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICCases
 PCUICEquality PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICBranchInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
 PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectPositivity
 TemplateDirectPositivityReduction TemplateDirectPositivityReflection PCUICPositivityTypedReduction PCUICPositivityReduce
 TemplateNestedPositivityReduction TemplateNestedPositivityReductionReflection
 PCUICNestedPositivitySaturation TemplateNestedPositivityInstantiation.
From Stdlib Require Import ssreflect ssrbool Lia.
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
 (wfΣ:wf Σ) (hInj:Property1 Σ) (hNorm:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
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
 unfold TemplateNestedPositivity.nested_template_instance in raw_instance.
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
   pose proof(direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ argument) as reduced.
   pose proof(direct_positivity_reduct_nonvalue _ _ _ reduced) as nonvalue.
   rw (nested_reduction_guard_fix_trans _ _ _ _ _ _ e e0) selected.
   destruct(AstUtils.decompose_app(trans a.(aa_arg))) as [head actual] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(IHstep _ argument).
 - exfalso. exact (typed_up_product wfΣ hInj hNorm (annotated_app_head typed)).
 - exfalso. destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md [id [d [hp [hc rest]]]]]].
   exact (typed_up_inductive wfΣ hInj hNorm hc).
 - exfalso. destruct (annotated_projection_inversion typed)
     as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
   exact (typed_up_inductive wfΣ hInj hNorm scrutinee).
 - exfalso. pose proof (positivity_step_typed_real wfΣ hInj hNorm _ _ _
     (pos_up_fix_arg Σ Γ mfix idx pre a suffix s s' x narg fn e e0 e1 e2) _ typed) as real.
   discriminate real.
 - cbn[trans]. rw nested_reduction_guard_app.
   + rw (direct_positivity_fix_head_trans f).
     all: first [assumption
       |apply (positivity_step_unlifted step);
        exact (positivity_step_typed_real wfΣ hInj hNorm _ _ _ step _ (annotated_app_head typed))
].
   + pose proof(direct_positivity_trans_nonempty f) as nonempty.
     destruct f; cbn[trans] in *; try exact I;
       try (exfalso; eapply lambda_no_step; exact step);
       try (exfalso; exact (@step_shape Σ Γ _ _ step)).
     all: first [destruct prim as [tag value]; destruct value; exact I
       |destruct args; exact I
       |match goal with |- context [match trans ?g with _ => _ end] =>
          destruct (trans g); cbn in *; try exact I; destruct args; exact I end
       |match goal with |- context [PCUICToTemplate.T.mkApps (trans ?g) _] =>
          destruct (trans g); cbn; try exact I; destruct args; exact I end].
   + exact(IHstep _ (annotated_app_head typed)).
 - destruct(ComputationalSoundness.annotated_case_parts typed)
     as [ps [md [body [declared [returned [scrutinee [side branches]]]]]]].
   pose proof(direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ scrutinee) as reduced.
   pose proof(direct_positivity_reduct_nonvalue _ _ _ reduced) as nonvalue.
   cbn[trans nested_template_reduction_guard].
   destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:parts.
   cbn[fst] in nonvalue. destruct head; try contradiction; exact(IHstep _ scrutinee).
 - destruct(annotated_projection_inversion typed)
     as [md [body [cd [pd [declared [consistent [scrutinee rest]]]]]]].
   pose proof(direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ scrutinee) as reduced.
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
 exact(direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ typed).
Qed.
(** On typed input, the guarded and ordinary reducers agree even when no
    step is available. Symbolic fields use the separate reflection theorem. *)
Theorem nested_typed_reduct_agrees Γ t T (typed:typing Σ Γ t T) :
 nested_template_reduct declarations (trans t)=direct_positivity_reduct declarations (trans t).
Proof.
 assert(core_typed:∑ U, typing Σ Γ (source_surface_core t) U).
 { destruct t; try (exists T; exact typed).
   destruct (source_surface_core_sorted typed) as [s0 sorted]. exists (tSort s0). exact sorted. }
 destruct core_typed as [U core_typed].
 rw -(template_trans_source_surface_core t).
 destruct(direct_positivity_reduct declarations (trans (source_surface_core t))) as [raw|] eqn:selected.
 - destruct(direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ core_typed
     (typed_root_unlifted wfΣ hInj hNorm core_typed (source_surface_core_not_lift t)) selected)
     as [[next [step erased]]].
   rw (nested_positivity_step_trans _ _ _ step _ core_typed) erased. reflexivity.
 - unfold nested_template_reduct. rw selected.
   now destruct nested_template_reduction_guard.
Qed.
End Simulation.
