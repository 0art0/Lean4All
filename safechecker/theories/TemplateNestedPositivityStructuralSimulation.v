(* Distributed under the terms of the MIT license. *)
(** Exact forward simulation for symbolic positivity steps whose existing
    reduction guard passes. No typing judgment is required for the source.
    Combined with saturated readback, this characterizes guarded execution;
    it does not assert that the guard passes on every symbolic term. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
 PCUICPositivityReduction PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectPositivity
 TemplateDirectPositivityReduction TemplateDirectPositivityReflection PCUICPositivityReduce
 TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityReductionReflection
 TemplateNestedPositivityReductionSimulation TemplateNestedPositivityCaseReadback
 TemplateNestedPositivityInstantiation PCUICNestedPositivitySaturation.
From Stdlib Require Import ssreflect ssrbool Lia.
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
Qed.
Lemma positivity_drop_erasure Σ Γ t u (step:positivity_step Σ Γ t u) :
 positivity_drop step=true -> trans u=trans t.
Proof.
 induction step; cbn[positivity_drop]; intro drop; try discriminate drop.
 - rw !trans_mkApps !map_app. cbn. rw (IHstep drop). destruct a; reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - rw !trans_mkApps !map_app. cbn. destruct a; cbn in e2 |- *. rw e2. reflexivity.
 - cbn[trans]. rw (IHstep drop). reflexivity.
 - cbn[trans]. rw (IHstep drop). reflexivity.
 - cbn[trans]. rw (IHstep drop). reflexivity.
Qed.
Lemma nested_step_erased_app_shape Σ Γ f f' (step:positivity_step Σ Γ f f') :
 match trans f with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _=>True end.
Proof.
 pose proof(direct_positivity_trans_nonempty f) as nonempty.
 destruct f; cbn[trans] in *; try exact I;
   try(exfalso;eapply lambda_no_step;exact step).
 - exfalso. exact (@step_shape _ _ _ _ step).
 - match goal with |- context [PCUICToTemplate.T.mkApps (trans ?g) _] => destruct (trans g) end;
   cbn in *; try exact I.
   all: match goal with |- context [(?l ++ _)%list] => destruct l; exact I end.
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
 - eapply (direct_positivity_step_app _ _ _ _ _ _ _ _ _ _ _ e step real). apply (IHstep real).
   cbn[trans] in guard. rw nested_reduction_guard_app in guard.
   + rw (direct_positivity_fix_head_trans f (positivity_step_unlifted step real)). exact e.
   + exact(nested_step_erased_app_shape _ _ _ _ step).
   + exact guard.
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
Qed.
Corollary nested_guarded_structural_step_trans Γ t u (step:positivity_step Σ Γ t u)
 (real:positivity_drop step=false) (guard:nested_template_reduction_guard declarations(trans t)=true) :
 nested_template_reduct declarations(trans t)=Some(trans u).
Proof.
 unfold nested_template_reduct. rw guard.
 exact(nested_structural_step_trans _ _ _ step real guard).
Qed.

End Simulation.
