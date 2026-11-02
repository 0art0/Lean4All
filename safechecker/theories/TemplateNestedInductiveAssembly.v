From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedExhaustive.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Nested positivity feeds the existing constructor sort/projection checks and
    declaration assembly. Accepted execution is sound independently of a global
    termination argument for nested inspection. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateStagedEnvironment
 TemplateNestedInductiveCheck TemplateDirectInductiveCheck TemplateDirectInductiveAssembly TemplateDirectBlockConstructors
 TemplateDirectBlockPositivity TemplateDirectConstructorCheck TemplateDirectInductiveSorts
 TemplateDirectProjectionFields TemplateNestedPositivity TemplateNestedPositivityEvidence
 TemplateNestedPositivityExhaustiveEvidence TemplateNestedPositivityRawSoundness TemplateIndCheck PCUICTelescopeType.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelEnvironment TemplateNestedInductiveCheck TemplateNestedPositivityLinks TemplateNestedPositivityEvidence.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.


Section Assembly.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 (Σ:global_env_ext) (wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 (ds:template_staged_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some(staged_completed_view ds))
 (formed:on_inductive (lift_typing typing) Σ kn (arities_decl md))
 (positivity:nested_positivity_check) (psound:nested_positivity_sound positivity).
Theorem nested_finish_constructor_checks_sound rawmd i body raw datas checked
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raw.(Ast.Env.ind_ctors) datas)
 (execution:nested_finish_constructor_checks positivity ds (nested_positivity_environment_of Σ.1) Σ kn (trans_mutual_signature md) rawmd i
   (trans_inductive_signature body) raw datas ↦ Some checked) :
 ∥ ∑ completed,
   direct_same_signature body completed *
   on_ind_body (lift_typing typing) Σ kn md i completed *
   (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed=Some checked) *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md))
     raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥.
Proof.
 unfold nested_finish_constructor_checks in execution.
 rw (direct_arities_signature_counts Σ kn md formed) in execution.
 apply nested_partial_bind_inv in execution as [positive [accepted finish]].
 unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finish.
 cbv beta iota zeta delta [TemplateDirectInductiveCheck.ninds TemplateDirectInductiveCheck.params
   TemplateDirectInductiveCheck.u trans_mutual_signature trans_inductive_signature signature_bodies signature_params
   signature_universes signature_finite signature_npars signature_sort signature_indices] in finish.
 rw ?length_map ?trans_local_length in finish. fold(abstract_ind_instance md) in finish.
 destruct positive; [|destruct finish as [domain impossible]; discriminate(impossible domain)].
 cbn [andb] in finish.
 fold (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ) in finish.
 destruct (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ
   (Some raw.(Ast.Env.ind_kelim)) datas md.(ind_finite) body.(ind_sort)) eqn:sorts.
 2:{ destruct finish as [domain impossible]; discriminate(impossible domain). }
 cbn [andb] in finish.
 destruct (direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
   (trans_local md.(ind_params)) (trans_local body.(ind_indices)) (Some raw.(Ast.Env.ind_kelim))
   md.(ind_finite) datas raw.(Ast.Env.ind_projs)) eqn:projections.
 2:{ destruct finish as [domain impossible]; discriminate(impossible domain). }
 destruct finish as [domain finished]. specialize(finished domain). cbn in finished.
 injection finished as same. subst checked.
 destruct(template_nested_checked_constructors_sound wfΣ kernel kn md wfAr fresh
   (staged_completed_view ds) translated positivity psound rawmd i body _ datas instance bodycount
   (ind_relevance_compat bodyValid) evidence accepted) as [[cds [[constructors encoded] readback]]].
 eapply direct_finished_body_correct; eassumption.
Qed.
End Assembly.
