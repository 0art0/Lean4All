From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedExhaustive.
(* Distributed under the terms of the MIT license. *)
(** Accepted constructor typing and nested positivity assemble checked bodies. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICUnivSubst PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedInductiveAssembly TemplateNestedInductiveCheck
 TemplateDirectInductiveAssembly TemplateDirectInductiveCheck TemplateStagedEnvironment
 TemplateDirectConversionModel TemplateDirectBlockConstructors TemplateStagedBlockConstructors
 TemplateDirectCheck TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers
 TemplateDirectArityCheck TemplateIndCheck TemplateConversionEnvironmentModel TemplateConversionTwoContexts
 TemplateNestedPositivityRawSoundness TemplateDirectInductiveMetadata.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelEnvironment TemplateNestedPositivityLinks.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Lemma nested_direct_bind_some_inv {A B} (p:partial(option A)) (k:A->partial(option B)) result :
 direct_bind p k ↦ Some result -> exists x,p ↦ Some x /\ k x ↦ Some result.
Proof.
 intro execution. unfold direct_bind in execution.
 apply nested_partial_bind_inv in execution as [[x|] [first rest]].
 - exists x. now split.
 - destruct rest as [domain impossible]. discriminate(impossible domain).
Qed.

Section Body.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md
 (wfΣ:wf Σ) (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 (kernel:direct_kernel_assumptions)
 (hInj:Property1(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (completed:trans_global_decls Σ.1.(declarations)=Some(staged_completed_view ds))
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard)
 (formed:on_inductive (lift_typing typing) Σ kn (arities_decl md))
 (positivity:nested_positivity_check) (psound:nested_positivity_sound positivity).
Theorem nested_inductive_body_sound rawmd i body raw checked
 (instance:TemplateNestedPositivity.nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (declared:declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body))
 (consistent:consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md))
 (params_identity:md.(ind_params)@[abstract_ind_instance md]=md.(ind_params))
 (indices_identity:body.(ind_indices)@[abstract_ind_instance md]=body.(ind_indices))
 (sort_identity:body.(ind_sort)@[abstract_ind_instance md]=body.(ind_sort))
 (wfparams:wf_local (arities_env Σ kn md) md.(ind_params))
 (wfindices:wf_local (arities_env Σ kn md) (md.(ind_params),,,body.(ind_indices)))
 (execution:nested_inductive_body positivity ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) rawmd i (trans_inductive_signature body) raw ↦ Some checked) :
 ∥ ∑ source,
   direct_same_signature body source * on_ind_body (lift_typing typing) Σ kn md i source *
   (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) source=Some checked) *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md))
     raw.(Ast.Env.ind_ctors) source.(ind_ctors) ∥.
Proof.
 unfold nested_inductive_body in execution.
 apply nested_direct_bind_some_inv in execution as [datas [typed finished]].
 cbv beta iota zeta delta [trans_mutual_signature trans_inductive_signature signature_bodies signature_params
   signature_universes signature_indices] in typed.
 rw length_map in typed.
 pose proof(contract:=staged_direct_environment_contract wfAr ds translated).
 destruct(direct_block_constructors_correct wfAr hInj hNorm hComparison contract
   (staged_direct_conversion_contract wfAr hInj (comparison_neutral_injectivity hComparison) hNorm hComparison ds translated)
   valid_sort (direct_instanceb (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md))
   sorts (direct_instanceb_spec _ _) guard guarded kn #|md.(ind_bodies)| i (abstract_ind_instance md)
   md.(ind_params) body.(ind_indices) (arities_decl md) (arities_body body) raw.(Ast.Env.ind_ctors)
   declared consistent params_identity indices_identity wfparams wfindices) as [result [computed sound]].
 unfold staged_block_constructors, staged_prepared_block_constructors in typed.
 rw (staged_quot_names_translated _ _ translated) in typed.
 pose proof(direct_hasdef_unique _ _ _ computed typed) as result_eq. subst result.
 destruct sound as [evidence]. cbn in evidence. rw sort_identity in evidence.
 eapply nested_finish_constructor_checks_sound; eassumption.
Qed.
End Body.

Section Bodies.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md
 (wfΣ:wf Σ) (wfAr:wf(arities_env Σ kn md)) (own:md.(ind_universes)=Σ.2) (fresh:lookup_env Σ kn=None)
 (kernel:direct_kernel_assumptions)
 (hInj:Property1(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (completed:trans_global_decls Σ.1.(declarations)=Some(staged_completed_view ds))
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard)
 (positivity:nested_positivity_check) (psound:nested_positivity_sound positivity).
Theorem nested_inductive_bodies_sound rawmd i bodies raws checked
 (instance:TemplateNestedPositivity.nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (selected:Alli (fun j body=>nth_error md.(ind_bodies) j=Some body) i bodies)
 (execution:nested_inductive_bodies positivity ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) rawmd i (map trans_inductive_signature bodies) raws ↦ Some checked) :
 ∥ ∑ sources,
   All2 direct_same_signature bodies sources *
   Alli (on_ind_body (lift_typing typing) Σ kn md) i sources *
   All2 (fun source raw=>trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
     (abstract_ind_instance md) source=Some raw) sources checked *
   All2 (fun raw source=>All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
     (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) source.(ind_ctors)) raws sources ∥.
Proof.
 induction selected as [i|i body bodies found selected ih] in raws,checked,execution |- *;
   destruct raws as [|raw raws]; cbn [map nested_inductive_bodies] in execution.
 - destruct execution as [domain finished]. specialize(finished domain). cbn in finished.
   injection finished as <-. apply sq. exists []; repeat split; constructor.
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - apply nested_direct_bind_some_inv in execution as [head [executed remaining]].
   apply nested_direct_bind_some_inv in remaining as [tail [executed_tail returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished.
   injection finished as <-.
   destruct(direct_pending_metadata Σ kn md wfΣ wfAr own i body found)
     as [[valid declared consistent parameters indices sort wfparams wfindices]].
   destruct(nested_inductive_body_sound Σ kn md wfΣ wfAr fresh kernel hInj hNorm hComparison
     ds translated completed valid_sort sorts guard guarded (direct_arities_formation Σ kn md own wfAr) positivity psound
     rawmd i body raw head instance bodycount valid declared consistent parameters indices sort wfparams wfindices executed)
     as [[source [[[same formed] erased] readback]]].
   destruct(ih raws tail executed_tail) as [[sources [[[same_tail formed_tail] erased_tail] readback_tail]]].
   apply sq. exists(source::sources). repeat split; constructor; assumption.
Qed.
End Bodies.
