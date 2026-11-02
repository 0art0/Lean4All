(* Distributed under the terms of the MIT license. *)
(** Logical links of an executable nested positivity check.

    The nested kernel takes its positivity check as a parameter, as it takes
    the guard. Soundness links acceptance to the ambient positivity criterion, on the
    typed canonical inputs the kernel has already formed. Completeness is
    relative to a side condition on the constructors: a check need not accept
    every positive constructor. The production instance is sound, and complete
    on fixpoint-free derivations with decreasing openings. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedInductiveCheck TemplateDirectKernelEnvironment
 TemplateNestedPositivity TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityTypedCorrectness TemplateNestedPositivityTypedExecutionCompleteness
 TemplateNestedPositivityFixfree TemplateConversionFoundations.
From Partial Require Import Util Partial.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** A side condition on a constructor type of a block, read in the completed
    prefix environment and its template translation. *)
Definition nested_positivity_condition {cf:checker_flags} :=
 global_env_ext -> Ast.Env.global_declarations -> kername -> mutual_inductive_body -> nat -> term -> Type.

Definition nested_block_condition {cf:checker_flags} (condition:nested_positivity_condition) Σ kn md declarations :=
 forall i body, nth_error md.(ind_bodies) i = Some body ->
  All (fun cd => condition Σ declarations kn md i cd.(cstr_type)) body.(ind_ctors).

Section Links.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} (positivity:nested_positivity_check).

Definition nested_positivity_sound : Prop :=
 forall (Σ:global_env_ext) (wfΣ:wf Σ) (hretroW:RetroknowledgeWellformed Σ) (kernel:direct_kernel_assumptions)
  kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None) declarations
  (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
  rawmd i raws cds
  (instance:nested_template_instance rawmd=abstract_ind_instance md)
  (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
  (inputs:All2 (nested_typed_constructor_input (Σ:=Σ) kn md i) raws cds),
  positivity declarations (nested_positivity_environment_of Σ.1) kn rawmd (map ind_realargs md.(ind_bodies)) i raws ↦ true ->
  ∥ All (fun cd=>positive_constructor Σ kn md i cd.(cstr_type)) cds ∥.

Definition nested_positivity_complete (condition:nested_positivity_condition) : Prop :=
 forall (Σ:global_env_ext) (wfΣ:wf Σ) (hretroW:RetroknowledgeWellformed Σ) (kernel:direct_kernel_assumptions)
  kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None) declarations
  (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
  rawmd i raws cds
  (instance:nested_template_instance rawmd=abstract_ind_instance md)
  (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
  (inputs:All2 (nested_typed_constructor_input (Σ:=Σ) kn md i) raws cds) result,
  All (fun cd=>condition Σ declarations kn md i cd.(cstr_type)) cds ->
  positivity declarations (nested_positivity_environment_of Σ.1) kn rawmd (map ind_realargs md.(ind_bodies)) i raws ↦ result ->
  result=true.
End Links.

(** The completeness condition of the production instance. *)
Definition nested_fixfree_condition {cf:checker_flags} {gc:GuardChecker} : nested_positivity_condition :=
 fun Σ declarations kn md i t => nested_cfixfree_constructor (cumulSpec0 typing) Σ kn md declarations i [] t.

Lemma nested_block_fixfree_condition {cf:checker_flags} {gc:GuardChecker} Σ kn md declarations :
 nested_block_fixfree (cumulSpec0 typing) Σ kn md declarations ->
 nested_block_condition nested_fixfree_condition Σ kn md declarations.
Proof. exact (fun fixfree => fixfree). Qed.

Theorem template_nested_positivity_sound {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} :
 nested_positivity_sound template_nested_positivity_check.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated rawmd i raws cds instance bodycount inputs.
 exact (template_nested_typed_constructors_sound wfΣ kernel kn md wfAr fresh declarations translated
   rawmd i raws cds instance bodycount inputs).
Qed.

(** The production check certifies every criterion accepting the production
    one: the exhaustive checker's soundness is generic in the ambient
    criterion, and [accepts] transports its conclusion. *)
Theorem template_nested_positivity_accepting_sound {cf:checker_flags} {gc:GuardChecker}
 {pc:PositivityCriterion} {pst:PositivityStable} {gcc:GuardCheckerCorrect}
 (accepts:accepts_production_positivity pc) :
 nested_positivity_sound template_nested_positivity_check.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated rawmd i raws cds instance bodycount inputs execution.
 destruct (template_nested_typed_constructors_sound wfΣ kernel kn md wfAr fresh declarations translated
   rawmd i raws cds instance bodycount inputs execution) as [positive].
 apply sq. eapply All_impl;[exact positive|]. intros cd h. exact (accepts _ _ _ _ _ h).
Qed.

Theorem template_nested_positivity_complete {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} :
 nested_positivity_complete template_nested_positivity_check nested_fixfree_condition.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated rawmd i raws cds instance bodycount inputs.
 exact (nested_typed_executed_constructors_complete wfΣ kernel translated kn md wfAr fresh
   rawmd i raws cds instance bodycount inputs).
Qed.
