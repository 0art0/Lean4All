(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedInductiveCheck *)

(** Mutual-inductive checking with container-nested positivity. Type, sort,
    universe and projection checks are shared with the direct checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes UniversesDec.
From MetaRocq.SafeChecker Require Import TemplateDirectInductive TemplateStaged
  TemplateDirectConstructorCheck TemplateNestedPositivityChecker
  TemplateDirectDeclarationCheck TemplateDirectConversionModel TemplateDirectCheck
  TemplateDirectArityCheck TemplateDirectEnvCheck TemplateNestedPositivityTypedChecker.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateVariance.
From Partial Require Import Util Partial PFix.
From MetaRocq.PCUIC Require PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.Common Require config.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateDirectInductiveCorrectness TemplateNestedPositivitySoundness TemplateNestedPositivityCompleteness TemplateConversionFoundations.

(** The executable positivity check the nested kernel is parameterised by, as
    it is by the guard. It decides the constructors of one body of a block,
    given the completed prefix declarations, the staged signature of the block
    and the real argument counts of the block's bodies. Its logical links are hypotheses of the correctness
    theorems, not part of the executable interface. *)
Definition nested_positivity_check :=
 Ast.Env.global_declarations -> nested_positivity_environment -> kername -> template_mutual_signature ->
 Ast.Env.mutual_inductive_body -> list nat -> nat -> list Ast.Env.constructor_body -> partial bool.

(** The production instance: exhaustive typed nested positivity. *)
Definition template_nested_positivity_check : nested_positivity_check :=
 fun declarations environment kn _ => nested_typed_exhaustive_check_constructors declarations environment kn.

Definition nested_finish_constructor_checks (positivity:nested_positivity_check) ds prefix_constraints constraints kn signature rawmd i body raw datas :=
 p_bind (positivity (staged_completed_view ds) prefix_constraints kn signature rawmd
   (map (direct_signature_realargs signature.(signature_params)) signature.(signature_bodies)) i
   (map direct_constructor_checked datas))
   (direct_finish_constructor_metadata constraints kn signature i body raw datas).

Definition nested_inductive_body positivity ds prefix_constraints levels constraints valid_sort guard kn signature rawmd i body raw :=
 direct_bind (staged_block_constructors ds levels constraints prefix_constraints.(nested_retroknowledge) valid_sort guard kn
   #|signature.(signature_bodies)| i (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
   signature.(signature_params) body.(signature_indices) raw.(Ast.Env.ind_ctors))
   (fun datas => nested_finish_constructor_checks positivity ds prefix_constraints constraints kn signature rawmd i body
     (direct_staged_projection_metadata ds (direct_instanceb levels constraints) kn signature i body raw datas) datas).
Fixpoint nested_inductive_bodies positivity ds prefix_constraints levels constraints valid_sort guard kn signature rawmd i bodies raws :=
 match bodies,raws with
 | [],[] => p_ret (Some [])
 | body::bodies,raw::raws =>
   direct_bind (nested_inductive_body positivity ds prefix_constraints levels constraints valid_sort guard kn signature rawmd i body raw)
     (fun checked => direct_bind (nested_inductive_bodies positivity ds prefix_constraints levels constraints valid_sort guard kn signature rawmd (S i) bodies raws)
       (fun tail=>p_ret(Some(checked::tail))))
 | _,_ => p_ret None
 end.

(** The declaration worker shares one certified universe model between arities,
    constructor typing and metadata, including every mutual body. Compatibility
    entry points above retain their original standalone specifications. *)
Definition nested_prepared_finish_constructor_checks (positivity:nested_positivity_check) ds prefix_constraints prepared kn signature rawmd i body raw datas :=
 p_bind (positivity (staged_completed_view ds) prefix_constraints kn signature rawmd
   (map (direct_signature_realargs signature.(signature_params)) signature.(signature_bodies)) i
   (map direct_constructor_checked datas))
   (direct_prepared_finish_constructor_metadata kn signature prepared i body raw datas).

Definition nested_prepared_inductive_body positivity ds prefix_constraints levels prepared valid_sort guard kn signature rawmd i body raw :=
 direct_bind (staged_prepared_block_constructors ds levels prepared prefix_constraints.(nested_retroknowledge) valid_sort guard kn
   #|signature.(signature_bodies)| i (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
   signature.(signature_params) body.(signature_indices) raw.(Ast.Env.ind_ctors))
   (fun datas => nested_prepared_finish_constructor_checks positivity ds prefix_constraints prepared kn signature rawmd i body
     (direct_staged_projection_metadata ds (direct_prepared_instanceb levels prepared) kn signature i body raw datas) datas).

Fixpoint nested_prepared_inductive_bodies positivity ds prefix_constraints levels prepared valid_sort guard kn signature rawmd i bodies raws :=
 match bodies,raws with
 | [],[] => p_ret (Some [])
 | body::bodies,raw::raws =>
   direct_bind (nested_prepared_inductive_body positivity ds prefix_constraints levels prepared valid_sort guard kn signature rawmd i body raw)
     (fun checked => direct_bind (nested_prepared_inductive_bodies positivity ds prefix_constraints levels prepared valid_sort guard kn signature rawmd (S i) bodies raws)
       (fun tail=>p_ret(Some(checked::tail))))
 | _,_ => p_ret None
 end.

Lemma nested_prepared_inductive_bodies_prepare positivity ds prefix_constraints levels constraints valid_sort guard kn signature rawmd i bodies raws :
 nested_prepared_inductive_bodies positivity ds prefix_constraints levels (prepare_universes constraints) valid_sort guard kn signature rawmd i bodies raws =
 nested_inductive_bodies positivity ds prefix_constraints levels constraints valid_sort guard kn signature rawmd i bodies raws.
Proof.
 induction bodies as [|body bodies ih] in i, raws |- *; destruct raws as [|raw raws];
   cbn [nested_prepared_inductive_bodies nested_inductive_bodies]; try reflexivity.
 rewrite ih. reflexivity.
Qed.

Definition nested_inductive_with_arities check_arities (sprop : bool) (guard : direct_staged_guard) (positivity : nested_positivity_check)
    (env : Ast.Env.global_env_ext) kn (raw : Ast.Env.mutual_inductive_body) :
    partial (option Ast.Env.mutual_inductive_body) :=
  let declarations := env.1.(Ast.Env.declarations) in
  let univs := env.1.(Ast.Env.universes) in
  let udecl := raw.(Ast.Env.ind_universes) in
  let levels := direct_ext_levels univs udecl in
  let constraints := direct_ext_constraints univs udecl in
  let valid_sort := direct_sortb sprop levels in
  let prepared := prepare_universes constraints in
  let prefix := stage_completed declarations in
  let guarded := guard univs udecl env.1.(Ast.Env.retroknowledge) in
  direct_bind (check_arities declarations univs prepared env.1.(Ast.Env.retroknowledge) valid_sort (guarded prefix) kn raw)
    (fun signature =>
      let pending := stage_arities declarations kn signature in
      direct_bind (nested_prepared_inductive_bodies positivity pending {| nested_global_constraints := univs.2; nested_retroknowledge := env.1.(Ast.Env.retroknowledge) |} levels prepared valid_sort (guarded pending)
        kn signature raw 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies))
        (fun bodies =>
          (* The variance condition of [on_inductive] ([onVariance]). *)
          if template_variance_okb (direct_finished_block signature bodies)
          then p_ret (Some (direct_finished_block signature bodies)) else p_ret None)).

Definition nested_inductive := nested_inductive_with_arities direct_prepared_arities_worker.

(** * TemplateNestedPositivityLinks *)

(** Logical links of an executable nested positivity check.

    The nested kernel takes its positivity check as a parameter, as it takes
    the guard. Soundness links acceptance to the ambient positivity criterion, on the
    typed canonical inputs the kernel has already formed. Completeness is
    relative to a side condition on the constructors: a check need not accept
    every positive constructor. The production instance is sound, and complete
    on fixpoint-free derivations with decreasing openings. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
Import PCUICToTemplate.
Import TemplateDirectInductiveCorrectness TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness TemplateNestedPositivityCompleteness TemplateConversionFoundations.
Import Util Partial.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** A side condition on a constructor of a block, read in the completed
    prefix environment and its template translation. *)
Definition nested_positivity_condition {cf:checker_flags} :=
 global_env_ext -> Ast.Env.global_declarations -> kername -> mutual_inductive_body -> nat -> constructor_body -> Type.

Definition nested_block_condition {cf:checker_flags} (condition:nested_positivity_condition) Σ kn md declarations :=
 forall i body, nth_error md.(ind_bodies) i = Some body ->
  All (fun cd => condition Σ declarations kn md i cd) body.(ind_ctors).

(** The canonical constructor shape [cstr_eq] of [on_constructor]. *)
Definition nested_constructor_shape kn md i (cd:constructor_body) :=
 { s | cd.(cstr_type) = it_mkProd_or_LetIn md.(ind_params) (it_sort_of_prod cd.(cstr_args) s)
   (it_mkProd_or_LetIn cd.(cstr_args) s (cstr_concl kn md i cd)) }.

Section Links.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} (positivity:nested_positivity_check).

Definition nested_positivity_sound : Prop :=
 forall (Σ:global_env_ext) (wfΣ:wf Σ) (hretroW:RetroknowledgeWellformed Σ) (kernel:direct_kernel_assumptions)
  kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None) declarations
  (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
  rawmd i raws cds
  (instance:nested_template_instance rawmd=abstract_ind_instance md)
  (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
  (inputs:All2 (nested_typed_constructor_input (Σ:=Σ) kn md i) raws cds)
  (own:md.(ind_universes)=Σ.2) (count:context_assumptions md.(ind_params)=md.(ind_npars))
  (shapes:All (nested_constructor_shape kn md i) cds),
  positivity declarations (nested_positivity_environment_of Σ.1) kn (trans_mutual_signature md) rawmd (map ind_realargs md.(ind_bodies)) i raws ↦ true ->
  ∥ All (fun cd=>positive_constructor Σ kn md i cd.(cstr_type)) cds ∥.

Definition nested_positivity_complete (condition:nested_positivity_condition) : Prop :=
 forall (Σ:global_env_ext) (wfΣ:wf Σ) (hretroW:RetroknowledgeWellformed Σ) (kernel:direct_kernel_assumptions)
  kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None) declarations
  (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
  rawmd i raws cds
  (instance:nested_template_instance rawmd=abstract_ind_instance md)
  (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
  (inputs:All2 (nested_typed_constructor_input (Σ:=Σ) kn md i) raws cds) result,
  All (fun cd=>condition Σ declarations kn md i cd) cds ->
  positivity declarations (nested_positivity_environment_of Σ.1) kn (trans_mutual_signature md) rawmd (map ind_realargs md.(ind_bodies)) i raws ↦ result ->
  result=true.
End Links.

(** The completeness condition of the production instance. *)
Definition nested_fixfree_condition {cf:checker_flags} {gc:GuardChecker} : nested_positivity_condition :=
 fun Σ declarations kn md i cd => nested_cfixfree_constructor (convSpec0 typing) Σ kn md declarations i [] cd.(cstr_type).

Lemma nested_block_fixfree_condition {cf:checker_flags} {gc:GuardChecker} Σ kn md declarations :
 nested_block_fixfree (convSpec0 typing) Σ kn md declarations ->
 nested_block_condition nested_fixfree_condition Σ kn md declarations.
Proof. exact (fun fixfree => fixfree). Qed.

Theorem template_nested_positivity_sound {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} :
 nested_positivity_sound template_nested_positivity_check.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated rawmd i raws cds instance bodycount inputs _ _ _.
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
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated rawmd i raws cds instance bodycount inputs _ _ _ execution.
 destruct (template_nested_typed_constructors_sound wfΣ kernel kn md wfAr fresh declarations translated
   rawmd i raws cds instance bodycount inputs execution) as [positive].
 apply sq. eapply All_impl;[exact positive|]. intros cd h. exact (accepts _ _ _ _ _ h).
Qed.

Theorem template_nested_positivity_complete {cf:checker_flags} {gc:GuardChecker}
 {pc:PositivityCriterion} {pst:PositivityStable} {gcc:GuardCheckerCorrect} :
 nested_positivity_complete template_nested_positivity_check nested_fixfree_condition.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated rawmd i raws cds instance bodycount inputs.
 exact (nested_typed_executed_constructors_complete wfΣ kernel translated kn md wfAr fresh
   rawmd i raws cds instance bodycount inputs).
Qed.
