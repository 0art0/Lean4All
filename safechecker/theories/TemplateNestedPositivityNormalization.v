(* Distributed under the terms of the MIT license. *)
(** Transfer source normalization to the erased abstraction worker. The source
    premise is explicit: the existing deep-normalization contract does not
    yet supply it. No normalization premise is added to the public checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction
 PCUICTelescopeWf PCUICAnnotatedSpine PCUICNestedPositivity PCUICAstUtils.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From Stdlib Require Import Relation_Operators.
From Stdlib Require Wellfounded.Transitive_Closure.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity TemplateNestedPositivityUniform
 TemplateNestedPositivityAbstractionTotal
 TemplateNestedPositivityAbstractionReflection TemplateConversionSimulations
 TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateDirectPositivityReflection PCUICPositivityTypedReduction
 PCUICNestedPositivitySourceTyping TemplateNestedPositivityInstantiation
 TemplateNestedPositivityDeclared PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.
Local Open Scope type_scope.

Inductive nested_source_descent {cf:checker_flags} (Σ:global_env_ext) :
 (context * term) -> (context * term) -> Prop :=
| nsd_product_domain Γ na sa sb A B :
 nested_source_descent Σ (Γ,A) (Γ,tProd na sa sb A B)
| nsd_product_body Γ na sa sb A B :
 nested_source_descent Σ (vass na sa A::Γ,B) (Γ,tProd na sa sb A B)
| nsd_lambda_domain Γ na sa sb A B b :
 nested_source_descent Σ (Γ,A) (Γ,tLambda na sa sb A B b)
| nsd_lambda_body Γ na sa sb A B b :
 nested_source_descent Σ (vass na sa A::Γ,b) (Γ,tLambda na sa sb A B b)
| nsd_argument Γ ind u args a : In a args ->
 nested_source_descent Σ (Γ,a) (Γ,tInd ind u args)
| nsd_reduction Γ t next : positivity_step Σ Γ t next ->
 nested_source_descent Σ (Γ,next) (Γ,t)
| nsd_up Γ s s' A :
 nested_source_descent Σ (Γ,A) (Γ,tUp s s' A).

(** Head reduction reads a term below its root lifts, as [trans] does. *)
Definition nested_head_descent {cf:checker_flags} (Σ:global_env_ext) Γ (next source : term) : Prop :=
 ∥ positivity_step Σ Γ (source_surface_core source) next ∥.

Section Reflection.
Context {cf:checker_flags} {gc:GuardChecker}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext}
 (wfΣ:wf Σ) (hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations}
 (view:template_environment_view Σ declarations).

Lemma nested_normalization_surface_unlifted t :
 match t with tUp _ _ _ => False | _ => True end -> source_surface_core t = t.
Proof. destruct t; cbn; tauto. Qed.

(** A raw step from an erased lifted term is matched by peeling the root
    lifts ([nsd_up]) and then a source step, hence the transitive closure. *)
Lemma nested_abstraction_descent_reflect_unlifted source raw
 (step:nested_abstraction_descent declarations raw source) :
 forall Γ original T, typing Σ Γ original T -> trans original=source ->
 match original with tUp _ _ _ => False | _ => True end ->
 ∥ ∑ Δ child U, nested_source_descent Σ (Δ,child) (Γ,original) *
   typing Σ Δ child U * (trans child=raw) ∥.
Proof.
 destruct step; intros Γ original T typed erased root.
 all: pose proof (nested_normalization_surface_unlifted original root) as core.
 - destruct(template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [domain [body [[shape left] right]]]]].
   rw core in shape. subst original.
   apply sq. exists Γ,domain,(tSort sa). split; [split|].
   + constructor.
   + exact(unlift_TypUniv(annotated_prod_decl typed)).
   + exact left.
 - destruct(template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [domain [body [[shape left] right]]]]].
   rw core in shape. subst original.
   apply sq. exists (vass na sa domain::Γ),body,(tSort sb). split; [split|].
   + constructor.
   + exact(inversion_Prod_codom typed).
   + exact right.
 - destruct(nested_trans_lambda_inv _ _ _ _ root erased)
     as [sa [sb [domain [cache [body [[-> left] right]]]]]].
   destruct(nested_lambda_inputs typed) as [domain_typed body_typed].
   apply sq. exists Γ,domain,(tSort sa). split; [split|].
   + constructor.
   + exact(unlift_TypUniv domain_typed).
   + exact left.
 - destruct(nested_trans_lambda_inv _ _ _ _ root erased)
     as [sa [sb [domain [cache [body [[-> left] right]]]]]].
   destruct(nested_lambda_inputs typed) as [domain_typed body_typed].
   apply sq. exists (vass na sa domain::Γ),body,cache. split; [split|].
   + constructor.
   + exact body_typed.
   + exact right.
 - rw -erased in H.
   destruct(template_trans_inductive_inv wfΣ hInj hNorm typed H) as [actual [shape arguments]].
   rw core in shape. subst original.
   rw -arguments in H0. apply in_map_iff in H0.
   destruct H0 as [child_arg [same member]].
   destruct(All_In _ _ _ member (nested_inductive_arguments typed)) as [[U arg_typed]].
   apply sq. exists Γ,child_arg,U. split; [split|].
   + now constructor.
   + exact arg_typed.
   + exact same.
 - rw -erased in H.
   destruct(direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ typed (typed_root_unlifted wfΣ hInj hNorm typed root) H)
     as [[next_term [reduced next_erased]]].
   apply sq. exists Γ,next_term,T. split; [split|].
   + now constructor.
   + exact(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ reduced _ typed).1.
   + exact next_erased.
Qed.

Lemma nested_abstraction_descent_reflect source raw
 (step:nested_abstraction_descent declarations raw source) :
 forall Γ t T, typing Σ Γ t T -> trans t=source ->
 ∥ ∑ Δ child U, clos_trans _ (nested_source_descent Σ) (Δ,child) (Γ,t) *
   typing Σ Δ child U * (trans child=raw) ∥.
Proof.
 intros Γ t. induction t; intros T typed erased.
 all: try (destruct (nested_abstraction_descent_reflect_unlifted _ _ step Γ _ T typed erased I)
   as [[Δ [child [U [[smaller child_typed] same]]]]];
   apply sq; exists Δ, child, U; split; [split; [now apply t_step|exact child_typed]|exact same]).
 match goal with ih : forall T : term, _ |- _ =>
   destruct (ih _ (PCUICConversionBoundary.inversion_tUp typed).1 erased)
     as [[Δ [child [U [[smaller child_typed] same]]]]] end.
 apply sq. exists Δ, child, U. split; [split; [|exact child_typed]|exact same].
 eapply t_trans; [exact smaller|apply t_step; apply nsd_up].
Qed.

Theorem nested_source_accessibility_trans Γ t
 (accessible:Acc(nested_source_descent Σ) (Γ,t)) :
 forall T, typing Σ Γ t T -> Acc(nested_abstraction_descent declarations) (trans t).
Proof.
 remember (Γ,t) as state eqn:state_eq in accessible.
 revert Γ t state_eq.
 apply Transitive_Closure.Acc_clos_trans in accessible.
 induction accessible as [state children ih]. intros Γ t state_eq T typed. subst state.
 constructor. intros raw step.
 destruct(nested_abstraction_descent_reflect _ _ step Γ t T typed eq_refl)
   as [[Δ [child [U [[smaller child_typed] child_erased]]]]].
 rw -child_erased. exact(ih (Δ,child) smaller Δ child eq_refl U child_typed).
Qed.

Corollary nested_template_typed_abstraction_terminates kn instance arities
 owner marker u nrec parameters Γ t T
 (typed:typing Σ Γ t T)
 (accessible:Acc(nested_source_descent Σ) (Γ,t)) :
 exists result, template_nested_positivity declarations kn instance arities
   (nt_abstract owner marker u nrec parameters (trans t)) ↦ result.
Proof.
 apply template_nested_abstraction_terminates.
 exact(nested_source_accessibility_trans _ _ accessible _ typed).
Qed.
(** Uniformity only needs head-reduction accessibility, without the stronger
    descent through computational children required by abstraction. *)
Lemma nested_surface_core_typed Γ t T : typing Σ Γ t T ->
 ∑ U, typing Σ Γ (source_surface_core t) U.
Proof.
 destruct t; intros typed; try (exists T; exact typed).
 destruct (source_surface_core_sorted typed) as [s0 sorted]. exists (tSort s0). exact sorted.
Qed.

Lemma nested_reduction_accessibility_trans Γ t
 (accessible:Acc (nested_head_descent Σ Γ) t) :
 forall T, typing Σ Γ t T ->
 Acc (fun next source => direct_positivity_reduct declarations source=Some next) (trans t).
Proof.
 induction accessible as [t children ih]. intros T typed.
 destruct (nested_surface_core_typed Γ t T typed) as [U core_typed].
 constructor. intros raw step.
 rw -(template_trans_source_surface_core t) in step.
 destruct(direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ core_typed
   (typed_root_unlifted wfΣ hInj hNorm core_typed (source_surface_core_not_lift t)) step)
   as [[next [reduced erased]]].
 rw -erased. apply (ih next (sq reduced) U).
 exact(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ reduced _ core_typed).1.
Qed.

Corollary nested_template_typed_uniform_terminates kn instance arities Γ args parameters :
 All (fun t => (∑ T, typing Σ Γ t T) *
   Acc (nested_head_descent Σ Γ) t) args ->
 exists result, template_nested_positivity declarations kn instance arities
   (nt_uniform (map trans args) parameters) ↦ result.
Proof.
 intro inputs.
 assert (normal:All
   (Acc (fun next source => direct_positivity_reduct declarations source=Some next))
   (map trans args)).
 { induction inputs as [|t args [[T typed] accessible] inputs ih]; constructor.
   - exact(nested_reduction_accessibility_trans _ _ accessible _ typed).
   - exact ih. }
 destruct(nested_template_uniform_total declarations kn instance arities _ parameters normal)
   as [result execution].
 exists result. now apply template_nested_positivity_graph_value.
Qed.
End Reflection.

(** The actual opening worker reconstructs source syntax from checked
    declaration metadata. This corollary transfers source accessibility through
    that reconstruction, in the container's own universe context. *)
Section DeclaredSource.
Context {cf:checker_flags} {gc:GuardChecker}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext}
 (wfΣ:wf Σ) {declarations:Ast.Env.global_declarations}
 (view:template_environment_view Σ declarations).
Corollary nested_declared_abstraction_terminates kn instance arities
 container_name md body cd c raw marker nrec
 (declared:declared_constructor Σ (mkInd container_name 0,c) md body cd)
 (translated:trans_minductive_body container_name md=Some raw)
 (injectivity:Property1(Σ.1,md.(ind_universes)))
 (heads:DeclarativeNeutralInjectivity(Σ.1,md.(ind_universes)))
 (normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(Σ.1,md.(ind_universes)))
 (accessible:Acc(nested_source_descent (Σ.1,md.(ind_universes)))
   (smash_context [] md.(ind_params), nested_constructor_source container_name md body cd)) :
 exists result, template_nested_positivity declarations kn instance arities
   (nt_abstract (mkInd container_name 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (map Ast.tRel (List.rev (seq 0 raw.(Ast.Env.ind_npars)))))
     (nested_template_source (mkInd container_name 0) raw
       (trans_constructor_body container_name 1 #|md.(ind_params)|
         (abstract_ind_instance md) cd))) ↦ result.
Proof.
 rw (nested_constructor_source_trans _ _ body _ _ translated).
 destruct(nested_declared_constructor_source_typed (wfΣ:=wfΣ) _ _ _ _ _ declared)
   as [T typed].
 eapply (nested_template_typed_abstraction_terminates
   (Σ:=(Σ.1,md.(ind_universes))) wfΣ injectivity heads normalization
   (nested_template_environment_view_universes Σ md.(ind_universes) declarations view));
   eassumption.
Qed.
(** Total execution and annotated readback are packaged together. Rejection
    is allowed; completeness is a separate obligation. *)
Theorem nested_declared_abstraction_correct kn instance arities
 container_name md body cd c raw marker nrec u actual
 (declared:declared_constructor Σ (mkInd container_name 0,c) md body cd)
 (translated:trans_minductive_body container_name md=Some raw)
 (injectivity:Property1(Σ.1,md.(ind_universes)))
 (heads:DeclarativeNeutralInjectivity(Σ.1,md.(ind_universes)))
 (normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(Σ.1,md.(ind_universes)))
 (accessible:Acc(nested_source_descent (Σ.1,md.(ind_universes)))
   (smash_context [] md.(ind_params), nested_constructor_source container_name md body cd)) :
 exists result,
 (template_nested_positivity declarations kn instance arities
   (nt_abstract (mkInd container_name 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (map Ast.tRel (List.rev (seq 0 raw.(Ast.Env.ind_npars)))))
     (nested_template_source (mkInd container_name 0) raw
       (trans_constructor_body container_name 1 #|md.(ind_params)|
         (abstract_ind_instance md) cd))) ↦ result) /\
 (forall output, result=Some output ->
  ∥ ∑ abstracted,
   abstract_nested_constructor Σ (mkInd container_name 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
     (smash_context [] md.(ind_params))
     (nested_constructor_source container_name md body cd) abstracted *
   (trans (nested_constructor_instance u actual abstracted) =
     Ast.subst0 (List.rev (map trans actual)) (subst_instance u output)) ∥).
Proof.
 destruct(nested_declared_abstraction_terminates kn instance arities
   container_name md body cd c raw marker nrec declared translated injectivity heads normalization accessible)
   as [result execution].
 exists result. split; [exact execution|]. intros output ->.
 apply (proj2(computational_pfix_graph_iff _ _ _)) in execution.
 exact(nested_declared_constructor_instantiation_sound wfΣ declarations
   kn instance arities container_name md body cd c raw marker nrec u actual output
   declared translated injectivity heads normalization view execution).
Qed.
End DeclaredSource.
