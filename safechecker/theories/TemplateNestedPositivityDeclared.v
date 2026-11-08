(* Distributed under the terms of the MIT license. *)
(** Constructor abstraction from checked container metadata. The original
    constructor is typed at the container's abstract universes; the resulting
    syntactic abstraction transports back to the caller's universe context. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNestedPositivity PCUICPositivityReduction PCUICClosed PCUICCaseInstantiation.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivity TemplateNestedPositivityInstantiation PCUICNestedPositivitySourceTyping.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Lemma nested_template_environment_view_universes {cf : checker_flags}
 (Σ : global_env_ext) φ declarations :
 template_environment_view Σ declarations ->
 template_environment_view (Σ.1, φ) declarations.
Proof.
 destruct Σ as [global universes]. intros [constants inductives constructors records].
 constructor; assumption.
Qed.

Section Declared.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (declarations : Ast.Env.global_declarations).

Theorem nested_declared_constructor_instantiation_sound
 kn instance arities container_name md body cd c raw marker nrec u actual output
 (declared : declared_constructor Σ (mkInd container_name 0, c) md body cd)
 (translated : trans_minductive_body container_name md = Some raw)
 (source_injectivity : Property1 (Σ.1, md.(ind_universes)))
 (source_heads : DeclarativeNeutralInjectivity (Σ.1, md.(ind_universes)))
 (source_normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn (Σ.1, md.(ind_universes)))
 (view : template_environment_view Σ declarations)
 (execution : graph (nested_template_body declarations kn instance arities)
   (nt_abstract (mkInd container_name 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (map Ast.tRel (List.rev (seq 0 raw.(Ast.Env.ind_npars)))))
     (nested_template_source (mkInd container_name 0) raw
       (trans_constructor_body container_name 1 #|md.(ind_params)|
         (abstract_ind_instance md) cd))) (Some output)) :
 ∥ ∑ abstracted,
   abstract_nested_constructor Σ (mkInd container_name 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
     (smash_context [] md.(ind_params))
     (nested_constructor_source container_name md body cd) abstracted *
   (trans (nested_constructor_instance u actual abstracted) =
     Ast.subst0 (List.rev (map trans actual)) (subst_instance u output)) ∥.
Proof.
 pose proof (nested_template_environment_view_universes Σ md.(ind_universes) declarations view) as source_view.
 destruct (on_declared_constructor (wfΣ := wfΣ) declared) as [[formed _] _].
 destruct (nested_declared_constructor_source_typed (wfΣ := wfΣ) _ _ _ _ _ declared) as [T typed].
 destruct (nested_template_constructor_instantiation_sound (Σ := (Σ.1, md.(ind_universes))) wfΣ source_injectivity source_heads source_normalization declarations source_view
   kn instance arities container_name md body cd raw marker nrec u actual T output
   translated (onNpars formed) typed execution) as [[abstracted [checked erased]]].
 apply sq. exists abstracted. split; [|exact erased].
 eapply abstract_nested_constructor_red_impl; [|exact checked].
 intros Γ t result reduces. destruct Σ as [global universes].
 exact (nested_positivity_reduction_universes global md.(ind_universes) universes Γ t result reduces).
Qed.
Theorem nested_declared_constructor_instance_closed
 container_name md body cd c marker nrec abstracted u args k
 (declared : declared_constructor Σ (mkInd container_name 0, c) md body cd)
 (abstracts : abstract_nested_constructor Σ (mkInd container_name 0) marker
   (abstract_ind_instance md) nrec
   (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))
   (nested_constructor_source container_name md body cd) abstracted)
 (arity : #|args| = ind_realargs body)
 (closed : forallb (closedn k) args) :
 closedn k (nested_constructor_instance u (firstn md.(ind_npars) args) abstracted).
Proof.
 destruct (on_declared_constructor (wfΣ := wfΣ) declared) as [[formed _] _].
 pose proof (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ (proj1 declared)) as full_arity.
 assert (count : #|firstn md.(ind_npars) args| = #|smash_context [] md.(ind_params)|).
 { rw length_firstn smash_context_length (onNpars formed). cbn.
   apply Nat.min_l. rw arity full_arity -(onNpars formed). lia. }
 destruct (nested_declared_constructor_source_typed (wfΣ := wfΣ) _ _ _ _ _ declared) as [T typed].
 eapply nested_constructor_instance_closed; [exact abstracts| |].
 - rw count. exact (subject_closed (Σ := (Σ.1, md.(ind_universes))) (wfΣ := wfΣ) typed).
 - apply All_forallb. apply All_firstn. now apply forallb_All.
Qed.
End Declared.
