(* Distributed under the terms of the MIT license. *)
(** Connect the explicit original-source normalization obligation to checked
    PCUIC declarations. Instantiated-field accessibility remains separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICClosed PCUICCaseInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateConversionEnvironmentModel TemplateNestedPositivity TemplateNestedPositivityRawSoundness
 TemplateNestedPositivityAbstractionTotal TemplateNestedPositivityNormalization
 TemplateNestedPositivityReductionReflection TemplateNestedPositivityInstantiation
 TemplateNestedPositivityDeclared PCUICNestedPositivitySourceTyping TemplateNestedPositivityTotal.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Section Sources.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:forall universes,∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes,∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 (hNorm:forall universes,∥ PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(Σ.1,universes) ∥)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Definition nested_declared_sources_normal : Type :=
 forall name md body, declared_inductive Σ (mkInd name 0) md body -> md.(ind_bodies)=[body] ->
 All(fun cd=>Acc(nested_source_descent (Σ.1,md.(ind_universes)))
   (smash_context [] md.(ind_params),nested_constructor_source name md body cd)) body.(ind_ctors).

Lemma nested_opened_sources_accessible (normal:nested_declared_sources_normal)
 kn depth ind u args rawmd rawbody
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody) :
 All(Acc(nested_abstraction_descent declarations))
   (map(nested_template_source ind rawmd) rawbody.(Ast.Env.ind_ctors)).
Proof.
 destruct(nested_inductive_lookup_reflect translated _ _ _ lookup)
   as [container [body [[declared block] body_translated]]].
 unfold nested_raw_open_valid in opened. cbn zeta in opened.
 apply andb_and in opened as [opened _]. apply andb_and in opened as [opened _].
 apply andb_and in opened as [opened _]. apply andb_and in opened as [opened _].
 apply andb_and in opened as [opened _]. apply andb_and in opened as [opened _].
 apply andb_and in opened as [single index]. apply Nat.eqb_eq in index.
 destruct ind as [name idx]; cbn in index; subst idx.
 assert(single_source:container.(ind_bodies)=[body]).
 { pose proof(template_translated_block_length _ _ _ block) as dimensions.
   assert(raw_length:#|rawmd.(Ast.Env.ind_bodies)|=1).
   { destruct rawmd.(Ast.Env.ind_bodies) as [|a [|b rest]]; cbn in single |- *; try discriminate; reflexivity. }
   rw raw_length in dimensions. pose proof(proj2 declared) as present.
   change(nth_error container.(ind_bodies) 0=Some body) in present.
   destruct container.(ind_bodies) as [|a [|b rest]]; cbn in dimensions,present |- *; try lia.
   now injection present as <-. }
 pose proof(template_completed_environment_view wfΣ declarations translated) as view.
 pose proof(nested_template_environment_view_universes Σ container.(ind_universes) declarations view) as source_view.
 pose proof(nested_declared_body_sources_typed (wfΣ:=wfΣ) name container body declared) as typed_sources.
 pose proof(All_mix (normal name container body declared single_source) typed_sources) as ready.
 rw(template_translated_inductive_constructors _ _ _ _ _ _ body_translated) map_map single_source.
 apply All_map. eapply All_impl; [exact ready|]. intros cd [accessible [T typed]].
 rw(nested_constructor_source_trans name container body cd rawmd block).
 destruct(hInj container.(ind_universes)) as [container_injectivity].
 destruct(hHeads container.(ind_universes)) as [container_heads].
 destruct(hNorm container.(ind_universes)) as [container_normalization].
 exact(nested_source_accessibility_trans (Σ:=(Σ.1,container.(ind_universes))) wfΣ container_injectivity container_heads container_normalization source_view
   _ _ accessible T typed).
Qed.

Corollary template_nested_block_source_terminates (normal:nested_declared_sources_normal) kn rawmd
 (accessible:nested_block_accessible declarations kn rawmd) :
 exists result, template_nested_positive_block declarations kn rawmd ↦ result.
Proof.
 apply template_nested_block_terminates; [|exact accessible].
 intros depth ind u args container body lookup opened.
 exact(nested_opened_sources_accessible normal kn depth ind u args container body lookup opened).
Qed.
End Sources.
