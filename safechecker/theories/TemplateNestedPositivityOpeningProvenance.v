(* Distributed under the terms of the MIT license. *)
(** Declaration provenance for the actual raw container-opening rule. The
    constructor contribution comes from a strictly shorter checking prefix;
    the contribution of actual parameters remains explicit. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateNestedPositivity TemplateNestedPositivityRawSoundness
 TemplateNestedPositivityOpeningReflection TemplateNestedPositivityPrefixReflection
 TemplateNestedPositivityAbstraction TemplateNestedPositivityInstantiation
 TemplateNestedPositivityFieldReadback PCUICNestedPositivitySaturation
 PCUICNestedPositivitySymbolicSignature TemplateDirectKernelEnvironment.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Opening.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(assumptions:direct_kernel_assumptions)
 declarations(translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Theorem nested_raw_opening_provenance signature kn depth t ind u args rawmd rawbody marker nrec source output
 (models:nested_signature_models Σ signature)
 (saturated:nested_head_saturated signature t)
 (shape:AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args))
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody)
 (member:In source(map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)))
 (abstraction:nested_raw_abstraction declarations ind marker(nested_template_instance rawmd)nrec
   (firstn nrec(map Ast.tRel(List.rev(seq 0 rawmd.(Ast.Env.ind_npars)))))source output):
 ∥∑ prefix:global_env,
 (lookup_env prefix ind.(inductive_mind)=None) * (strictly_extends_decls prefix Σ.1 *
 ((#|prefix.(PCUICEnvironment.declarations)| < #|Σ.1.(PCUICEnvironment.declarations)|) *
 (forall other, lookup_env prefix other=None -> other<>marker.(inductive_mind) ->
 forallb(template_no_ind_occ other)(firstn rawmd.(Ast.Env.ind_npars)args) ->
 template_no_ind_occ other
   (Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)args))(subst_instance u output)))))∥.
Proof.
 destruct(nested_foreign_field_readback valid translated signature models
   kn depth t ind u args rawmd rawbody saturated shape lookup opened)
 as[container[body[actual[[[[declared block]body_translated]head]arguments]]]].
 destruct(nested_translated_block_data _ _ _ block)as[params[abstract_instance npars]].
 pose proof opened as guards. unfold nested_raw_open_valid in guards. cbn zeta in guards.
 apply andb_and in guards as[guards raw_closed].
 apply andb_and in guards as[guards suffix].
 apply andb_and in guards as[guards independent].
 apply andb_and in guards as[guards full_count].
 apply andb_and in guards as[guards parameters].
 apply andb_and in guards as[guards foreign].
 apply andb_and in guards as[single index]. apply Nat.eqb_eq in index.
 destruct ind as[name idx];cbn in index;subst idx.
 assert(single_source:container.(ind_bodies)=[body]).
 { pose proof(template_translated_block_length _ _ _ block)as dimensions.
   assert(raw_length:#|rawmd.(Ast.Env.ind_bodies)|=1).
   { destruct rawmd.(Ast.Env.ind_bodies)as[|a[|b rest]];cbn in single |- *;try discriminate;reflexivity. }
   rw raw_length in dimensions. pose proof(proj2 declared)as chosen.
   change(nth_error container.(ind_bodies)0=Some body)in chosen.
   destruct container.(ind_bodies)as[|a[|b rest]];cbn in dimensions,chosen|-*;try lia.
   now injection chosen as <-. }
 rw(template_translated_inductive_constructors _ _ _ _ _ _ body_translated)map_map single_source in member.
 apply in_map_iff in member. destruct member as[cd[equal selected]].
 apply In_nth_error in selected. destruct selected as[c selected].
 assert(ctor:declared_constructor Σ(mkInd name 0,c)container body cd)by now split.
 rw -equal abstract_instance in abstraction.
 destruct(nested_declared_raw_instance_provenance valid assumptions declarations translated
   name container body cd c rawmd marker nrec output ctor block abstraction)
 as[[prefix[prefix_valid[fresh[extension[shorter provenance]]]]]].
 apply sq. exists prefix. split;[exact fresh|]. split;[exact extension|]. split;[exact shorter|].
 intros other missing different absent. rw -arguments firstn_map in absent|-*.
 apply provenance;[exact missing|exact different|].
 rw forallb_map in absent. eapply forallb_impl;[|exact absent].
 intros value _ free. now rw no_ind_occ_trans in free.
Qed.
End Opening.
