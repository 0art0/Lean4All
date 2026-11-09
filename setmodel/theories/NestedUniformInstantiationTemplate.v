(* Distributed under the terms of the MIT license. *)
(** Relate the executable generic-opening adapter to PCUIC prefix substitution.
    This is a syntax correspondence, not the still-required typing or positivity
    correspondence for the generic worker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConstructorReadback TemplateDirectInductive TemplateConversionFoundations TemplateNestedGenericPositivity.
From MetaRocq.SetModel Require Import NestedUniformInstantiation.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionFoundations.TemplateConversionTranslation.
Set Default Goal Selector "!".

Lemma nested_generic_source_readback md params nrec s abstracted :
 md.(Ast.Env.ind_params) = trans_local params ->
 nested_template_generic_source md nrec (trans abstracted) =
 trans (lift (#|smash_context [] params| - nrec) 0
   (nested_uniform_source nrec params s abstracted)).
Proof.
 intro parameters. unfold nested_template_generic_source, nested_uniform_source.
 rw parameters (direct_smash_context_trans [] params) trans_lift.
 unfold trans_local. rw length_map firstn_map.
 rw (template_products_trans _ s _). reflexivity.
Qed.

Theorem nested_generic_callback_readback md params nrec u actual s abstracted :
 md.(Ast.Env.ind_params) = trans_local params ->
 #|actual| = context_assumptions params ->
 Ast.subst0 (List.rev (map trans actual))
   (subst_instance u (nested_template_generic_source md nrec (trans abstracted))) =
 trans (it_mkProd_or_LetIn (nested_uniform_context u nrec actual params) (subst_instance u s)
   (nested_uniform_instance u nrec actual abstracted)).
Proof.
 intros parameters count.
 rw (nested_generic_source_readback md params nrec s abstracted parameters).
 rw -trans_subst_instance -map_rev. rw -trans_subst.
 replace (#|smash_context [] params| - nrec) with #|skipn nrec actual|
   by (rw length_skipn smash_context_length count; reflexivity).
 change (trans (nested_constructor_instance u actual
   (lift #|skipn nrec actual| 0 (nested_uniform_source nrec params s abstracted))) =
   trans (it_mkProd_or_LetIn (nested_uniform_context u nrec actual params) (subst_instance u s)
     (nested_uniform_instance u nrec actual abstracted))).
 rw nested_uniform_padded_instance (nested_uniform_source_instance u nrec actual params s abstracted count).
 reflexivity.
Qed.
