(* Distributed under the terms of the MIT license. *)
(** Recover saturated annotated heads from erasure and an exact argument count,
    without assigning a typing declaration to symbolic marker heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySaturation.
From Stdlib Require Import Lia.
Local Open Scope type_scope.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations.
Import TemplateConversionSimulation.
Lemma nested_saturated_inductive_readback signature t ind u rawargs expected :
 nested_head_saturated signature t -> signature ind None = Some expected -> #|rawargs|=expected ->
 AstUtils.decompose_app (trans t) = (Ast.tInd ind u,rawargs) ->
 ∑ args, (t=tInd ind u args) * (map trans args=rawargs).
Proof.
 intros saturated signature_count rawcount decomposed.
 destruct (decompose_app t) as [h spine] eqn:source.
 pose proof (decompose_app_notApp _ _ _ source) as notapp.
 pose proof (decompose_app_inv source) as rebuilt.
 rewrite rebuilt,nested_head_saturated_spine in saturated.
 apply andb_true_iff in saturated as [head_saturated args_saturated].
 rewrite (template_decompose_trans source) in decomposed.
 destruct h; cbn [template_origin_head] in decomposed; try discriminate; try discriminate notapp.
 - injection decomposed as mind instance arguments. subst ind u.
   cbn [nested_head_saturated] in head_saturated. apply andb_true_iff in head_saturated as [count _].
   unfold nested_head_count in count. rewrite signature_count in count. apply Nat.eqb_eq in count.
   cbn [template_origin_prefix] in arguments.
   assert (spine=[]).
   { apply length_zero_iff_nil. rewrite <-arguments,length_app,!length_map in rawcount. lia. }
   subst spine. cbn in rebuilt. rewrite app_nil_r in arguments. exists args; split; assumption.
 - destruct prim as [tag value]; destruct value; discriminate.
Qed.
Lemma nested_saturated_constructor_readback signature t ind c u rawargs expected :
 nested_head_saturated signature t -> signature ind (Some c) = Some expected -> #|rawargs|=expected ->
 AstUtils.decompose_app (trans t) = (Ast.tConstruct ind c u,rawargs) ->
 ∑ args, (t=tConstruct ind c u args) * (map trans args=rawargs).
Proof.
 intros saturated signature_count rawcount decomposed.
 destruct (decompose_app t) as [h spine] eqn:source.
 pose proof (decompose_app_notApp _ _ _ source) as notapp.
 pose proof (decompose_app_inv source) as rebuilt.
 rewrite rebuilt,nested_head_saturated_spine in saturated.
 apply andb_true_iff in saturated as [head_saturated args_saturated].
 rewrite (template_decompose_trans source) in decomposed.
 destruct h; cbn [template_origin_head] in decomposed; try discriminate; try discriminate notapp.
 - injection decomposed as mind constructor instance arguments. subst ind c u.
   cbn [nested_head_saturated] in head_saturated. apply andb_true_iff in head_saturated as [count _].
   unfold nested_head_count in count. rewrite signature_count in count. apply Nat.eqb_eq in count.
   cbn [template_origin_prefix] in arguments.
   assert (spine=[]).
   { apply length_zero_iff_nil. rewrite <-arguments,length_app,!length_map in rawcount. lia. }
   subst spine. cbn in rebuilt. rewrite app_nil_r in arguments. exists args; split; assumption.
 - destruct prim as [tag value]; destruct value; discriminate.
Qed.
