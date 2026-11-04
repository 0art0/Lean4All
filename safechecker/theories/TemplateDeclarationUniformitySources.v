(* Distributed under the terms of the MIT license. *)
(** Canonical constructor sources for every member of a checked mutual block. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUniformParameters
 PCUICTelescopeWf PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDeclarationUniformity TemplateNestedPositivity TemplateConversionEnvironmentModel PCUICPositivitySkeleton
 TemplateNestedPositivityInstantiation PCUICNestedPositivitySourceTyping
 TemplateConstructorReadback TemplateBlockReadback TemplateConversionFoundations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.

Lemma declaration_uniform_translated_metadata kn md raw
 (translated : trans_minductive_body kn md = Some raw) :
 raw.(Ast.Env.ind_npars_rec) = md.(ind_npars_rec) /\
 #|raw.(Ast.Env.ind_bodies)| = #|md.(ind_bodies)|.
Proof.
 unfold trans_minductive_body in translated.
 destruct (map_option_out _) as [bodies|] eqn:found; cbn in translated;
   inversion translated; subst. split; [reflexivity|].
 pose proof (map_option_out_length _ _ found) as count. rw length_map in count. now symmetry.
Qed.

Lemma declaration_uniform_source_trans kn md i body cd raw
 (translated : trans_minductive_body kn md = Some raw) :
 declaration_uniform_source kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
     (abstract_ind_instance md) cd) =
 trans (uniform_constructor_source kn md i body cd).
Proof.
 destruct (nested_translated_block_data _ _ _ translated) as [params [instance count]].
 destruct (declaration_uniform_translated_metadata _ _ _ translated) as [_ members].
 pose proof (translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) cd) as [fields [indices ctype]].
 assert (field_count :
   #|(trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) cd).(Ast.Env.cstr_args)| = #|trans_local cd.(cstr_args)|).
 { unfold trans_constructor_body, abstract_block_context. cbn. apply mapi_length. }
 rw field_count trans_local_length in indices.
 unfold declaration_uniform_source.
 rw params instance members trans_local_length fields trans_local_length indices
   template_variables_trans -map_app.
 change (template_expand_lets (trans_local md.(ind_params))
   (template_products (trans_local cd.(cstr_args)) (trans (cstr_concl kn md i cd))) =
   trans (uniform_constructor_source kn md i body cd)).
 rw (template_products_trans _ body.(ind_sort)).
 symmetry. apply trans_expand_lets.
Qed.

Lemma declaration_uniform_source_typed
 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) kn md i body cd sorts
 (formed : wf (arities_env Σ kn md))
 (checked : on_constructor (lift_typing typing) Σ kn md i body body.(ind_indices) cd sorts) :
 ∑ T, typing (arities_env Σ kn md) (smash_context [] md.(ind_params))
   (uniform_constructor_source kn md i body cd) T.
Proof.
 destruct (on_ctype checked) as [_ [s [typed _]]].
 rw checked.(cstr_eq) in typed.
 destruct (it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ typed) as [T tail].
 exists (expand_lets md.(ind_params) T).
 pose proof (nested_expand_lets_typed (wfΣ := formed) md.(ind_params) [] _ _ tail) as expanded.
 rw /app_context app_nil_r in expanded. exact expanded.
Qed.

Lemma declaration_uniform_translated_bodies kn md raw
 (translated:trans_minductive_body kn md=Some raw):
 All2 (fun body result=>trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) body=Some result) md.(ind_bodies) raw.(Ast.Env.ind_bodies).
Proof.
 unfold trans_minductive_body in translated.
 destruct(map_option_out _)as[bodies|]eqn:found;cbn in translated;
   inversion translated;subst.
 exact(All2_map_left_inv (map_option_Some _ _ _ found)).
Qed.

Lemma declaration_uniform_translated_constructors kn ninds npars u body raw
 (translated:trans_one_ind_body kn ninds npars u body=Some raw):
 raw.(Ast.Env.ind_ctors)=map(trans_constructor_body kn ninds npars u) body.(ind_ctors).
Proof.
 unfold trans_one_ind_body in translated. destruct body.(ind_kelim);
   cbn in translated;inversion translated;reflexivity.
Qed.
