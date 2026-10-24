(* Distributed under the terms of the MIT license. *)
(** Case-field reconstruction and substitution for symbolic parameters.
    Counts and abstract-universe reconstruction suffice; no typing assumption
    is imposed on parameters containing temporary marker heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICContextSubst PCUICCaseInstantiation PCUICUnivSubst PCUICPositivityReduction PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateBlockReadback TemplateDirectPositivity.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionHeadReduction TemplateConversionCase.
Local Open Scope type_scope.
Lemma nested_template_constructor_fields_restored ind inst md raw cd
 (translated:trans_minductive_body ind.(inductive_mind) md=Some raw)
 (identity:subst_instance inst (abstract_ind_instance md)=inst) :
 template_subst_context (template_inductive_subst ind inst raw) #|md.(ind_params)|
 (TemplateBasicAst.map_context (subst_instance inst)
  (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) cd).(Ast.Env.cstr_args)) =
 trans_local (subst_instance inst cd.(cstr_args)).
Proof.
 unfold template_inductive_subst.
 fold (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)).
 rw template_subst_block_context (template_translated_block_length _ _ _ translated).
 rw -{1}identity -template_name_block_context_instance.
 destruct (translated_constructor_naming ind.(inductive_mind) #|md.(ind_bodies)|
    #|md.(ind_params)| (abstract_ind_instance md) cd) as [fields rest].
 rw fields. now rw trans_local_subst_instance.
Qed.
Theorem nested_template_fields_context_trans ind md cd rawmd inst params names
 (block:trans_minductive_body ind.(inductive_mind) md=Some rawmd)
 (identity:subst_instance inst (abstract_ind_instance md)=inst)
 (parameter_count:#|params|=context_assumptions md.(ind_params))
 (names_length:#|names|= #|cd.(cstr_args)|) :
 template_fields_context ind inst rawmd
 (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) cd) (map trans params) names =
 Some(trans_local(map2 set_binder_name names
  (inst_case_context params inst (cstr_branch_context ind md cd)))).
Proof.
 assert (count:context_assumptions (List.rev (subst_instance inst md.(ind_params)))= #|params|).
 { now rw context_assumptions_rev context_assumptions_subst_instance parameter_count. }
 destruct (make_context_subst_context_assumptions _ params [] count) as [values computed].
 pose proof (make_context_subst_spec _ _ _ computed) as sub. rw List.rev_involutive in sub.
 unfold template_fields_context,template_parameter_values.
 rw (template_translated_parameters _ _ _ block) -trans_local_subst_instance
    template_context_values_trans computed /= trans_local_length.
 rw (nested_template_constructor_fields_restored _ _ _ _ _ block identity).
 rw -trans_subst_context.
 rw (context_subst_subst_extended_subst _ _ _ sub).
 rw subst_context_map_subst_expand_lets.
 - now rw List.length_rev context_assumptions_subst_instance parameter_count.
 - rw -subst_instance_expand_lets_ctx.
   apply template_context_names_trans. now rw inst_case_context_length cstr_branch_context_length.
Qed.

Lemma nested_make_context_subst_names Γ names args values :
 #|names|= #|Γ| ->
 make_context_subst (map2 set_binder_name names Γ) args values = make_context_subst Γ args values.
Proof.
 induction Γ as [|[na [body|] A s] Γ ih] in names,args,values |- *;
 destruct names; cbn; intros count; try discriminate; try reflexivity.
 - apply ih. lia.
 - destruct args; cbn; [reflexivity|apply ih; lia].
Qed.
Lemma nested_map2_rev {A B C} (F:A->B->C) xs ys :
 #|xs|= #|ys| -> List.rev (map2 F xs ys) = map2 F (List.rev xs) (List.rev ys).
Proof.
 induction xs as [|a xs ih] in ys |- *; destruct ys as [|b ys]; cbn;
 intros count; try discriminate; try reflexivity.
 rw map2_app; try (rw !List.length_rev; cbn; lia).
 all: try reflexivity.
 rw (ih ys ltac:(lia)). reflexivity.
Qed.
Lemma nested_context_values_names Γ names args :
 #|names|= #|Γ| ->
 template_context_values (trans_local(map2 set_binder_name names Γ)) (map trans args) =
 template_context_values (trans_local Γ) (map trans args).
Proof.
 intro count. rw !template_context_values_trans.
 rw (nested_map2_rev _ _ _ count).
 rw nested_make_context_subst_names; [now rw !List.length_rev|reflexivity].
Qed.

Lemma nested_declared_iota_substitution ind md cd npars p args br names
 (arity:#|args|=(npars+context_assumptions cd.(cstr_args))%nat)
 (names_length:#|names|= #|cd.(cstr_args)|) :
 {values : list term &
  (template_context_values
    (trans_local(map2 set_binder_name names
      (pre_case_branch_context_gen ind md cd p.(pparams) p.(puinst))))
    (map trans (skipn npars args))=Some(map trans values)) *
  (Ast.subst0 (map trans values) (trans br.(bbody)) =
    trans(positivity_iota_red ind md cd npars p args br))}.
Proof.
 set (Δ:=pre_case_branch_context_gen ind md cd p.(pparams) p.(puinst)).
 assert (count:context_assumptions(List.rev Δ)= #|skipn npars args|).
 { unfold Δ,pre_case_branch_context_gen.
   rw context_assumptions_rev inst_case_context_assumptions cstr_branch_context_assumptions length_skipn.
   lia. }
 destruct(make_context_subst_context_assumptions (List.rev Δ) (skipn npars args) [] count)
   as [values computed].
 assert (names_count:#|names|= #|Δ|).
 { unfold Δ,pre_case_branch_context_gen. now rw inst_case_context_length cstr_branch_context_length. }
 exists values. split.
 - rw nested_context_values_names; [exact names_count|].
   now rw template_context_values_trans computed.
 - unfold positivity_iota_red. rw -trans_subst. f_equal.
   pose proof(make_context_subst_spec _ _ _ computed) as sub. rw List.rev_involutive in sub.
   exact(context_subst_subst_expand_lets _ _ _ _ _ sub).
Qed.

Lemma nested_declared_iota_trans declarations ci p args brs md body cd br k rawmd rawbody
 (block:trans_minductive_body ci.(ci_ind).(inductive_mind) md=Some rawmd)
 (translated_body:trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
    #|md.(ind_params)| (abstract_ind_instance md) body=Some rawbody)
 (lookup:template_inductive declarations ci.(ci_ind)=Some(rawmd,rawbody))
 (constructor:nth_error body.(ind_ctors) k=Some cd)
 (branch:nth_error brs k=Some br)
 (identity:subst_instance p.(puinst) (abstract_ind_instance md)=p.(puinst))
 (parameters:#|p.(pparams)|=context_assumptions md.(ind_params))
 (arity:#|args|=(ci.(ci_npar)+context_assumptions cd.(cstr_args))%nat)
 (names:#|br.(bcontext)|= #|cd.(cstr_args)|) :
 direct_positivity_iota declarations ci (template_erased_predicate p)
   (map trans args) (map template_erased_branch brs) k =
 Some(trans(positivity_iota_red ci.(ci_ind) md cd ci.(ci_npar) p args br)).
Proof.
 unfold direct_positivity_iota. rw lookup /= nth_error_map branch /=.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ translated_body) nth_error_map constructor /=.
 change (match template_fields_context ci.(ci_ind) p.(puinst) rawmd
   (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) cd) (map trans p.(pparams)) (map decl_name br.(bcontext)) with
 | Some fields => match template_context_values fields (skipn ci.(ci_npar) (map trans args)) with
   | Some values => Some(Ast.subst0 values (trans br.(bbody))) | None=>None end
 | None=>None end = Some(trans(positivity_iota_red ci.(ci_ind) md cd ci.(ci_npar) p args br))).
 rw (nested_template_fields_context_trans ci.(ci_ind) md cd rawmd p.(puinst) p.(pparams) (map decl_name br.(bcontext)) block identity parameters ltac:(now rw length_map)) -map_skipn.
 destruct(nested_declared_iota_substitution ci.(ci_ind) md cd ci.(ci_npar) p args br
   (map decl_name br.(bcontext)) arity ltac:(now rw length_map)) as [values [computed erased]].
 now rw computed /= erased.
Qed.
