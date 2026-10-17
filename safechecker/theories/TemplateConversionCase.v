(* Distributed under the terms of the MIT license. *)
(** Instantiating case metadata in the direct Template checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICCtxInst
  PCUICContextSubst PCUICSigmaCalculus PCUICUnivSubst PCUICCumulativitySpec
  PCUICCaseInstantiation PCUICAnnotatedBeta PCUICWeakeningEnvTyp PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.Template Require AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionEnvironment TemplateConversionInference
  TemplateConversionInferenceSoundness TemplateConversionHeadReduction TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_erased_predicate (p : predicate term) : Ast.predicate Ast.term :=
  {| Ast.puinst := p.(puinst); Ast.pparams := map trans p.(pparams);
     Ast.pcontext := map decl_name p.(pcontext); Ast.preturn := trans p.(preturn) |}.

Lemma template_translated_parameters kn md raw :
  trans_minductive_body kn md = Some raw ->
  raw.(Ast.Env.ind_params) = trans_local md.(ind_params).
Proof.
  unfold trans_minductive_body. destruct (map_option_out _) as [bodies|]; [|discriminate].
  intro found. inversion found. reflexivity.
Qed.

Lemma template_translated_indices kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_indices) = trans_local id.(ind_indices).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro found. inversion found. reflexivity.
Qed.

Section Instantiation.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.

(** The runtime materializes parameter lets. The kernel instead expands
    those lets before substituting the assumption arguments. The contexts
    are equal, including when either telescope contains definitions. *)
Theorem template_indices_context_trans kn md id rawmd rawid inst params
  (block : trans_minductive_body kn md = Some rawmd)
  (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
  (arguments : ctx_inst (typing Σ) Γ params (List.rev (subst_instance inst md.(ind_params)))) :
  template_indices_context inst rawmd rawid (map trans params) =
    Some (trans_local (inst_case_context params inst (expand_lets_ctx md.(ind_params) id.(ind_indices)))).
Proof.
  unfold template_indices_context, template_parameter_values.
  rw (template_translated_parameters _ _ _ block) (template_translated_indices _ _ _ _ _ _ body).
  rw -!trans_local_subst_instance (template_context_values_typed arguments).
  rw -trans_subst_context. f_equal.
  pose proof (sub := ctx_inst_context_subst arguments).
  rw (context_subst_subst_extended_subst _ _ _ sub).
  rw subst_context_map_subst_expand_lets.
  - pose proof (size := ctx_inst_length arguments).
    rw context_assumptions_rev in size. rw List.length_rev. exact (eq_sym size).
  - unfold inst_case_context. now rw subst_instance_expand_lets_ctx.
Qed.

Theorem template_motive_apply_trans kn md id rawmd rawid p indices c
  (block : trans_minductive_body kn md = Some rawmd)
  (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
  (parameters : ctx_inst (typing Σ) Γ p.(pparams)
    (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (arguments : ctx_inst (typing Σ) Γ indices
    (List.rev (inst_case_context p.(pparams) p.(puinst)
      (expand_lets_ctx md.(ind_params) id.(ind_indices))))) :
  template_motive_apply rawmd rawid (template_erased_predicate p) (map trans indices) (trans c) =
    Some (trans (subst0 (c :: ctx_inst_sub arguments) p.(preturn))).
Proof.
  unfold template_motive_apply. cbn [template_erased_predicate].
  rw (template_indices_context_trans _ _ _ _ _ _ _ block body parameters).
  rw (template_context_values_typed arguments).
  rw trans_subst. reflexivity.
Qed.
Lemma template_motive_apply_substitution kn md id rawmd rawid p indices c σ
  (block : trans_minductive_body kn md = Some rawmd)
  (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
  (parameters : ctx_inst (typing Σ) Γ p.(pparams)
    (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (arguments : context_subst (inst_case_context p.(pparams) p.(puinst)
      (expand_lets_ctx md.(ind_params) id.(ind_indices))) indices σ) :
  template_motive_apply rawmd rawid (template_erased_predicate p) (map trans indices) (trans c) =
    Some (trans (subst0 (c :: σ) p.(preturn))).
Proof.
  unfold template_motive_apply. cbn [template_erased_predicate].
  rw (template_indices_context_trans _ _ _ _ _ _ _ block body parameters).
  rw template_context_values_trans.
  assert (computed : make_context_subst
    (List.rev (inst_case_context p.(pparams) p.(puinst)
      (expand_lets_ctx md.(ind_params) id.(ind_indices)))) indices [] = Some σ).
  { apply make_context_subst_spec_inv. now rw List.rev_involutive. }
  rw computed /= trans_subst. reflexivity.
Qed.

End Instantiation.

Section TypedMotives.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_case_parameters {Γ ci p ps md id indices}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p)) :
  ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))).
Proof.
  destruct side.
  assert (size : context_assumptions (List.rev (subst_instance p.(puinst) md.(ind_params))) = #|p.(pparams)|).
  { rw context_assumptions_rev context_assumptions_subst_instance.
    rw (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1).
    exact (eq_sym (proj1 wf_pred)). }
  unfold ind_telescope in ind_inst.
  rw subst_instance_app_ctx /app_context rev_app_distr in ind_inst.
  destruct (ctx_inst_app_inv ind_inst) as [parameters rest]. clear rest.
  rw size firstn_app firstn_all Nat.sub_diag /= app_nil_r in parameters.
  exact parameters.
Qed.

(** Motive application computes a typed reduct of the kernel's annotated
    case result. The substitution includes index lets and the self binder. *)
Theorem template_case_motive_sound {Γ ci p c indices ps md id rawmd rawid}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (returned : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps))
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p))
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  {C : term &
    (template_motive_apply rawmd rawid (template_erased_predicate p) (map trans indices) (trans c) = Some (trans C)) *
    cumulSpec0 typing Σ Γ Conv (case_type (case_predicate_context ci.(ci_ind) md id p) p indices c) C (tSort ps)}.
Proof.
  destruct (case_predicate_spine_subst_split (wfΣ := wfΣ)
    (typing_wf_local scrutinee) declared side scrutinee)
    as [na [sd [ty [Δ [σ [context [sub [arguments [subtyped [related instantiated]]]]]]]]]].
  exists (subst0 (c :: σ) p.(preturn)). split.
  - exact (template_motive_apply_substitution _ _ _ _ _ _ _ _ _ block body
      (template_case_parameters declared side) (context_subst_alpha related sub)).
  - apply (case_type_beta (wfΣ := wfΣ) declared returned side scrutinee).
    rw context. now constructor.
Qed.
End TypedMotives.

Section CaseReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

Theorem template_case_reader_complete_at_indices {Γ ci p c brs indices ps md id C}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (returned : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps))
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p))
  (branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs)
  (sorted : typing Σ Γ (case_type (case_predicate_context ci.(ci_ind) md id p) p indices c) (tSort ps)) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans c) = Some (trans C)) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))) ->
  template_reader_complete Σ declarations universes Γ (tCase ci p c brs).
Proof.
  intros read expose.
  destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
  destruct (template_case_motive_sound wfΣ declared returned scrutinee side block body)
    as [R [computed converted]].
  exists R. split.
  - eapply type_Cumul.
    + exact (type_Case Σ Γ ci p c brs indices ps md id declared returned scrutinee side branches sorted).
    + exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
    + exact converted.
  - destruct (eventually_pair _ _ read expose) as [bound complete].
    exists (S bound). intros [|fuel] enough; [lia|].
    destruct (complete fuel ltac:(lia)) as [read_c exposed].
    rw template_infer_next /template_infer_step /= read_c exposed.
    change ((let '(head,args) := AstUtils.decompose_app
        (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(puinst)) (map trans (p.(pparams) ++ indices))) in
      match head with
      | Ast.tInd ind _ => if eqb ind ci.(ci_ind) then
          match template_inductive declarations ind with
          | Some (md,id) => template_motive_apply md id (template_erased_predicate p)
              (skipn ci.(ci_npar) args) (trans c)
          | None => None end
        else None
      | _ => None end) = Some (trans R)).
    rw (AstUtils.decompose_app_mkApps (Ast.tInd ci.(ci_ind) p.(puinst)) _ eq_refl).
    rw ReflectEq.eqb_refl lookup.
    assert (count : #|p.(pparams)| = ci.(ci_npar)).
    { destruct side. exact (eq_trans (proj1 wf_pred) eq_npars). }
    rw -count -map_skipn skipn_app skipn_all Nat.sub_diag /=.
    exact computed.
Qed.
End CaseReaders.
