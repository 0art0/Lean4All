(* Distributed under the terms of the MIT license. *)
(** Instantiating case metadata in the direct Template checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICCtxInst
  PCUICContextSubst PCUICSigmaCalculus PCUICUnivSubst PCUICCumulativitySpec
  PCUICEquality PCUICCaseInstantiation PCUICAnnotatedBeta PCUICWeakeningEnvTyp PCUICAnnotatedCumulTyping
  PCUICGlobalEnv PCUICAnnotatedTypingUnique PCUICBranchInstantiation PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv PCUICNormalForms
  PCUICNormalSound PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.Template Require AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionBlock TemplateConversionEnvironment TemplateConversionInference
  TemplateConversionInferenceSoundness TemplateConversionHeadReduction TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_erased_predicate (p : predicate term) : Ast.predicate Ast.term :=
  {| Ast.puinst := p.(puinst); Ast.pparams := map trans p.(pparams);
     Ast.pcontext := map decl_name p.(pcontext); Ast.preturn := trans p.(preturn) |}.

Definition template_erased_branch (br : branch term) : Ast.branch Ast.term :=
  {| Ast.bcontext := map decl_name br.(bcontext); Ast.bbody := trans br.(bbody) |}.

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

Lemma template_translated_relevance kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_relevance) = id.(ind_relevance).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro computed. inversion computed. reflexivity.
Qed.

Lemma template_translated_elimination kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  id.(ind_kelim) = Some raw.(Ast.Env.ind_kelim).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro computed. inversion computed. reflexivity.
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

Theorem template_fields_context_trans ind md cd rawmd inst params names
  (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
  (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance inst md.(ind_params))))
  (names_length : #|names| = #|cd.(cstr_args)|) :
  template_fields_context ind inst rawmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (map trans params) names =
  Some (trans_local (map2 set_binder_name names
    (inst_case_context params inst (cstr_branch_context ind md cd)))).
Proof.
  unfold template_fields_context, template_parameter_values.
  rw (template_translated_parameters _ _ _ block) -trans_local_subst_instance
    (template_context_values_typed parameters) trans_local_length.
  rw (template_constructor_fields_restored ind inst md rawmd cd block consistent).
  rw -trans_subst_context.
  pose proof (sub := ctx_inst_context_subst parameters).
  rw (context_subst_subst_extended_subst _ _ _ sub).
  rw subst_context_map_subst_expand_lets.
  - pose proof (size := ctx_inst_length parameters).
    rw context_assumptions_rev in size. rw List.length_rev. exact (eq_sym size).
  - rw -subst_instance_expand_lets_ctx.
    apply template_context_names_trans.
    now rw inst_case_context_length cstr_branch_context_length.
Qed.

Corollary template_fields_context_branch ind md cd rawmd p br
  (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd)) :
  template_fields_context ind p.(puinst) rawmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (map trans p.(pparams)) (map decl_name br.(bcontext)) =
  Some (trans_local (inst_case_branch_context p br)).
Proof.
  rw (template_fields_context_trans _ _ _ _ _ _ _ block consistent parameters).
  - rw length_map (All2_length shape) cstr_branch_context_length. reflexivity.
  - change (Some (trans_local (case_branch_context ind md p (forget_types br.(bcontext)) cd)) =
      Some (trans_local (inst_case_branch_context p br))).
    now rw (case_branch_context_eq shape).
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

(** The runtime materializes field lets in its substitution; [iota_red]
    expands them in the body first. Both compute exactly the same raw term. *)
Theorem template_iota_substitution npars p br args
  (arity : #|args| = (npars + context_assumptions br.(bcontext))%nat) :
  {values : list term &
    (template_context_values (trans_local (inst_case_branch_context p br))
      (map trans (skipn npars args)) = Some (map trans values)) *
    (Ast.subst0 (map trans values) (trans br.(bbody)) = trans (iota_red npars p args br))}.
Proof.
  assert (count : context_assumptions (List.rev (inst_case_branch_context p br)) = #|skipn npars args|).
  { rw context_assumptions_rev /inst_case_branch_context inst_case_context_assumptions length_skipn. lia. }
  destruct (make_context_subst_context_assumptions (List.rev (inst_case_branch_context p br))
    (skipn npars args) [] count) as [values computed].
  exists values. split.
  - now rw template_context_values_trans computed.
  - rw -trans_subst. f_equal.
    pose proof (substitution := make_context_subst_spec _ _ _ computed).
    rw List.rev_involutive in substitution.
    exact (context_subst_subst_expand_lets _ _ _ _ _ substitution).
Qed.

Lemma template_make_projections_trans ci c p bctx ctx ctx_args :
  template_make_projections ci (template_erased_predicate p) (trans c)
    (map decl_name bctx) #|ctx| (trans_local ctx_args) =
  map trans (make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
    c p.(pparams) p.(pindices) p.(puinst) p.(pcontext) bctx ctx ctx_args).
Proof.
  induction ctx_args as [|[na [body|] A sd] ctx_args ih]; [reflexivity| |].
  - cbn [template_make_projections make_projections trans_local trans_decl]. exact ih.
  - cbn [template_make_projections make_projections trans_local trans_decl map]. cbn.
    rw ih. cbn [map trans template_erased_predicate].
    rw trans_lift trans_subst trans_expand_lets trans_local_length length_map.
    unfold template_expand_lets. now rw trans_local_length.
Qed.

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

Lemma template_constraint_instance_eqb constraints inst inst' :
  (template_constraint_universes constraints).(template_instance_compare) inst inst' =
  Some (normal_form_eqb constraints (normal_instance inst) (normal_instance inst')).
Proof.
  change (Some (forallb2 (normal_universe_eqb constraints) inst inst') =
    Some (normal_form_eqb constraints (normal_instance inst) (normal_instance inst'))).
  f_equal. induction inst as [|u us ih] in inst' |- *; destruct inst' as [|v vs]; cbn; try reflexivity.
  now rw ih.
Qed.

(** Well-typed iota redexes always pass the constraint-aware instance test. *)
Lemma template_iota_instance_agreement {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ ci p brs k inst args T}
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T) :
  (template_constraint_universes Σ).(template_instance_compare) inst p.(puinst) = Some true.
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
  destruct (inversion_tConstruct_decl scrutinee) as [md' [id' [cd [constructor consistent]]]].
  destruct (ComputationalSoundness.typing_principal scrutinee) as [A [head [principal chain]]].
  pose proof (shape := head_type_unique wfΣ head
    (head_Construct Σ Γ ci.(ci_ind) k inst args md' id' cd constructor)).
  rw shape /cstr_node_type in principal, chain.
  destruct (annotated_typing_boundary principal) as [sleft sorted_left].
  destruct (annotated_typing_boundary scrutinee) as [sright sorted_right].
  pose proof (converted := ComputationalSoundness.chain_comparison_at_sort wfΣ chain sorted_left).
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ sorted_left sorted_right converted)
    as [md0 [id0 [declared0 [cu [cu' [instances arguments]]]]]].
  change (Some (forallb2 (normal_universe_eqb Σ) inst p.(puinst)) = Some true). f_equal.
  clear -instances. induction instances; cbn; [reflexivity|].
  apply andb_true_iff. split; [now apply normal_universe_eqb_spec|exact IHinstances].
Qed.

Corollary template_iota_reduction_sound {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ ci p brs k inst args T md id br}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (branch : nth_error brs k = Some br)
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T) :
  cumulSpec0 typing Σ Γ Conv (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs)
    (iota_red ci.(ci_npar) p args br) T.
Proof.
  pose proof (instances := template_iota_instance_agreement wfΣ hInj typed).
  rw template_constraint_instance_eqb in instances. injection instances as instances.
  exact (ComputationalSoundness.iota_step_comparison_injective wfΣ hInj
    declared relevant branch arity instances typed).
Qed.

Section IotaSimulation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

Theorem template_case_step_iota reduce sort_of infer compare
  {Γ ci p c brs md id cd br k inst args}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (constructor : nth_error id.(ind_ctors) k = Some cd)
  (branch : nth_error brs k = Some br)
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (instances : universes.(template_instance_compare) inst p.(puinst) = Some true)
  (exposed : reduce (trans_local Γ) (trans c) = Some (trans (tConstruct ci.(ci_ind) k inst args))) :
  template_case_step declarations universes reduce sort_of infer compare (trans_local Γ)
    ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
  reduce (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br)).
Proof.
  destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
  unfold template_case_step. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) relevant.
  rw exposed. cbn [trans].
  rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
  cbn [template_erased_predicate]. rw ReflectEq.eqb_refl instances nth_error_map branch /=.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map constructor /=.
  change (match template_fields_context ci.(ci_ind) p.(puinst) rawmd
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (map trans p.(pparams)) (map decl_name br.(bcontext)) with
  | Some fields => match template_context_values fields (skipn ci.(ci_npar) (map trans args)) with
    | Some values => reduce (trans_local Γ) (Ast.subst0 values (trans br.(bbody)))
    | None => None end
  | None => None end = reduce (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))).
  rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape) -map_skipn.
  destruct (template_iota_substitution ci.(ci_npar) p br args arity) as [values [computed reduct]].
  now rw computed /= reduct.
Qed.

Corollary template_iota_eventually
  {Γ ci p c brs md id cd br k inst args} result
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (constructor : nth_error id.(ind_ctors) k = Some cd)
  (branch : nth_error brs k = Some br)
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (instances : universes.(template_instance_compare) inst p.(puinst) = Some true) :
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans c) = Some (trans (tConstruct ci.(ci_ind) k inst args))) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (iota_red ci.(ci_npar) p args br)) = Some result) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tCase ci p c brs)) = Some result).
Proof.
  intros exposed reduced.
  destruct (eventually_pair _ _ exposed reduced) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [head continuation].
  change (template_whnf declarations universes (S fuel) (trans_local Γ)
    (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) = Some result).
  rw template_whnf_case_next.
  rw (template_case_step_iota _ _ _ _ declared relevant constructor branch shape consistent parameters arity instances head).
  exact continuation.
Qed.
End IotaSimulation.

(** The case typing supplies the parameter substitution, constructor lookup
    and branch cache used above. Only normalization of the reduct remains. *)
Theorem template_typed_iota_with_instances_eventually {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison)
  {Γ ci p brs md id br k inst args T} result
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (branch : nth_error brs k = Some br)
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T)
  (instances : universes.(template_instance_compare) inst p.(puinst) = Some true) :
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (iota_red ci.(ci_npar) p args br)) = Some result) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs)) = Some result).
Proof.
  intro reduced.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
  assert (same : md0 = md /\ id0 = id).
  { pose proof actual as left. pose proof declared as right.
    unshelve eapply declared_inductive_to_gen in left; tea.
    unshelve eapply declared_inductive_to_gen in right; tea.
    exact (declared_inductive_inj right left). }
  destruct same as [-> ->].
  destruct (inversion_tConstruct_decl scrutinee) as [md0 [id0 [cd [constructor consistent0]]]].
  assert (same : md0 = md /\ id0 = id).
  { pose proof (proj1 constructor) as left. pose proof declared as right.
    unshelve eapply declared_inductive_to_gen in left; tea.
    unshelve eapply declared_inductive_to_gen in right; tea.
    exact (declared_inductive_inj right left). }
  destruct same as [-> ->].
  pose proof (parameters := template_case_parameters wfΣ declared side).
  assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
  { destruct side. assumption. }
  destruct branches as [size branches].
  pose proof (shape := (All2i_nth_error branches (proj2 constructor) branch).1).
  refine (template_iota_eventually wfΣ translated universes result declared relevant
    (proj2 constructor) branch shape consistent parameters arity instances _ reduced).
  exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_constructor.
Qed.

Theorem template_typed_iota_eventually {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  {Γ ci p brs md id br k inst args T} result
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (branch : nth_error brs k = Some br)
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T) :
  eventually (fun fuel => template_whnf declarations (template_constraint_universes Σ) fuel (trans_local Γ)
    (trans (iota_red ci.(ci_npar) p args br)) = Some result) ->
  eventually (fun fuel => template_whnf declarations (template_constraint_universes Σ) fuel (trans_local Γ)
    (trans (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs)) = Some result).
Proof.
  exact (template_typed_iota_with_instances_eventually wfΣ hInj translated
    (template_constraint_universes Σ) result declared relevant branch arity typed
    (template_iota_instance_agreement wfΣ hInj typed)).
Qed.
