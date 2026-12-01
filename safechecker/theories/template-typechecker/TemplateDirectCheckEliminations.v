From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes Reflect.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICEquality PCUICCases PCUICInstDef PCUICCtxInst PCUICContextSubst PCUICSubstitution PCUICCaseInstantiation PCUICConversionBoundary PCUICLiftSubst PCUICAnnotatedSpine PCUICWfUniverses PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICPrimitiveFree.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICAlphaCase PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateBidirectional TemplateCaseTyping TemplateCheckCompleteness PCUICCaseParameters TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts TemplateAnnotationSearch TemplateConversionSimulations TemplateRecursiveTyping.
From Stdlib Require ssreflect ssrbool Lia.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp PCUICRenameTyp PCUICWeakeningEnvTyp.
From Partial Require Util Partial.
From Equations Require Equations.

(** * TemplateDirectCheckCaseShape *)
(** * Template case metadata checks *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes Reflect.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICEquality PCUICCases PCUICInstDef.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICConstructorObserver.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Lemma direct_relevance_eqb (a b : aname) :
  eqb a.(binder_relevance) b.(binder_relevance) = eqb_binder_annot a b.
Proof. destruct a as [a [|]], b as [b [|]]; reflexivity. Qed.

Definition direct_case_names (names : list aname) (Γ : Ast.Env.context) :=
  forallb2 (fun na d => eqb na.(binder_relevance) d.(TemplateBasicAst.decl_name).(binder_relevance)) names Γ.

Lemma direct_case_names_certificate names Γ :
  direct_case_names names (trans_local Γ) = true ->
  eq_context_upto_names (map2 set_binder_name names Γ) Γ *
  (forget_types (map2 set_binder_name names Γ) = names).
Proof.
  induction Γ as [|[na body A s] Γ ih] in names |- *; destruct names as [|name names];
    cbn [direct_case_names trans_local map trans_decl map2 forallb2]; try discriminate.
  - intros _. split; reflexivity.
  - intro checked.
    pose proof (one := andb_prop _ _ checked).
    pose proof (relevance := (proj1 one)). apply eqb_eq in relevance.
    destruct (ih names (proj2 one)) as [cache erased]. split.
    + constructor; [destruct body; constructor; exact relevance|exact cache].
    + change (name :: forget_types (map2 set_binder_name names Γ) = name :: names).
      now rw erased.
Qed.

Definition direct_case_shape ci (md : Ast.Env.mutual_inductive_body)
    (id : Ast.Env.one_inductive_body) (p : Ast.predicate Ast.term) s : bool :=
  (md.(Ast.Env.ind_npars) =? ci.(ci_npar)) &&
  (List.length p.(Ast.pparams) =? md.(Ast.Env.ind_npars)) &&
  direct_case_names p.(Ast.pcontext)
    (Ast.Env.vass (mkBindAnn nAnon id.(Ast.Env.ind_relevance)) (Ast.tSort s) :: id.(Ast.Env.ind_indices)) &&
  is_allowed_elimination id.(Ast.Env.ind_kelim) s &&
  eqb (relevance_of_sort s) ci.(ci_relevance) &&
  (match md.(Ast.Env.ind_finite) with CoFinite => false | _ => true end) &&
  negb (template_eta_record id).

Lemma direct_case_names_trans names Γ :
  direct_case_names names (trans_local Γ) =
    forallb2 eqb_binder_annot names (forget_types Γ).
Proof.
  induction Γ as [|[na body A s] Γ ih] in names |- *;
    destruct names; cbn [direct_case_names trans_local map forget_types forallb2]; auto.
  cbn [trans_decl TemplateBasicAst.decl_name decl_name eqb_binder_annot].
  unfold direct_case_names, trans_local, forget_types in ih. rw ih direct_relevance_eqb. reflexivity.
Qed.

Lemma direct_predicate_names_certificate ind md id raw names s kn n npars inst
    (translated : trans_one_ind_body kn n npars inst id = Some raw)
    (checked : direct_case_names names
      (Ast.Env.vass (mkBindAnn nAnon raw.(Ast.Env.ind_relevance)) (Ast.tSort s) :: raw.(Ast.Env.ind_indices)) = true) :
  eq_context_upto_names (map2 set_binder_name names (ind_predicate_context ind md id))
    (ind_predicate_context ind md id) *
  (forget_types (map2 set_binder_name names (ind_predicate_context ind md id)) = names).
Proof.
  apply direct_case_names_certificate. rw direct_case_names_trans.
  rw /ind_predicate_context /forget_types /=.
  change (forallb2 eqb_binder_annot names
    (mkBindAnn (nNamed id.(ind_name)) id.(ind_relevance) ::
      forget_types (expand_lets_ctx md.(ind_params) id.(ind_indices))) = true).
  rw observer_expand_lets_context_names.
  rw (template_translated_indices _ _ _ _ _ _ translated)
    (template_translated_relevance _ _ _ _ _ _ translated) in checked.
  destruct names as [|na names]; [discriminate|].
  cbn [direct_case_names forallb2 Ast.Env.vass TemplateBasicAst.decl_name] in checked.
  change ((binder_relevance na == id.(ind_relevance)) &&
    direct_case_names names (trans_local id.(ind_indices)) = true) in checked.
  rw direct_case_names_trans in checked.
  cbn [forallb2]. rw -direct_relevance_eqb. exact checked.
Qed.

Lemma direct_case_names_relation names Γ :
  direct_case_names names (trans_local Γ) = true ->
  Forall2 (fun na d => eq_binder_annot na d.(decl_name)) names Γ.
Proof.
  induction Γ as [|[na body A s] Γ ih] in names |- *; destruct names;
    cbn [direct_case_names trans_local map forallb2]; try discriminate.
  - constructor.
  - intro checked. pose proof (both := andb_prop _ _ checked).
    constructor; [apply eqb_eq; exact (proj1 both)|exact (ih _ (proj2 both))].
Qed.

Lemma direct_translated_finite kn md raw :
  trans_minductive_body kn md = Some raw -> raw.(Ast.Env.ind_finite) = md.(ind_finite).
Proof.
  unfold trans_minductive_body. destruct (map_option_out _); [|discriminate].
  intro translated. inversion translated. reflexivity.
Qed.

Import TemplateBidirectional.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Lemma direct_case_shape_sound {cf : checker_flags} {Σ : global_env_ext}
    ci md id rawmd rawid p
    (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
    (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id)) :
  direct_case_shape ci rawmd rawid (template_erased_predicate p) p.(psort) = true ->
  case_annotation_constraints (Σ := Σ) ci p p.(psort) md id p.(pindices).
Proof.
  unfold direct_case_shape. move/andP=> [remaining eta].
  move/andP: remaining=> [remaining finite].
  move/andP: remaining=> [remaining relevance].
  move/andP: remaining=> [remaining elimination].
  move/andP: remaining=> [remaining names].
  move/andP: remaining=> [npars count].
  rw (template_translated_npars _ _ _ block) in npars, count.
  apply Nat.eqb_eq in npars, count.
  cbn [template_erased_predicate Ast.pparams] in count. rw length_map in count.
  rw (template_translated_indices _ _ _ _ _ _ body)
    (template_translated_relevance _ _ _ _ _ _ body) in names.
  cbn [template_erased_predicate Ast.pcontext] in names.
  assert (predicate_shape : wf_predicate md id p).
  { split; [exact count|].
    change (direct_case_names (forget_types p.(pcontext))
      (trans_local (vass (mkBindAnn nAnon id.(ind_relevance)) p.(psort) (tSort p.(psort)) :: id.(ind_indices))) = true) in names.
    apply direct_case_names_relation in names.
    inversion names; subst. constructor; assumption. }
  rw (direct_translated_finite _ _ _ block) in finite.
  assert (finite' : isCoFinite md.(ind_finite) = false).
  { destruct md.(ind_finite); cbn in *; congruence. }
  rw (template_translated_eta_record _ _ _ _ _ _ body) in eta.
  apply negb_true_iff in eta. apply eqb_eq in relevance.
  constructor; try assumption; try reflexivity.
  unfold is_allowed_ind_elimination.
  now rw (template_translated_elimination _ _ _ _ _ _ body).
Qed.

Lemma direct_case_names_map_terms names f ctx start :
  direct_case_names names (mapi_rec (fun k d => TemplateBasicAst.map_decl (f k) d) ctx start) =
  direct_case_names names ctx.
Proof.
  induction ctx as [|[na body A] ctx ih] in names, start |- *; destruct names;
    cbn [mapi_rec direct_case_names forallb2 TemplateBasicAst.map_decl TemplateBasicAst.decl_name]; auto.
  unfold direct_case_names in ih. now rw ih.
Qed.

Lemma direct_branch_names_certificate ind md cd names
    (checked : direct_case_names names
      (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).(Ast.Env.cstr_args) = true) :
  (eq_context_upto_names (map2 set_binder_name names (cstr_branch_context ind md cd))
    (cstr_branch_context ind md cd) *
  (forget_types (map2 set_binder_name names (cstr_branch_context ind md cd)) = names)) *
  wf_branch_gen cd names.
Proof.
  cbn [trans_constructor_body Ast.Env.cstr_args] in checked.
  unfold abstract_block_context, mapi in checked.
  rw direct_case_names_map_terms in checked.
  split; [|exact (direct_case_names_relation _ _ checked)].
  apply direct_case_names_certificate. rw direct_case_names_trans.
  unfold cstr_branch_context. rw observer_expand_lets_context_names.
  now rw -direct_case_names_trans.
Qed.

(** * TemplateDirectCheckCaseContext *)
Set Default Goal Selector "1".
(** * Declaration-derived case contexts

    Instantiating the parameters of a telescope's self-application gives the
    canonical inductive head in its index context. This certificate is proved
    directly, without recovering or checking the canonical arguments again. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst PCUICSubstitution PCUICCases PCUICCaseInstantiation PCUICConversionBoundary PCUICLiftSubst PCUICInstDef PCUICAnnotatedSpine PCUICEquality PCUICWfUniverses.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICAlphaCase PCUICConstructorObserver.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateCaseTyping TemplateCheckCompleteness PCUICCaseParameters TemplateConversionFoundations TemplateConversion.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextConversionTyp PCUICWeakeningTyp PCUICRenameTyp PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma direct_context_subst_lifted_arguments Δ args subs n
    (certified : context_subst Δ args subs) :
  map (subst subs n) (to_extended_list_k Δ n) = map (lift0 n) args.
Proof.
  rw -(context_subst_subst_to_extended_list_k certified).
  replace (to_extended_list_k Δ n) with (to_extended_list_k Δ (n + 0)) by now rw Nat.add_0_r.
  rw to_extended_list_k_lift !map_map.
  apply map_ext. intro t. symmetry. now apply commut_lift_subst_rec.
Qed.

Section CaseContexts.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma direct_inductive_parameter_head Γ ind md id u params
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ctx_inst (typing Σ) Γ params (List.rev md.(ind_params)@[u])) :
  Σ ⨾ Γ ,,, inst_case_context params u (expand_lets_ctx md.(ind_params) id.(ind_indices)) ⊢
    tInd ind u (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) params ++
      to_extended_list (expand_lets_ctx md.(ind_params) id.(ind_indices))) :
    tSort id.(ind_sort)@[u].
Proof.
  pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared instance).1).
  pose proof (closed := (conv_boundary_ind_telescope (wfΣ := wfΣ) localenv_nil declared instance).1).
  rw app_context_nil_l in closed.
  pose proof (arguments := ctx_inst_closed_self (wfΣ := wfΣ) closed wfΓ).
  pose proof (head := type_Ind Σ (Γ ,,, ind_telescope md id u) ind u
    (to_extended_list (ind_telescope md id u)) md id boundary declared instance arguments).
  unfold ind_telescope in boundary, head.
  rw subst_instance_app_ctx app_context_assoc in boundary, head.
  pose proof (parameterContext := (All_local_env_app_inv boundary).1).
  pose proof (sub := ctx_inst_subslet (wfΣ := wfΣ) parameterContext parameters).
  pose proof (typed := substitution (wfΣ := wfΣ) sub head).
  cbn [subst] in typed.
  rw /to_extended_list to_extended_list_k_app_ctx map_app Nat.add_0_r in typed.
  rw (direct_context_subst_lifted_arguments _ _ _ _ (ctx_inst_context_subst parameters)) in typed.
  rw (map_subst_to_extended_list_k_lt (ctx_inst_sub parameters)
    (subst_instance u id.(ind_indices)) 0 #|subst_instance u id.(ind_indices)| ltac:(lia)) in typed.
  rw PCUICLiftSubst.map_subst_instance_to_extended_list_k in typed.
  assert (count : context_assumptions md.(ind_params) = #|params|).
  { pose proof (ctx_inst_length parameters) as count.
    now rw context_assumptions_rev context_assumptions_subst_instance in count. }
  rw (subst_context_params_expand_lets_gen u md id.(ind_indices) params (ctx_inst_sub parameters)
    count (ctx_inst_context_subst parameters)) in typed.
  rw expand_lets_ctx_length subst_instance_length in typed |- *.
  rw observer_expand_lets_context_variables.
  exact typed.
Qed.

Lemma direct_predicate_context_wf Γ ind md id u params
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ctx_inst (typing Σ) Γ params (List.rev md.(ind_params)@[u])) :
  wf_local Σ (Γ ,,, inst_case_context params u (ind_predicate_context ind md id)).
Proof.
  exact (recovered_predicate_context_wf wfΣ wfΓ declared instance parameters
    (direct_inductive_parameter_head _ _ _ _ _ _ wfΓ declared instance parameters)).
Qed.
Lemma direct_branch_type_sorting Γ ci md id p i cd br
    (wfΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ci.(ci_ind), i) md id cd)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev md.(ind_params)@[p.(puinst)]))
    (returns : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p ⊢
      p.(preturn) : tSort p.(psort))
    (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    (wfBranch : wf_local Σ
      (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)) :
    Σ ⨾ Γ ,,, (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd).1 ⊢
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd).2 :
      tSort p.(psort).
Proof.
  pose (Δ := case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd).
  pose (nargs := #|cd.(cstr_args)|).
  assert (length : #|Δ| = nargs).
  { unfold Δ. rw (case_branch_context_eq cached) inst_case_branch_context_length.
    pose proof (size := All2_length cached). now rw cstr_branch_context_length in size. }
  pose (indices := map (subst (List.rev p.(pparams)) nargs)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) nargs)
      (map (subst_instance p.(puinst)) cd.(cstr_indices)))).
  assert (conclusion : typing Σ (Γ ,,, Δ)
    (tInd ci.(ci_ind) p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { pose proof (canonical := recovered_branch_conclusion wfΣ wfΓ declared instance parameters).
    eapply context_conversion_typing; [|exact wfBranch|exact canonical].
    apply alpha_names_cc; [|exact wfBranch].
    unfold Δ. rw (case_branch_context_eq cached). now apply inst_case_context_alpha. }
  assert (constructor : typing Σ (Γ ,,, Δ)
    (tConstruct ci.(ci_ind) i p.(puinst)
      (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args)))
    (tInd ci.(ci_ind) p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices))).
  { pose proof (canonical := declared_observer_constructor_with_lets (wfΣ := wfΣ)
      wfΓ declared instance parameters).
    eapply context_conversion_typing; [|exact wfBranch|exact canonical].
    apply alpha_names_cc; [|exact wfBranch].
    unfold Δ. rw (case_branch_context_eq cached). now apply inst_case_context_alpha. }
  pose proof (spine := reconstructed_branch_spine wfΣ (proj1 declared) shape instance cache
    (typing_wf_local returns) wfBranch ltac:(rw length; exact conclusion)
    ltac:(rw length; exact constructor)).
  rw length in spine.
  pose (predctx := case_predicate_context ci.(ci_ind) md id p).
  pose (ptel := lift_context nargs 0 predctx).
  assert (sorted : typing Σ (Γ ,,, predctx) (tSort p.(psort)) (tSort (Sort.super p.(psort)))).
  { apply type_Sort; [exact (typing_wf_local returns)|exact (typing_wf_sort wfΣ returns)]. }
  pose proof (motive := type_annotated_lambda_prod (wfΣ := wfΣ) returns sorted).
  pose proof (motive_type := type_annotated_prod sorted).
  assert (lifted_motive : typing Σ (Γ ,,, Δ)
    (lift0 nargs (case_motive predctx p))
    (it_mkProd_or_LetIn ptel (Sort.super p.(psort)) (tSort p.(psort)))).
  { pose proof (typed := weakening Σ Γ Δ _ _ wfΣ wfBranch motive).
    rw length lift_it_mkProd_or_LetIn in typed. exact typed. }
  assert (lifted_type : typing Σ (Γ ,,, Δ)
    (it_mkProd_or_LetIn ptel (Sort.super p.(psort)) (tSort p.(psort)))
    (tSort (it_sort_of_prod predctx (Sort.super p.(psort))))).
  { pose proof (typed := weakening Σ Γ Δ _ _ wfΣ wfBranch motive_type).
    rw length lift_it_mkProd_or_LetIn in typed. exact typed. }
  exact (type_app_spine_sort (wfΣ := wfΣ) spine lifted_motive lifted_type).
Qed.
Lemma direct_predicate_context_trans {Γ ci p md id rawmd rawid}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (cons : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
 (conv_pctx : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
 (parameters : ctx_inst (typing Σ) Γ p.(pparams)
   (List.rev md.(ind_params)@[p.(puinst)]))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
 template_predicate_context ci rawmd rawid (template_erased_predicate p) =
 Some (trans_local (case_predicate_context ci.(ci_ind) md id p)).
Proof.
 unfold template_predicate_context.
 cbn [template_erased_predicate].
 rw (template_indices_context_trans _ _ _ _ _ _ _ block body parameters).
 unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
 rw inst_case_ind_predicate_context.
 assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
 { pose proof (size := ctx_inst_length parameters).
   now rw context_assumptions_rev context_assumptions_subst_instance in size. }
 rw (case_predicate_head_args count (subst_instance_id_mdecl Σ _ _ cons)).
 change (Ast.pcontext (template_erased_predicate p)) with (map decl_name p.(pcontext)).
 unfold forget_types.
 destruct p.(pcontext) as [|d ctx] eqn:cache.
 - pose proof (size := All2_length conv_pctx). rw ind_predicate_context_length in size. discriminate.
 - cbn [map map2].
   assert (size : #|map decl_name ctx| = #|inst_case_context p.(pparams) p.(puinst) (expand_lets_ctx md.(ind_params) id.(ind_indices))|).
   { rw length_map inst_case_context_length expand_lets_ctx_length.
     pose proof (sizes := All2_length conv_pctx). rw ind_predicate_context_length in sizes. cbn in sizes. lia. }
   rw (template_context_names_trans _ _ size).
   rw template_context_arguments_trans (template_extended_names _ _ _ size).
   rw to_extended_list_k_subst PCUICLiftSubst.map_subst_instance_to_extended_list_k.
   assert (len : #|trans_local (map2 set_binder_name (map decl_name ctx)
       (inst_case_context p.(pparams) p.(puinst) (expand_lets_ctx md.(ind_params) id.(ind_indices))))| =
       #|expand_lets_ctx md.(ind_params) id.(ind_indices)|).
   { rw trans_local_length (template_named_context_length _ _ size) inst_case_context_length. reflexivity. }
   rw len. cbn [trans_local map trans_decl set_binder_name trans].
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst).
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)).
   assert (lifted : map (Ast.lift #|expand_lets_ctx md.(ind_params) id.(ind_indices)| 0)
     (map trans p.(pparams)) = map trans
       (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) p.(pparams))).
   { rw !map_map. apply map_ext. intro a. symmetry. apply trans_lift. }
   rw lifted -map_app. reflexivity.
Qed.

Lemma direct_case_arguments {Γ ind md id u args rawparams rawindices}
    (declared : declared_inductive Σ ind md id)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)))
    (erased : map trans args = rawparams ++ rawindices)
    (count : #|rawparams| = md.(ind_npars)) :
  ∑ params indices,
    ((args = params ++ indices) * (map trans params = rawparams) * (map trans indices = rawindices)) *
    ctx_inst (typing Σ) Γ params (List.rev md.(ind_params)@[u]).
Proof.
  unfold ind_telescope in typed.
  rw subst_instance_app_ctx /app_context rev_app_distr in typed.
  destruct (ctx_inst_app_inv typed) as [parameters rest]. clear rest.
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1) in parameters.
  pose proof (size := ctx_inst_length parameters).
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1) in size.
  assert (parts : map trans (firstn md.(ind_npars) args) ++ map trans (skipn md.(ind_npars) args) = rawparams ++ rawindices).
  { now rw -map_app firstn_skipn. }
  apply app_inj_length_l in parts as [params_erased indices_erased]; [|now rw length_map size count].
  exists (firstn md.(ind_npars) args), (skipn md.(ind_npars) args).
  repeat split; try assumption. now rw firstn_skipn.
Qed.

End CaseContexts.

(** * TemplateDirectCheckCase *)
Set Default Goal Selector "1".
(** * Structural Template case checking

    Inversion indices are explicit. Parameters and indices are checked against
    the inductive telescope before its application is used as an expected type.
    The motive is checked in the declaration-derived context; only then are the
    scrutinee and branches compared with their certified expected types. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes Reflect.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateBidirectional TemplateDirectCheckApplication TemplateDirectCheck.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_case_branch := Ast.branch Ast.term *
  (Ast.Env.context -> Ast.term -> partial (option unit)).

Fixpoint direct_case_branches declarations universes
    `{backend : template_split_driver declarations universes} Γ ci md id p
    (ctors : list Ast.Env.constructor_body) k (inputs : list direct_case_branch) :
    partial (option unit) :=
  match ctors, inputs with
  | [], [] => p_ret (Some tt)
  | cd :: ctors, (br, check_body) :: inputs =>
    if direct_case_names br.(Ast.bcontext) cd.(Ast.Env.cstr_args) then
      match template_branch_application ci md id p cd k br.(Ast.bcontext) with
      | Some (Δ, A) =>
        direct_bind (check_body (Δ ++ Γ) A)
          (fun _ => direct_case_branches declarations universes Γ ci md id p ctors (S k) inputs)
      | None => p_ret None
      end
    else p_ret None
  | _, _ => p_ret None
  end.

Definition direct_case declarations universes
    `{backend : template_split_driver declarations universes} valid_instance Γ ci (p : Ast.predicate Ast.term) c
    (params indices : list direct_argument)
    (infer_motive : Ast.Env.context -> partial (option Ast.term))
    (infer_scrutinee : partial (option Ast.term)) (branches : list direct_case_branch) :
    partial (option Ast.term) :=
  match p.(Ast.pinvert), template_inductive declarations ci.(ci_ind) with
  | Some inversion, Some (md,id) =>
    if valid_instance md.(Ast.Env.ind_universes) p.(Ast.puinst) &&
      (List.length p.(Ast.pparams) =? md.(Ast.Env.ind_npars)) &&
      direct_case_names p.(Ast.pcontext)
        (Ast.Env.vass (mkBindAnn nAnon id.(Ast.Env.ind_relevance)) (Ast.tSort Sort.type0) :: id.(Ast.Env.ind_indices))
    then
      direct_bind (direct_arguments declarations universes Γ
        (template_inductive_telescope p.(Ast.puinst) md id) [] (params ++ indices)) (fun _ =>
      match template_predicate_context ci md id p with
      | Some Δ =>
        direct_bind (direct_sort declarations universes (Δ ++ Γ) (infer_motive (Δ ++ Γ))) (fun s =>
        if direct_case_shape ci md id p s then
          direct_bind (direct_check declarations universes Γ infer_scrutinee
            (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(Ast.puinst)) (p.(Ast.pparams) ++ inversion))) (fun _ =>
          direct_bind (direct_case_branches declarations universes Γ ci md id p id.(Ast.Env.ind_ctors) 0 branches)
            (fun _ => p_ret (template_motive_application ci md id p inversion c)))
        else p_ret None)
      | None => p_ret None
      end)
    else p_ret None
  | _, _ => p_ret None
  end.

Import PCUICCases PCUICCtxInst PCUICEquality PCUICAnnotatedSpine PCUICConversionBoundary.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICRenameTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionFoundations TemplateConversionAgreements TemplateCaseTyping TemplateAnnotationSearch.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Arguments existT {A P}.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_case_branches_correct Γ ci md id p rawmd rawid cds (k : nat) inputs
    (wfΓ : wf_local Σ Γ)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
    (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
    (returns : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p ⊢ p.(preturn) : tSort p.(psort))
    (constructors : forall j cd, nth_error cds j = Some cd -> declared_constructor Σ (ci.(ci_ind), Nat.add k j) md id cd)
    (correct : All (fun i : direct_case_branch => forall Δ, wf_local Σ (Γ ,,, Δ) ->
      direct_check_contract (Σ := Σ) (Γ ,,, Δ) i.1.(Ast.bbody) (i.2 (trans_local (Γ ,,, Δ)))) inputs) :
  exists result,
    direct_case_branches declarations universes (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
      (map (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes)))) cds) k inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ brs,
        (All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs *
         All2 (fun cd br => wf_branch cd br) cds brs) *
        (map template_erased_branch brs = map fst inputs) ∥
    end.
Proof.
  induction cds as [|cd cds ih] in k, inputs, constructors, correct |- *;
    destruct inputs as [|[rawbr infer] inputs]; cbn [map direct_case_branches fst snd];
    try solve [exists None; split; [apply hasdef_ret|exact I]].
  - exists (Some tt). split; [apply hasdef_ret|]. apply sq. exists []. repeat split; constructor.
  - depelim correct.
    destruct (direct_case_names rawbr.(Ast.bcontext)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_instance md.(ind_universes)) cd).(Ast.Env.cstr_args)) eqn:names;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (direct_branch_names_certificate ci.(ci_ind) md cd _ names) as [[cache erased_names] shape].
    pose (br := {| bcontext := map2 set_binder_name rawbr.(Ast.bcontext) (cstr_branch_context ci.(ci_ind) md cd);
      bbody := tRel 0 |}).
    pose proof (parameters := template_case_parameters wfΣ declared side).
    pose proof side as side0. destruct side0 as [_ predicate_shape instance _ predcache _ _ _ _ _ _ _].
    assert (declared_cd : declared_constructor Σ (ci.(ci_ind), k) md id cd).
    { replace k with (Nat.add k 0) by lia. apply constructors. reflexivity. }
    pose proof (wfBranch := recovered_constructor_context_wf wfΣ wfΓ declared_cd instance parameters (br := br) cache).
    pose proof (sorted := direct_branch_type_sorting wfΣ Γ ci md id p k cd br wfΓ declared_cd
      predicate_shape instance predcache parameters returns cache wfBranch).
    pose proof (computed := template_case_branch_application wfΣ declared_cd side block body (br := br) cache).
    change (forget_types br.(bcontext) = rawbr.(Ast.bcontext)) in erased_names.
    change (template_branch_application ci rawmd rawid (template_erased_predicate p)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_instance md.(ind_universes)) cd) k (forget_types br.(bcontext)) = Some (trans_local (inst_case_branch_context p br),
        trans (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2)) in computed.
    rw erased_names -(case_branch_context_eq (p := p) (br := br) cache) in computed.
    rw computed. cbn.
    destruct (d _ wfBranch _ _ sorted) as [[[]|] [checked typed]].
    + rw /trans_local /app_context !map_app in checked.
      destruct typed as [[b [typed erased]]].
      assert (constructors_tail : forall j cd', nth_error cds j = Some cd' ->
        declared_constructor Σ (ci.(ci_ind), Nat.add (S k) j) md id cd').
      { intros j cd' found. replace (Nat.add (S k) j) with (Nat.add k (S j)) by lia. exact (constructors (S j) cd' found). }
      destruct (ih (S k) inputs constructors_tail correct) as [result [tail tail_spec]].
      exists result. split.
      * eapply direct_bind_some; [exact checked|exact tail].
      * destruct result; [|exact I]. destruct tail_spec as [[brs [[conditions shapes] erased_brs]]].
        apply sq. exists ({| bcontext := br.(bcontext); bbody := b |} :: brs).
        split; [split|].
        -- constructor; [split; [exact cache|split; [exact wfBranch|split; assumption]]|exact conditions].
        -- constructor; [change (wf_branch_gen cd (forget_types br.(bcontext))); now rw erased_names|exact shapes].
        -- change ({| Ast.bcontext := forget_types br.(bcontext); Ast.bbody := trans b |} :: map template_erased_branch brs =
          rawbr :: map fst inputs).
          rw erased erased_names erased_brs. now destruct rawbr.
    + rw /trans_local /app_context !map_app in checked.
      exists None. split; [now apply direct_bind_none|exact I].
Qed.

Context (valid_instance : universes_decl -> Instance.t -> bool)
  (valid_instance_spec : forall univs inst,
    valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst).

Theorem direct_case_correct Γ ci rawp rawc params indices motive scrutinee branches
    (wfΓ : wf_local Σ Γ)
    (params_erased : map fst params = rawp.(Ast.pparams))
    (indices_erased : forall inversion, rawp.(Ast.pinvert) = Some inversion -> map fst indices = inversion)
    (arguments_correct : All (fun i : direct_argument =>
      direct_check_contract (Σ := Σ) Γ i.1 i.2) (params ++ indices))
    (motive_correct : forall Δ, wf_local Σ (Γ ,,, Δ) ->
      direct_inference_correct (Σ := Σ) (Γ ,,, Δ) rawp.(Ast.preturn) (motive (trans_local (Γ ,,, Δ))))
    (scrutinee_correct : direct_inference_correct (Σ := Σ) Γ rawc scrutinee)
    (branches_correct : All (fun i : direct_case_branch => forall Δ, wf_local Σ (Γ ,,, Δ) ->
      direct_check_contract (Σ := Σ) (Γ ,,, Δ) i.1.(Ast.bbody) (i.2 (trans_local (Γ ,,, Δ)))) branches) :
  direct_inference_correct (Σ := Σ) Γ (Ast.tCase ci rawp rawc (map fst branches))
    (direct_case declarations universes valid_instance (trans_local Γ) ci rawp rawc params indices motive scrutinee branches).
Proof.
  unfold direct_case.
  destruct (template_inductive declarations ci.(ci_ind)) as [[rmd rid]|] eqn:lookup;
    destruct rawp.(Ast.pinvert) as [inversion|] eqn:inverted;
    try solve [exists None; split; [apply hasdef_ret|exact I]].
  destruct (_ && _ && _) eqn:prechecked;
    [|exists None; split; [apply hasdef_ret|exact I]].
  move/andP: prechecked=> [prechecked names]. move/andP: prechecked=> [valid count].
  destruct (direct_inductive_lookup translated _ _ _ lookup) as [md [id [[declared block] body]]].
  rw (direct_translated_universes _ _ _ block) in valid. apply valid_instance_spec in valid.
  rw (template_translated_npars _ _ _ block) in count. apply Nat.eqb_eq in count.
  pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared valid).1).
  assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (ind_telescope md id rawp.(Ast.puinst)))))).
  { now rw subst_telescope_empty List.rev_involutive. }
  destruct (direct_arguments_correct wfΣ _ _ [] _ wfΔ arguments_correct)
    as [[[]|] [checked_arguments arguments_sound]].
  2: { exists None. split; [|exact I]. apply direct_bind_none.
       rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments. }
  destruct arguments_sound as [[args [typed_args erased_args]]]. rw subst_telescope_empty in typed_args.
  rw map_app params_erased (indices_erased _ eq_refl) in erased_args.
  destruct (direct_case_arguments wfΣ declared typed_args erased_args count)
    as [pars [inds [[[args_split erased_pars] erased_inds] typed_pars]]].
  destruct (direct_predicate_names_certificate ci.(ci_ind) md id rid rawp.(Ast.pcontext) Sort.type0
    _ _ _ _ body names) as [cache erased_names].
  pose (p0 := {| pparams := pars; pindices := inds; psort := Sort.type0; puinst := rawp.(Ast.puinst);
    pcontext := map2 set_binder_name rawp.(Ast.pcontext) (ind_predicate_context ci.(ci_ind) md id);
    preturn := tRel 0 |}).
  pose proof (wfPred := recovered_cached_predicate_context_wf wfΣ
    (direct_predicate_context_wf wfΣ Γ ci.(ci_ind) md id rawp.(Ast.puinst) pars wfΓ declared valid typed_pars) cache).
  change (wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p0)) in wfPred.
  pose proof (computed_context := direct_predicate_context_trans declared (p := p0) valid cache typed_pars block body).
  assert (same_context : template_predicate_context ci rmd rid rawp =
    template_predicate_context ci rmd rid (template_erased_predicate p0)).
  { unfold template_predicate_context. cbn [p0 template_erased_predicate Ast.pparams Ast.puinst Ast.pcontext pparams puinst pcontext].
    unfold forget_types in erased_names. now rw erased_pars erased_names. }
  rw same_context computed_context.
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ (motive_correct _ wfPred))
    as [[s|] [sorted_motive motive_sound]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some.
       - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
       - apply direct_bind_none. rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive. }
  destruct motive_sound as [[P [typed_motive erased_motive]]].
  pose (p := {| pparams := pars; pindices := inds; psort := s; puinst := rawp.(Ast.puinst);
    pcontext := p0.(pcontext); preturn := P |}).
  assert (erased_p : template_erased_predicate p = rawp).
  { unfold template_erased_predicate. cbn [p p0 pparams pindices psort puinst pcontext preturn].
    change (forget_types p0.(pcontext) = rawp.(Ast.pcontext)) in erased_names.
    change ({| Ast.puinst := rawp.(Ast.puinst); Ast.pparams := map trans pars;
      Ast.pcontext := forget_types p0.(pcontext); Ast.preturn := trans P; Ast.pinvert := Some (map trans inds) |} = rawp).
    rw erased_pars erased_names erased_motive erased_inds -inverted. now destruct rawp. }
  destruct (direct_case_shape ci rmd rid rawp s) eqn:shape.
  2: { exists None. split; [|exact I]. eapply direct_bind_some.
       - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
       - eapply direct_bind_some.
         + rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive.
         + rw shape. apply hasdef_ret. }
  assert (annotations : case_annotation_constraints (Σ := Σ) ci p s md id inds).
  { eapply direct_case_shape_sound; [exact block|exact body|exact valid|exact cache|]. now rw erased_p. }
  assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s md id inds
    (case_predicate_context ci.(ci_ind) md id p)).
  { destruct annotations. constructor; try assumption. cbn [p pparams]. now rw -args_split. }
  assert (sorted_head : typing Σ Γ (tInd ci.(ci_ind) rawp.(Ast.puinst) (pars ++ inds))
    (tSort (subst_instance_sort rawp.(Ast.puinst) id.(ind_sort)))).
  { eapply type_Ind; try first [eassumption|apply wf_local_c_of_wf_local; eassumption]. now rw -args_split. }
  destruct (direct_check_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ _ _ sorted_head scrutinee_correct)
    as [[[]|] [checked_scrutinee scrutinee_sound]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some.
       - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
       - eapply direct_bind_some.
         + rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive.
         + rw shape. apply direct_bind_none. cbn [trans] in checked_scrutinee. rw map_app erased_pars erased_inds in checked_scrutinee. exact checked_scrutinee. }
  destruct scrutinee_sound as [[c [typed_scrutinee erased_c]]].
  assert (constructors : forall j cd, nth_error id.(ind_ctors) j = Some cd ->
    declared_constructor Σ (ci.(ci_ind), j) md id cd).
  { intros j cd found. split; assumption. }
  destruct (direct_case_branches_correct Γ ci md id p rmd rid id.(ind_ctors) 0 branches wfΓ declared side
    block body typed_motive constructors branches_correct) as [result [checked_branches branches_sound]].
  assert (run : forall result_type,
    (direct_bind (direct_case_branches declarations universes (trans_local Γ) ci rmd rid rawp rid.(Ast.Env.ind_ctors) 0 branches)
      (fun _ => p_ret (template_motive_application ci rmd rid rawp inversion rawc))) ↦ result_type ->
    direct_bind (direct_arguments declarations universes (trans_local Γ)
      (template_inductive_telescope rawp.(Ast.puinst) rmd rid) [] (params ++ indices))
      (fun _ => direct_bind (direct_sort declarations universes
        (trans_local (case_predicate_context ci.(ci_ind) md id p0) ++ trans_local Γ)
        (motive (trans_local (case_predicate_context ci.(ci_ind) md id p0) ++ trans_local Γ)))
        (fun s0 => if direct_case_shape ci rmd rid rawp s0 then
          direct_bind (direct_check declarations universes (trans_local Γ) scrutinee
            (Ast.mkApps (Ast.tInd ci.(ci_ind) rawp.(Ast.puinst)) (rawp.(Ast.pparams) ++ inversion)))
            (fun _ => direct_bind (direct_case_branches declarations universes (trans_local Γ) ci rmd rid rawp rid.(Ast.Env.ind_ctors) 0 branches)
              (fun _ => p_ret (template_motive_application ci rmd rid rawp inversion rawc)))
          else p_ret None)) ↦ result_type).
  { intros result_type done. eapply direct_bind_some.
    - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
    - eapply direct_bind_some.
      + rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive.
      + rw shape. eapply direct_bind_some; [|exact done].
        cbn [trans] in checked_scrutinee. now rw map_app erased_pars erased_inds in checked_scrutinee. }
  rw erased_p in checked_branches.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) in run |- *.
  destruct result as [[]|].
  - destruct branches_sound as [[brs [[typed_branches shapes] erased_branches]]].
    pose proof (result_type := template_case_motive_application wfΣ declared (p := p) (indices := inds) typed_scrutinee side block body).
    rw erased_p erased_inds erased_c in result_type.
    exists (Some (trans (case_type (case_predicate_context ci.(ci_ind) md id p) p inds c))). split.
    + apply run. eapply direct_bind_some; [exact checked_branches|]. rw result_type. apply hasdef_ret.
    + apply sq. exists (tCase ci p c brs), (case_type (case_predicate_context ci.(ci_ind) md id p) p inds c).
      split; [split|reflexivity].
      * eapply type_Case; try first [eassumption|apply case_side_conditions_c_of; eassumption].
        -- apply case_branch_typing_c_of. constructor; [|exact typed_branches].
           unfold wf_branches, wf_branches_gen. eapply All2_Forall2; [exact shapes|exact (fun _ _ shape => shape)].
        -- exact (case_type_sorting (wfΣ := wfΣ) (p := p) declared typed_motive side typed_scrutinee).
      * change (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) = Ast.tCase ci rawp rawc (map fst branches)).
        now rw erased_p erased_c erased_branches.
  - exists None. split; [apply run; now apply direct_bind_none|exact I].
Qed.
End Correctness.

(** * TemplateDirectCheckProjection *)
Set Default Goal Selector "1".
(** * Direct checking of projections

    Infer the scrutinee before exposing its type. Declaration lookup and
    structural substitution then suffice: typing of the exposed inductive
    already certifies its universe instance and parameter arguments. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes Reflect.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateConversionAgreements TemplateCheckCompleteness TemplateAnnotationSearch TemplateDirectCheck.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_projection_decl declarations p : option Ast.Env.projection_body :=
  match template_inductive declarations p.(proj_ind) with
  | Some (md, id) =>
      if Nat.eqb md.(Ast.Env.ind_npars) p.(proj_npars) then
        match nth_error id.(Ast.Env.ind_ctors) 0 with
        | Some _ => nth_error id.(Ast.Env.ind_projs) p.(proj_arg)
        | None => None
        end
      else None
  | None => None
  end.

Definition direct_projection_result declarations p c H : option Ast.term :=
  let '(head, args) := AstUtils.decompose_app H in
  match head with
  | Ast.tInd ind inst =>
      if eqb ind p.(proj_ind) && Nat.eqb #|args| p.(proj_npars) then
        option_map (fun pd => template_projection_type inst pd c args)
          (direct_projection_decl declarations p)
      else None
  | _ => None
  end.

Definition direct_projection declarations universes
    `{backend : template_split_driver declarations universes} Γ p c inferred : partial (option Ast.term) :=
  direct_bind inferred (fun A =>
    direct_bind (direct_head declarations universes Γ A) (fun H =>
      p_ret (direct_projection_result declarations p c H))).

Section Lookup.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations}
  `{signatures : direct_signature_backend declarations}
  (translated : direct_environment_contract Σ declarations signatures).

Lemma direct_projection_lookup p rawpd :
  direct_projection_decl declarations p = Some rawpd ->
  ∑ md id cd pd, declared_projection Σ p md id cd pd * (trans_projection_body pd = rawpd).
Proof.
  unfold direct_projection_decl.
  destruct (template_inductive declarations p.(proj_ind)) as [[rmd rid]|] eqn:lookup;
    [|discriminate].
  destruct (direct_inductive_lookup translated _ _ _ lookup) as [md [id [[declared block] body]]].
  rw (template_translated_npars _ _ _ block).
  destruct (Nat.eqb md.(ind_npars) p.(proj_npars)) eqn:count; [|discriminate].
  apply Nat.eqb_eq in count.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map.
  destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:constructor; [|discriminate].
  cbn [option_map].
  rw (template_translated_projections _ _ _ _ _ _ body) nth_error_map.
  destruct (nth_error id.(ind_projs) p.(proj_arg)) as [pd|] eqn:field; [|discriminate].
  cbn [option_map]. intro same. injection same as <-.
  exists md, id, cd, pd. split; [|reflexivity].
  split; [now split|now split].
Qed.
End Lookup.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_projection_decl_complete p md id cd pd
    (declared : declared_projection Σ p md id cd pd) :
  direct_projection_decl declarations p = Some (trans_projection_body pd).
Proof.
  destruct (template_view_constructor _ _
    (@direct_environment_view cf Σ declarations signatures translated) _ _ _ _ _ (proj1 declared))
    as [rmd [rid [[block body] lookup]]].
  unfold direct_projection_decl. rw lookup (template_translated_npars _ _ _ block)
    (proj2 (proj2 declared)) Nat.eqb_refl.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body)
    nth_error_map (proj2 (proj1 declared)). cbn [option_map].
  rw (template_translated_projections _ _ _ _ _ _ body) nth_error_map (proj1 (proj2 declared)).
  reflexivity.
Qed.

Lemma direct_projection_type_trans u pd c pars :
  template_projection_type u (trans_projection_body pd) (trans c) (map trans pars) =
    trans (subst0 (c :: List.rev pars) pd.(proj_type)@[u]).
Proof.
  unfold template_projection_type. rw trans_subst trans_subst_instance.
  cbn [map trans_projection_body]. now rw map_rev.
Qed.

Lemma direct_projection_result_complete p md id cd pd c u pars
    (declared : declared_projection Σ p md id cd pd)
    (count : #|pars| = md.(ind_npars)) :
  direct_projection_result declarations p (trans c) (trans (tInd p.(proj_ind) u pars)) =
    Some (trans (subst0 (c :: List.rev pars) pd.(proj_type)@[u])).
Proof.
  assert (decomposed : AstUtils.decompose_app (trans (tInd p.(proj_ind) u pars)) =
    (Ast.tInd p.(proj_ind) u, map trans pars)).
  { destruct pars; reflexivity. }
  unfold direct_projection_result. rw decomposed eqb_refl length_map count
    (proj2 (proj2 declared)) Nat.eqb_refl. cbn [andb].
  rw (direct_projection_decl_complete _ _ _ _ _ declared). cbn [option_map].
  now rw direct_projection_type_trans.
Qed.

Lemma direct_projection_result_sound Γ p c H s A
    (typed : Σ ⨾ Γ ⊢ c : H) (sorted : Σ ⨾ Γ ⊢ H : tSort s)
    (computed : direct_projection_result declarations p (trans c) (trans H) = Some A) :
  direct_inference_spec (Σ := Σ) Γ (Ast.tProj p (trans c)) (Some A).
Proof.
  unfold direct_projection_result in computed.
  destruct (AstUtils.decompose_app (trans H)) as [head args] eqn:decomposed.
  destruct head; try discriminate.
  destruct (eqb ind p.(proj_ind) && Nat.eqb #|args| p.(proj_npars)) eqn:accepted;
    [|discriminate].
  move/andP: accepted=> [same count].
  apply eqb_eq in same. subst ind. apply Nat.eqb_eq in count.
  destruct (direct_projection_decl declarations p) as [rawpd|] eqn:lookup; [|discriminate].
  cbn [option_map] in computed. injection computed as <-.
  destruct (direct_projection_lookup translated _ _ lookup) as [md [id [cd [pd [declared <-]]]]].
  destruct (template_trans_inductive_typed wfΣ hInj hNorm typed sorted decomposed)
    as [pars [s' [[<- typedI] sortedI]]].
  rw length_map -(proj2 (proj2 declared)) in count.
  pose proof (parameters := typed_inductive_arguments wfΣ (proj1 (proj1 declared)) sortedI).
  rw (projection_parameter_telescope wfΣ declared u) in parameters.
  apply sq. exists (tProj p u pars pd.(proj_sort)@[u] c),
    (subst0 (c :: List.rev pars) pd.(proj_type)@[u]).
  split; [split; [|reflexivity]|].
  - exact (declared_projection_typing (wfΣ := wfΣ) declared typedI count parameters).
  - symmetry. apply direct_projection_type_trans.
Qed.

Lemma direct_projection_correct Γ p rawc inferred
    (correct : direct_inference_correct (Σ := Σ) Γ rawc inferred) :
  direct_inference_correct (Σ := Σ) Γ (Ast.tProj p rawc)
    (direct_projection declarations universes (trans_local Γ) p rawc inferred).
Proof.
  destruct correct as [[A|] [computed sound]].
  - destruct sound as [[c [T [[typed erased] type_erased]]]]. subst rawc A.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
    destruct (direct_head_total wfΣ hInj hNorm hComparison translated conversion _ _ _ sorted)
      as [H [exposed [[typedH converted]]]].
    exists (direct_projection_result declarations p (trans c) (trans H)). split.
    + unfold direct_projection. eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposed|apply hasdef_ret].
    + destruct (direct_projection_result declarations p (trans c) (trans H)) eqn:result;
        [|exact I].
      eapply direct_projection_result_sound; [|exact typedH|exact result].
      eapply type_Conv; eassumption.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.
End Correctness.

(** * TemplateDirectCheckRecursive *)
Set Default Goal Selector "1".
(** * Structural checking of recursive blocks

    Every declared type is sorted before the recursive context is used.
    Every body is checked before the Template guard oracle is called. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateBidirectional TemplateRecursiveTyping TemplateDirectCheck.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_recursive_input :=
  (TemplateBasicAst.def Ast.term *
    ((unit -> partial (option Ast.term)) * (Ast.Env.context -> Ast.term -> partial (option unit)))).
Definition direct_recursive_definitions (inputs : list direct_recursive_input) := map fst inputs.

Fixpoint direct_recursive_types declarations universes
    `{backend : template_split_driver declarations universes} Γ (inputs : list direct_recursive_input) :
    partial (option unit) :=
  match inputs with
  | [] => p_ret (Some tt)
  | (d, (inferred, _)) :: rest =>
      direct_bind (direct_sort declarations universes Γ (inferred tt)) (fun s =>
        if eqb (relevance_of_sort s) d.(TemplateBasicAst.dname).(binder_relevance)
        then direct_recursive_types declarations universes Γ rest else p_ret None)
  end.

Fixpoint direct_recursive_bodies declarations universes
    `{backend : template_split_driver declarations universes} Γ Ξ (inputs : list direct_recursive_input) :
    partial (option unit) :=
  match inputs with
  | [] => p_ret (Some tt)
  | (d, (_, check_body)) :: rest =>
      direct_bind (check_body (Ξ ++ Γ) (TemplateSyntaxSharing.shared_lift0 #|Ξ| d.(TemplateBasicAst.dtype))) (fun _ =>
          direct_recursive_bodies declarations universes Γ Ξ rest)
  end.

(** The oracle includes the kernel's syntactic recursive-block restrictions,
    as well as its termination/productivity guard. Its certificate below is
    about typed bodies only. No annotated data is passed to the oracle. *)
Definition direct_recursive declarations universes
    `{backend : template_split_driver declarations universes}
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    Γ is_cofix (inputs : list direct_recursive_input) n : partial (option Ast.term) :=
  let ds := direct_recursive_definitions inputs in
  direct_bind (direct_recursive_types declarations universes Γ inputs) (fun _ =>
    direct_bind (direct_recursive_bodies declarations universes Γ (template_fix_context ds) inputs)
      (fun _ => if guard is_cofix Γ ds then
        p_ret (option_map TemplateBasicAst.dtype (nth_error ds n)) else p_ret None)).

Definition direct_recursive_signature (raw : TemplateBasicAst.def Ast.term) (d : def sort term) :=
  Box (raw.(TemplateBasicAst.dname) = d.(dname) /\
       raw.(TemplateBasicAst.dtype) = trans d.(dtype) /\
       raw.(TemplateBasicAst.rarg) = d.(rarg)).

Lemma direct_recursive_context ds raws (same : All2 direct_recursive_signature raws ds) :
  template_fix_context raws = trans_local (fix_context ds).
Proof.
  rw trans_fix_context. unfold template_fix_context. f_equal.
  rw mapi_map. apply All2_eq. apply All2_mapi.
  eapply All2_impl; [exact same|]. intros raw d [[names [types args]]] k.
  apply box. cbn [template_erased_definition]. now rw names types.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Definition direct_recursive_guard_spec
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) : Prop :=
  forall is_cofix Γ ds,
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ->
    guard is_cofix (trans_local Γ) (map template_erased_definition ds) = true ->
    if is_cofix then cofix_guard Σ Γ ds /\ wf_cofixpoint Σ ds
    else fix_guard Σ Γ ds /\ wf_fixpoint Σ ds /\
      (* the obligations [type_Fix] asks of a recursor-shaped block *)
      ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ ds) ∥.

Lemma direct_recursive_types_correct Γ inputs
    (correct : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs) :
  exists result, direct_recursive_types declarations universes (trans_local Γ) inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ ds, All2 direct_recursive_signature (direct_recursive_definitions inputs) ds *
        All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥
    end.
Proof.
  induction correct as [|[raw [inferred body]] rest head tail ih].
  - exists (Some tt). split; [apply hasdef_ret|]. apply sq. exists []; split; constructor.
  - cbn [direct_recursive_types].
    destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ head)
      as [[s|] [computed sound]].
    + destruct (eqb (relevance_of_sort s) raw.(TemplateBasicAst.dname).(binder_relevance)) eqn:rel.
      * destruct ih as [result [executed spec]]. exists result. split.
        -- eapply direct_bind_some; [exact computed|]. now rw rel.
        -- destruct result; [|exact I]. destruct sound as [[A [typed erased]]].
           destruct spec as [[ds [same types]]]. apply eqb_eq in rel.
           apply sq. exists ({| dname := raw.(TemplateBasicAst.dname); dtype := A;
             dsort := s; dbody := tRel 0; rarg := raw.(TemplateBasicAst.rarg) |} :: ds).
           split; constructor; try assumption.
           ++ apply box. split; [reflexivity|]. split; [symmetry; exact erased|reflexivity].
           ++ exact (recovered_assumption typed rel).
      * exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
        rw rel. apply hasdef_ret.
    + exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_recursive_bodies_correct Γ Ξ inputs ds
    (wfΞ : wf_local Σ (Γ ,,, Ξ))
    (same : All2 direct_recursive_signature (direct_recursive_definitions inputs) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (correct : All (fun i => direct_check_contract (Σ := Σ) (Γ ,,, Ξ)
      i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  exists result, direct_recursive_bodies declarations universes (trans_local Γ) (trans_local Ξ) inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ out, ProofProduct
        (map template_erased_definition out = direct_recursive_definitions inputs)
        (All2 recursive_signature ds out *
          (All (on_def_type (lift_typing1 (typing Σ)) Γ) out *
           All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) out)) ∥
    end.
Proof.
  induction inputs as [|[raw [inferred body]] rest ih] in ds, same, types, correct |- *.
  - depelim same. exists (Some tt). split; [apply hasdef_ret|].
    apply sq. exists []. split; [reflexivity|]. split; [constructor|]. split; constructor.
  - depelim same. depelim types. depelim correct.
    destruct d as [[names [erased argument]]].
    pose proof (sorted := recursive_lifted_type wfΣ wfΞ o).
    destruct (d0 _ _ sorted)
      as [result [computed sound]].
    cbn [direct_recursive_bodies].
    assert (ctx : trans_local (Γ ,,, Ξ) = trans_local Ξ ++ trans_local Γ).
    { apply map_app. }
    rw ctx trans_lift in computed. rw trans_local_length erased.
    destruct result as [accepted|].
    + destruct (ih _ same types correct) as [result [executed spec]].
      exists result. split; [eapply direct_bind_some; eassumption|].
      destruct result; [|exact I]. destruct sound as [[b [typed erasedb]]].
      destruct spec as [[out [erasedout [signatures [outTypes outBodies]]]]].
      apply sq. exists ({| dname := y.(dname); dtype := y.(dtype); dsort := y.(dsort);
        dbody := b; rarg := y.(rarg) |} :: out).
      split.
      * cbn [map direct_recursive_definitions]. rw erasedout.
        f_equal. unfold template_erased_definition. destruct raw; cbn in *.
        now rw -names -erased -argument erasedb.
      * split; [constructor; [apply box; repeat split; reflexivity|exact signatures]|].
        split; constructor; try assumption.
        exact (recovered_body sorted (recursive_declaration_relevance o) typed).
    + exists None. split; [now apply direct_bind_none|exact I].
Qed.
Lemma direct_recursive_correct guard
    (guard_sound : direct_recursive_guard_spec guard) Γ is_cofix inputs n
    (wfΓ : wf_local Σ Γ)
    (types_correct : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs)
    (bodies_correct : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_check_contract (Σ := Σ) (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_inference_correct (Σ := Σ) Γ
    (if is_cofix then Ast.tCoFix (direct_recursive_definitions inputs) n
     else Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations universes guard (trans_local Γ) is_cofix inputs n).
Proof.
  unfold direct_recursive.
  destruct (direct_recursive_types_correct _ _ types_correct) as [[accepted|] [computed sound]].
  - destruct sound as [[ds [same types]]].
    pose proof (wfΞ := recursive_context_certificate wfΣ Γ ds types wfΓ).
    pose proof (ctx := direct_recursive_context _ _ same). rw ctx.
    destruct (direct_recursive_bodies_correct _ _ _ _ wfΞ same types (bodies_correct _ wfΞ))
      as [[checked|] [executed spec]].
    + destruct spec as [[out [erased [signature [outTypes outBodies]]]]].
      assert (body_types : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
      { now rw -(recursive_signature_context _ _ signature). }
      destruct (guard is_cofix (trans_local Γ) (direct_recursive_definitions inputs)) eqn:guarded.
      * exists (option_map TemplateBasicAst.dtype (nth_error (direct_recursive_definitions inputs) n)).
        split.
        -- eapply direct_bind_some; [exact computed|].
           eapply direct_bind_some; [exact executed|]. try rw guarded; apply hasdef_ret.
        -- rw -erased nth_error_map.
           destruct (nth_error out n) as [d|] eqn:selected; [|exact I]. cbn [option_map].
           rw -erased in guarded.
           pose proof (valid := guard_sound is_cofix Γ out wfΓ outTypes body_types guarded).
           destruct is_cofix;
             [destruct valid as [guarded' wellformed]
             |destruct valid as [guarded' [wellformed [obligations]]]];
             apply sq; eexists; exists d.(dtype); split; [split| |split|];
             try reflexivity.
           ++ eapply type_CoFix; first [eassumption|eauto].
           ++ reflexivity.
           ++ eapply type_Fix; first [eassumption|eauto].
           ++ reflexivity.
      * exists None. split; [|exact I].
        eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact executed|]. try rw guarded; apply hasdef_ret.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      now apply direct_bind_none.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_reject_recursive_guard_spec :
  direct_recursive_guard_spec (fun _ _ _ => false).
Proof. intros is_cofix Γ ds hw types bodies impossible. discriminate. Qed.
End Correctness.

(** * TemplateDirectCheckCasts *)
Set Default Goal Selector "1".
(** * Checked casts and global heads throughout direct Template inference

    Cast targets and operands are checked recursively. Checked Template
    views enter inferred types and contexts, preserving exact erasures for
    every conversion and head-exposure call. Annotated terms occur only in
    proofs. Subject soundness is stated up to [template_adaptation]. *)
Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateBidirectional TemplateDirectCheck TemplateDirectCheckApplication.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectConversionModel TemplateConversionTwoContexts.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_cast declarations universes
    `{backend : template_split_driver declarations universes} Γ A
    (declared_type : partial (option Ast.term))
    (operand : Ast.term -> partial (option unit)) : partial (option Ast.term) :=
  direct_bind (direct_sort declarations universes Γ declared_type) (fun _ =>
    direct_bind (operand A) (fun _ =>
      p_ret (Some A))).

(** Only checked subterms are inserted into inferred types and local
    contexts. This view removes casts and eta expands declared global heads
    at those insertion points; the checker still visits the original terms,
    including every cast target. Only Template syntax is constructed.
    Unsupported syntax is left unchanged. *)
Fixpoint direct_cast_view declarations
    `{signature_backend : direct_signature_backend declarations} valid_instance (raw : Ast.term) : Ast.term :=
  match raw with
  | Ast.tCast t _ _ => direct_cast_view declarations valid_instance t
  | Ast.tProd na A B => Ast.tProd na
      (direct_cast_view declarations valid_instance A) (direct_cast_view declarations valid_instance B)
  | Ast.tLambda na A b => Ast.tLambda na
      (direct_cast_view declarations valid_instance A) (direct_cast_view declarations valid_instance b)
  | Ast.tLetIn na b A t =>
      Ast.tLetIn na (direct_cast_view declarations valid_instance b)
        (direct_cast_view declarations valid_instance A) (direct_cast_view declarations valid_instance t)
  | Ast.tApp f args =>
      if Ast.isApp f then raw else
      match args with
      | [] => raw
      | _ :: _ => Ast.mkApps
          (if direct_saturated declarations f #|args| then f else direct_cast_view declarations valid_instance f)
          (map (direct_cast_view declarations valid_instance) args)
      end
  | Ast.tCase ci p c brs => Ast.tCase ci
      (Ast.map_predicate (fun u => u) (direct_cast_view declarations valid_instance)
        (direct_cast_view declarations valid_instance) p)
      (direct_cast_view declarations valid_instance c)
      (map (Ast.map_branch (direct_cast_view declarations valid_instance)) brs)
  | Ast.tFix ds n => Ast.tFix (map (fun d => TemplateBasicAst.map_def
      (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance) d) ds) n
  | Ast.tCoFix ds n => Ast.tCoFix (map (fun d => TemplateBasicAst.map_def
      (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance) d) ds) n
  | Ast.tProj p c => Ast.tProj p (direct_cast_view declarations valid_instance c)
  | Ast.tArray u xs d A => Ast.tArray u
      (map (direct_cast_view declarations valid_instance) xs)
      (direct_cast_view declarations valid_instance d) (direct_cast_view declarations valid_instance A)
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ => direct_global_checked_view declarations valid_instance raw
  | _ => raw
  end.

(** Checking is term directed and never eta expands (TO_REVIEW note 63).
    A checked abstraction pushes under the binder: its annotation is
    converted with the domain of the expected type, whose codomain checks
    the body. A checked let checks its bound term against its annotation and
    its body against the weakened expected type. Every other checked term
    is inferred and compared by [direct_check]. The inference is a
    parameter, instantiated below by the inference it is mutually
    recursive with; it is only called on subterms of the checked term. *)
(** Heads whose applications the checker treats as redexes: their
    spine is checked against interpolated types (notes 62 and 65). *)
Definition direct_redex_head (f : Ast.term) : bool :=
  match f with
  | Ast.tLambda _ _ _ | Ast.tLetIn _ _ _ _ => true
  | _ => false
  end.

Lemma direct_redex_head_view declarations `{signature_backend : direct_signature_backend declarations}
    valid_instance f a rest :
  direct_redex_head f = true ->
  direct_cast_view declarations valid_instance (Ast.tApp f (a :: rest)) =
  Ast.mkApps (direct_cast_view declarations valid_instance f)
    (map (direct_cast_view declarations valid_instance) (a :: rest)).
Proof. destruct f; cbn; congruence. Qed.

(** A term is checked by inferring its type and comparing it with the
    expected one at Cumul (note 105). No expected type is pushed into a
    lambda, a let or a redex spine: the arity lift covers what the pushes
    covered. *)
Definition direct_check_with declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_driver declarations universes} (valid_instance : universes_decl -> Instance.t -> bool)
    (infer : Ast.term -> Ast.Env.context -> partial (option Ast.term))
    (raw : Ast.term) (Γ : Ast.Env.context) (A : Ast.term) : partial (option unit) :=
  direct_check declarations universes Γ (infer raw Γ) A.

Fixpoint template_direct_infer_terms declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_driver declarations universes} valid_sort valid_instance guard
    (raw : Ast.term) (Γ : Ast.Env.context) {struct raw} : partial (option Ast.term) :=
  match raw with
  | Ast.tCast t _ A =>
      direct_cast declarations universes Γ (direct_cast_view declarations valid_instance A)
        (template_direct_infer_terms declarations universes valid_sort valid_instance guard A Γ)
        (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) t Γ)
  | Ast.tProd na A B =>
      direct_product declarations universes Γ na (direct_cast_view declarations valid_instance A)
        (template_direct_infer_terms declarations universes valid_sort valid_instance guard A Γ)
        (fun _ => template_direct_infer_terms declarations universes valid_sort valid_instance guard B
          (Ast.Env.vass na (direct_cast_view declarations valid_instance A) :: Γ))
  | Ast.tLambda na A b =>
      direct_lambda declarations universes Γ na (direct_cast_view declarations valid_instance A)
        (template_direct_infer_terms declarations universes valid_sort valid_instance guard A Γ)
        (fun _ => template_direct_infer_terms declarations universes valid_sort valid_instance guard b
          (Ast.Env.vass na (direct_cast_view declarations valid_instance A) :: Γ))
  | Ast.tLetIn na b A t =>
      direct_let declarations universes Γ na
        (direct_cast_view declarations valid_instance b) (direct_cast_view declarations valid_instance A)
        (template_direct_infer_terms declarations universes valid_sort valid_instance guard A Γ)
        (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) b Γ)
        (fun _ => template_direct_infer_terms declarations universes valid_sort valid_instance guard t
          (Ast.Env.vdef na (direct_cast_view declarations valid_instance b)
            (direct_cast_view declarations valid_instance A) :: Γ))
  | Ast.tApp f args =>
      if Ast.isApp f then p_ret None else
      match args with
      | [] => p_ret None
      | _ :: _ => if direct_saturated declarations f #|args| then
          direct_global_application declarations universes valid_instance Γ f
            (map (fun a => (direct_cast_view declarations valid_instance a,
              direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ)) args)
        else direct_spine declarations universes Γ
          (map (fun a => (direct_cast_view declarations valid_instance a,
            direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ)) args)
          (template_direct_infer_terms declarations universes valid_sort valid_instance guard f Γ)
      end
  | Ast.tCase ci p c brs => direct_case declarations universes valid_instance Γ ci
      (Ast.map_predicate (fun u => u) (direct_cast_view declarations valid_instance)
        (direct_cast_view declarations valid_instance) p)
      (direct_cast_view declarations valid_instance c)
      (map (fun a => (direct_cast_view declarations valid_instance a,
        direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ)) p.(Ast.pparams))
      (match p.(Ast.pinvert) with
       | Some indices => map (fun a => (direct_cast_view declarations valid_instance a,
           direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ)) indices
       | None => [] end)
      (fun Ξ => template_direct_infer_terms declarations universes valid_sort valid_instance guard p.(Ast.preturn) Ξ)
      (template_direct_infer_terms declarations universes valid_sort valid_instance guard c Γ)
      (map (fun b => (Ast.map_branch (direct_cast_view declarations valid_instance) b,
        fun Ξ => direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) b.(Ast.bbody) Ξ)) brs)
  | Ast.tFix ds n =>
      direct_recursive declarations universes guard Γ false
        (map (fun d => (TemplateBasicAst.map_def
          (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance) d,
          ((fun _ : unit => template_direct_infer_terms declarations universes valid_sort valid_instance guard d.(TemplateBasicAst.dtype) Γ),
           (fun Ξ => direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) d.(TemplateBasicAst.dbody) Ξ)))) ds) n
  | Ast.tCoFix ds n =>
      direct_recursive declarations universes guard Γ true
        (map (fun d => (TemplateBasicAst.map_def
          (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance) d,
          ((fun _ : unit => template_direct_infer_terms declarations universes valid_sort valid_instance guard d.(TemplateBasicAst.dtype) Γ),
           (fun Ξ => direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) d.(TemplateBasicAst.dbody) Ξ)))) ds) n
  | Ast.tProj p c =>
      direct_projection declarations universes Γ p (direct_cast_view declarations valid_instance c)
        (template_direct_infer_terms declarations universes valid_sort valid_instance guard c Γ)
  | Ast.tArray u xs d A =>
      direct_array_literal declarations universes valid_sort u (direct_cast_view declarations valid_instance A)
        (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) A Γ)
        (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) d Γ)
        (map (fun x => direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) x Γ) xs)
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ =>
      direct_global_infer declarations universes valid_instance Γ raw
  | Ast.tStr n p x =>
      (* the expansion is checked against [String], as a cast would be *)
      let S := Ast.tInd n.(sn_string) [] in
      if TemplateSyntaxEquality.eqb_template_term (direct_cast_view declarations valid_instance x) x &&
         TemplateSyntaxEquality.eqb_template_term (direct_global_checked_view declarations valid_instance S) S
      then direct_string_literal n p x
        (fun ind => match direct_signature_lookup ind with Some _ => true | None => false end)
        (direct_cast declarations universes Γ S (direct_global_infer declarations universes valid_instance Γ S)
          (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) x Γ))
      else p_ret None
  | _ => template_direct_infer declarations universes valid_sort valid_instance raw Γ
  end.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    {declarations : Ast.Env.global_declarations}
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signature_backend)
    (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Definition direct_adapted_spec Γ raw result : Prop :=
  match result with
  | None => True
  | Some A => ∥ ∑ t T, (Σ ⨾ Γ ⊢ t : T) * template_adaptation raw (trans t) * (trans T = A) ∥
  end.
Definition direct_adapted_correct Γ raw (inferred : partial (option Ast.term)) : Prop :=
  exists result, inferred ↦ result /\ direct_adapted_spec Γ raw result.

(** The stronger internal invariant gives an exact erasure for the
    checked view as well as for its inferred type. Existing conversion and
    exposure totality therefore apply without an adaptation hypothesis. *)
Lemma direct_cast_view_correct Γ rawt rawA declared_type operand
    (type_correct : direct_inference_correct (Σ := Σ) Γ rawA declared_type)
    (operand_correct : direct_check_contract (Σ := Σ) Γ rawt operand) :
  direct_inference_correct (Σ := Σ) Γ rawt
    (direct_cast declarations universes (trans_local Γ) rawA declared_type operand).
Proof.
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ type_correct)
    as [[s|] [sorted soundA]].
  - destruct soundA as [[A [typedA erasedA]]].
    destruct (operand_correct _ _ typedA) as [[[]|] [checked soundt]].
    + exists (Some rawA). split.
      * unfold direct_cast. eapply direct_bind_some; [exact sorted|].
        rw -erasedA. eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * destruct soundt as [[t [typed erased]]]. apply sq. exists t, A.
        split; [now split|exact erasedA].
    + exists None. split; [|exact I]. unfold direct_cast.
      eapply direct_bind_some; [exact sorted|]. rw -erasedA. now apply direct_bind_none.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma direct_cast_view_adaptation raw : template_adaptation raw (direct_cast_view declarations valid_instance raw).
Proof.
  revert raw. fix ih 1. intro raw. destruct raw; cbn [direct_cast_view];
    try solve [apply adapt_refl];
    try solve [exact (direct_global_checked_view_adaptation wfΣ translated valid_instance valid_instance_spec _)].
  - apply adapt_cast. apply ih.
  - apply adapt_prod; apply ih.
  - apply adapt_lambda; apply ih.
  - apply adapt_let; apply ih.
  - destruct (Ast.isApp raw) eqn:canonical; [apply adapt_refl|].
    destruct args as [|a args]; [apply adapt_refl|].
    assert (adapted : template_adaptation (Ast.mkApps raw (a :: args))
      (Ast.mkApps (if direct_saturated declarations raw #|a :: args| then raw else
        direct_cast_view declarations valid_instance raw) (map (direct_cast_view declarations valid_instance) (a :: args)))).
    { apply adapt_apps; [destruct (direct_saturated declarations raw #|a :: args|); [apply adapt_refl|apply ih]|].
      induction (a :: args) as [|arg rest restIH]; constructor.
      - apply ih.
      - exact restIH. }
    destruct raw; try exact adapted; discriminate canonical.
  - apply adapt_case; try reflexivity.
    + cbn [Ast.map_predicate Ast.pparams].
      induction (Ast.pparams type_info) as [|a rest tail]; constructor; [apply ih|exact tail].
    + apply ih.
    + apply ih.
    + induction branches as [|b rest tail]; constructor; [|exact tail].
      split; [reflexivity|apply ih].
  - apply adapt_proj. apply ih.
  - apply adapt_fix. induction mfix as [|d ds tail]; constructor; [|exact tail].
    split; [reflexivity|]. split; [reflexivity|]. split; apply ih.
  - apply adapt_cofix. induction mfix as [|d ds tail]; constructor; [|exact tail].
    split; [reflexivity|]. split; [reflexivity|]. split; apply ih.
- apply adapt_array; [|apply ih|apply ih].
    match goal with |- All2 _ ?xs _ => induction xs as [|x rest tail] end; constructor; [apply ih|exact tail].
Qed.

Context (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).

Local Ltac inf ih := eapply (fun w => proj1 (ih _ _ w)).
Local Ltac chk ih := eapply (fun w => proj2 (ih _ _ w)).

(** Inference and checking are proved together, by one structural
    induction, as they are defined. *)
Theorem template_direct_terms_view_correct raw : forall Γ, wf_local Σ Γ ->
  direct_inference_correct (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ)) /\
  direct_check_contract (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (direct_check_with declarations universes valid_instance
      (template_direct_infer_terms declarations universes valid_sort valid_instance guard) raw (trans_local Γ)).
Proof.
  revert raw. fix ih 1. intros raw Γ wfΓ.
  assert (inferred : direct_inference_correct (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ))).
  { destruct raw;
      try solve [exact (template_direct_infer_correct wfΣ hInj hNorm hComparison translated conversion
        valid_sort valid_instance valid_sort_spec valid_instance_spec _ Γ wfΓ)].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply direct_cast_view_correct; [now inf ih|now chk ih].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply (direct_product_correct wfΣ hInj hNorm hComparison translated conversion); [now inf ih|].
      intros sa A typedA erasedA rel.
      rw -erasedA -(trans_local_assumption na sa A Γ).
      inf ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact tt|]. exists sa. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply (direct_lambda_correct wfΣ hInj hNorm hComparison translated conversion); [now inf ih|].
      intros sa A typedA erasedA rel.
      rw -erasedA -(trans_local_assumption na sa A Γ).
      inf ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact tt|]. exists sa. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply (direct_let_correct wfΣ hInj hNorm hComparison translated conversion); [now inf ih|now chk ih|].
      intros s b A typedA typedb erasedA erasedb rel.
      rw -erasedA -erasedb -(trans_local_definition na s b A Γ).
      inf ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact typedb|]. exists s. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    - cbn [template_direct_infer_terms direct_cast_view].
      destruct (Ast.isApp raw) eqn:canonical;
        [exists None; split; [apply hasdef_ret|exact I]|].
      destruct args as [|a args]; [exists None; split; [apply hasdef_ret|exact I]|].
      assert (arguments_correct : All (fun a =>
        direct_check_contract (Σ := Σ) Γ a.1 a.2)
        (map (fun a => (direct_cast_view declarations valid_instance a,
          direct_check_with declarations universes valid_instance
            (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a (trans_local Γ)))
          (a :: args))).
      { apply All_map. induction (a :: args) as [|arg rest restIH]; constructor.
        - now chk ih.
        - exact restIH. }
      destruct (direct_saturated declarations raw #|a :: args|) eqn:saturated.
      + pose proof (complete := direct_global_application_correct wfΣ translated
          valid_instance valid_instance_spec Γ raw _ wfΓ arguments_correct).
        rw map_map in complete. exact complete.
      + pose proof (complete := direct_spine_correct wfΣ hInj hNorm hComparison translated conversion
        Γ (direct_cast_view declarations valid_instance raw) _ _ (proj1 (ih raw Γ wfΓ)) arguments_correct).
        rw map_map in complete. exact complete.
    - exact (direct_global_infer_correct wfΣ translated valid_instance valid_instance_spec Γ _ wfΓ).
    - exact (direct_global_infer_correct wfΣ translated valid_instance valid_instance_spec Γ _ wfΓ).
    - cbn [template_direct_infer_terms direct_cast_view].
      match goal with |- direct_inference_correct _ (Ast.tCase ?ci ?p ?c ?brs)
        (direct_case _ _ _ _ _ _ _ _ _ _ _ ?inputs) =>
        assert (same : brs = map fst inputs) by (now rw map_map); rw same
      end.
      apply (direct_case_correct wfΣ hInj hNorm hComparison translated conversion valid_instance valid_instance_spec);
        [exact wfΓ| | | | | |].
      + now rw map_map.
      + cbn [Ast.map_predicate Ast.pinvert]. destruct type_info.(Ast.pinvert) as [indices|];
          intros inversion same_indices; [inversion same_indices; now rw map_map|discriminate].
      + apply All_app_inv.
        * apply All_map. induction (Ast.pparams type_info) as [|a rest tail]; constructor; [now chk ih|exact tail].
        * destruct type_info.(Ast.pinvert) as [indices|]; [|constructor].
          apply All_map. induction indices as [|a rest tail]; constructor; [now chk ih|exact tail].
      + intros Δ wfΔ. now inf ih.
      + now inf ih.
      + apply All_map. clear same. induction branches as [|b rest tail]; [constructor|].
        constructor; [intros Δ wfΔ; now chk ih|exact tail].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply (direct_projection_correct wfΣ hInj hNorm hComparison translated conversion). now inf ih.
    - cbn [template_direct_infer_terms direct_cast_view].
      match goal with |- direct_inference_correct _ ?subject (direct_recursive _ _ _ _ ?kind ?inputs _) =>
        assert (same : subject = (if kind then Ast.tCoFix (direct_recursive_definitions inputs) idx
          else Ast.tFix (direct_recursive_definitions inputs) idx)) by (unfold direct_recursive_definitions; now rw map_map);
        rw same
      end.
      apply (direct_recursive_correct wfΣ hInj hNorm hComparison translated conversion guard guard_sound); [exact wfΓ| |].
      + apply All_map. clear same. induction mfix as [|d ds tail]; [constructor|].
        constructor; [now inf ih|exact tail].
      + intros Ξ wfΞ. apply All_map.
        clear same. induction mfix as [|d ds tail]; [constructor|].
        constructor; [now chk ih|exact tail].
    - cbn [template_direct_infer_terms direct_cast_view].
      match goal with |- direct_inference_correct _ ?subject (direct_recursive _ _ _ _ ?kind ?inputs _) =>
        assert (same : subject = (if kind then Ast.tCoFix (direct_recursive_definitions inputs) idx
          else Ast.tFix (direct_recursive_definitions inputs) idx)) by (unfold direct_recursive_definitions; now rw map_map);
        rw same
      end.
      apply (direct_recursive_correct wfΣ hInj hNorm hComparison translated conversion guard guard_sound); [exact wfΓ| |].
      + apply All_map. clear same. induction mfix as [|d ds tail]; [constructor|].
        constructor; [now inf ih|exact tail].
      + intros Ξ wfΞ. apply All_map.
        clear same. induction mfix as [|d ds tail]; [constructor|].
        constructor; [now chk ih|exact tail].
  - cbn [template_direct_infer_terms direct_cast_view].
      eapply (direct_array_literal_correct translated valid_sort valid_sort_spec Γ wfΓ); [now chk ih|now chk ih|].
      match goal with |- All2 _ (map _ ?xs) _ => induction xs as [|x rest tail] end; cbn [map]; constructor; [now chk ih|exact tail].
    - cbn [template_direct_infer_terms direct_cast_view].
      destruct (TemplateSyntaxEquality.eqb_template_term_spec (direct_cast_view declarations valid_instance raw) raw)
        as [viewx|]; [|exists None; split; [apply hasdef_ret|exact I]].
      set (S := Ast.tInd (sn_string names) []).
      destruct (TemplateSyntaxEquality.eqb_template_term_spec (direct_global_checked_view declarations valid_instance S) S)
        as [viewS|]; [|exists None; split; [apply hasdef_ret|exact I]].
      cbn [andb].
      assert (known : forall ind, (match direct_signature_lookup ind with Some _ => true | None => false end) = true ->
        registered_inductive Σ.1 ind = true).
      { intros ind hk. destruct (direct_signature_lookup ind) as [[sm sb]|] eqn:found; [|discriminate].
        destruct (direct_signature_reflection ind sm sb found) as [md [id [declared _]]].
        unshelve eapply declared_inductive_to_gen in declared; tea.
        destruct declared as [hl hn]. unfold declared_minductive_gen in hl.
        unfold registered_inductive. rw hl hn. reflexivity. }
      eapply (direct_string_literal_correct (Σ := Σ)); try eassumption.
      rw -[in X in direct_inference_correct _ X _]viewx.
      apply direct_cast_view_correct; [|now chk ih].
      rw -[in X in direct_inference_correct _ X _]viewS.
      exact (direct_global_infer_correct wfΣ translated valid_instance valid_instance_spec Γ _ wfΓ).
  }
  split; [exact inferred|].
  exact (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion _ _ _ inferred).
Qed.

Theorem template_direct_infer_terms_view_correct raw Γ (wfΓ : wf_local Σ Γ) :
  direct_inference_correct (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ)).
Proof. exact (proj1 (template_direct_terms_view_correct raw Γ wfΓ)). Qed.

Theorem template_direct_check_terms_view_correct raw Γ (wfΓ : wf_local Σ Γ) :
  direct_check_contract (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (direct_check_with declarations universes valid_instance
      (template_direct_infer_terms declarations universes valid_sort valid_instance guard) raw (trans_local Γ)).
Proof. exact (proj2 (template_direct_terms_view_correct raw Γ wfΓ)). Qed.

Theorem template_direct_infer_terms_correct raw Γ (wfΓ : wf_local Σ Γ) :
  direct_adapted_correct Γ raw
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ)).
Proof.
  destruct (template_direct_infer_terms_view_correct raw Γ wfΓ)
    as [[A|] [computed sound]]; eexists; split; [exact computed| |exact computed|exact I].
  destruct sound as [[t [T [[typed erased] erasedT]]]]. apply sq. exists t, T.
  split; [split; [exact typed|]|exact erasedT]. rw erased. apply direct_cast_view_adaptation.
Qed.

Corollary template_direct_infer_terms_total raw Γ (wfΓ : wf_local Σ Γ) :
  defined (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ)).
Proof.
  destruct (template_direct_infer_terms_correct raw Γ wfΓ) as [answer [[domain computed] sound]].
  exact domain.
Qed.

Corollary template_direct_infer_terms_sound raw Γ A (wfΓ : wf_local Σ Γ) :
  template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ) ↦ Some A ->
  ∥ ∑ t T, (Σ ⨾ Γ ⊢ t : T) * template_adaptation raw (trans t) * (trans T = A) ∥.
Proof.
  intro accepted. destruct (template_direct_infer_terms_correct raw Γ wfΓ) as [answer [computed sound]].
  pose proof (same := direct_hasdef_unique _ _ _ computed accepted). subst answer. exact sound.
Qed.

Corollary template_direct_infer_terms_inductive_complete ind inst md id Γ
    (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  exists A, template_direct_infer_terms declarations universes valid_sort valid_instance guard
    (Ast.tInd ind inst) Γ ↦ Some A.
Proof.
  destruct (direct_global_inductive_complete translated valid_instance valid_instance_spec
    ind inst md id declared consistent) as [[view A] accepted].
  cbn [template_direct_infer_terms].
  exact (direct_global_infer_accepts declarations universes valid_instance Γ _ _ accepted).
Qed.

Corollary template_direct_infer_terms_constructor_complete ind k inst md id cd Γ
    (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  exists A, template_direct_infer_terms declarations universes valid_sort valid_instance guard
    (Ast.tConstruct ind k inst) Γ ↦ Some A.
Proof.
  destruct (direct_global_constructor_complete translated valid_instance valid_instance_spec
    ind k inst md id cd declared consistent) as [[view A] accepted].
  cbn [template_direct_infer_terms].
  exact (direct_global_infer_accepts declarations universes valid_instance Γ _ _ accepted).
Qed.

End Correctness.

(** The same model serves correctness and totality. Guard soundness and
    validator correctness remain explicit; guard completeness is not assumed. *)
Section ModelCorrectness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (model : direct_check_model Σ).
Let wfΣ := model.(direct_model_environment).
Let retro : RetroknowledgeWellformed Σ :=
  model.(direct_model_retro).
Let hInj := model.(direct_model_injectivity).
Let hHeads := direct_model_heads model.
Let hNorm := model.(direct_model_normalization).
Let hComparison := model.(direct_model_comparison).
Let translated := model.(direct_model_translation).
Let conversion := model.(direct_model_conversion).
Definition template_direct_model_infer_terms_view_correct :=
  template_direct_infer_terms_view_correct wfΣ (retro := retro) hInj hNorm hComparison translated conversion.
Definition template_direct_model_infer_terms_total :=
  template_direct_infer_terms_total wfΣ (retro := retro) hInj hNorm hComparison translated conversion.
Definition template_direct_model_infer_terms_sound :=
  template_direct_infer_terms_sound wfΣ (retro := retro) hInj hNorm hComparison translated conversion.
End ModelCorrectness.

Definition template_direct_infer_casts declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_driver declarations universes} valid_sort valid_instance :=
  template_direct_infer_terms declarations universes valid_sort valid_instance (fun _ _ _ => false).

Definition template_direct_infer_casts_view_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    wfΣ hInj hNorm hComparison declarations
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    translated conversion valid_sort valid_instance sorts instances :=
  @template_direct_infer_terms_view_correct cf gc pc pst gcc Σ wfΣ retro hInj hNorm hComparison declarations signature_backend backend translated conversion
    valid_sort valid_instance sorts instances (fun _ _ _ => false)
    (direct_reject_recursive_guard_spec (Σ := Σ)).
Arguments template_direct_infer_casts_view_correct {cf gc pc pst gcc Σ retro} _ _ _ _ {declarations signature_backend backend} _ _ _ _ _ _.
Definition template_direct_infer_casts_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    wfΣ hInj hNorm hComparison declarations
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    translated conversion valid_sort valid_instance sorts instances :=
  @template_direct_infer_terms_correct cf gc pc pst gcc Σ wfΣ retro hInj hNorm hComparison declarations signature_backend backend translated conversion
    valid_sort valid_instance sorts instances (fun _ _ _ => false)
    (direct_reject_recursive_guard_spec (Σ := Σ)).
Arguments template_direct_infer_casts_correct {cf gc pc pst gcc Σ retro} _ _ _ _ {declarations signature_backend backend} _ _ _ _ _ _.

Definition template_direct_infer_casts_total {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    wfΣ hInj hNorm hComparison declarations
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    translated conversion valid_sort valid_instance sorts instances :=
  @template_direct_infer_terms_total cf gc pc pst gcc Σ wfΣ retro hInj hNorm hComparison declarations signature_backend backend translated conversion
    valid_sort valid_instance sorts instances (fun _ _ _ => false)
    (direct_reject_recursive_guard_spec (Σ := Σ)).
Definition template_direct_infer_casts_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    wfΣ hInj hNorm hComparison declarations
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    translated conversion valid_sort valid_instance sorts instances :=
  @template_direct_infer_terms_sound cf gc pc pst gcc Σ wfΣ retro hInj hNorm hComparison declarations signature_backend backend translated conversion
    valid_sort valid_instance sorts instances (fun _ _ _ => false)
    (direct_reject_recursive_guard_spec (Σ := Σ)).
Arguments template_direct_infer_casts_total {cf gc pc pst gcc Σ retro} _ _ _ _ {declarations signature_backend backend} _ _ _ _ _ _.
Arguments template_direct_infer_casts_sound {cf gc pc pst gcc Σ retro} _ _ _ _ {declarations signature_backend backend} _ _ _ _ _ _.

Definition direct_casts_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) :
    defined (template_direct_infer_casts declarations (template_environment_universes constraints retro (template_summary_of declarations))
      valid_sort (direct_instanceb levels constraints) raw Γ).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
  exact (template_direct_infer_casts_total wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ wfΔ).
Qed.

Definition infer_template_direct_with_casts {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) : option Ast.term :=
  value (template_direct_infer_casts declarations (template_environment_universes constraints retro (template_summary_of declarations))
    valid_sort (direct_instanceb levels constraints) raw Γ)
    (direct_casts_domain declarations levels constraints retro valid_sort raw Γ certificate).

Theorem infer_template_direct_with_casts_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ certificate A :
  infer_template_direct_with_casts declarations levels constraints retro valid_sort raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf gc Σ)) Δ * (trans_local Δ = Γ) * @typing cf gc Σ Δ t T *
      template_adaptation raw (trans t) * (trans T = A) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  revert computed. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). intro computed.
  destruct (template_direct_infer_casts_sound wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ A wfΔ computed) as [[t [T [[typed adapted] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. repeat split; assumption || reflexivity.
Qed.

(** The guard oracle and its specification are separated: the extracted
    checker receives only a function on Template contexts and blocks. *)
Inductive direct_guarded_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (declarations : Ast.Env.global_declarations)
    (levels : LevelSet.t) (constraints : UnivConstraintSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (valid_sort : sort -> bool)
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (Γ : Ast.Env.context) : Prop :=
| certify_direct_guarded_context {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ DeepTypeCtorInjStatement Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ∥ ->
    levels = global_ext_levels Σ -> constraints = Σ -> retro = Σ.1.(PCUICEnvironment.retroknowledge) ->
    (forall s, valid_sort s = true <-> wf_sort Σ s) ->
    direct_recursive_guard_spec (Σ := Σ) guard ->
    ∥ ∑ Δ, wf_local Σ Δ * (trans_local Δ = Γ) ∥ ->
    direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ.

Definition direct_guarded_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard raw Γ
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) :
    defined (template_direct_infer_terms declarations (template_environment_universes constraints retro (template_summary_of declarations))
      valid_sort (direct_instanceb levels constraints) guard raw Γ).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
  exact (template_direct_model_infer_terms_total
    (completed_direct_check_model wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) guard guarded raw Δ wfΔ).
Qed.

Definition infer_template_direct_guarded {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard raw Γ
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) : option Ast.term :=
  value (template_direct_infer_terms declarations (template_environment_universes constraints retro (template_summary_of declarations))
    valid_sort (direct_instanceb levels constraints) guard raw Γ)
    (direct_guarded_domain declarations levels constraints retro valid_sort guard raw Γ certificate).

Theorem infer_template_direct_guarded_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard raw Γ certificate A :
  infer_template_direct_guarded declarations levels constraints retro valid_sort guard raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf gc Σ)) Δ * (trans_local Δ = Γ) * @typing cf gc Σ Δ t T *
      template_adaptation raw (trans t) * (trans T = A) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  revert computed. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). intro computed.
  destruct (template_direct_model_infer_terms_sound
    (completed_direct_check_model wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) guard guarded raw Δ A wfΔ computed) as [[t [T [[typed adapted] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. repeat split; assumption || reflexivity.
Qed.
