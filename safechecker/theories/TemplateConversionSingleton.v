(* Distributed under the terms of the MIT license. *)
(** Singleton guard and reduct simulation for direct Template conversion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
  PCUICCumulativitySpec PCUICEquality PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
  PCUICConversionBoundary PCUICLiftSubst PCUICSigmaCalculus PCUICCtxInst PCUICClosedTyp.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICComputationalNormalCertification
  PCUICComputationalNormalSound PCUICNormalSound PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionBlock TemplateConversionCase TemplateConversionEnvironment
  TemplateConversionComparison TemplateMetadataCompleteness TemplateSyntaxEquality
  PCUICConversionCongruence TemplateConversionCasePositive.
From MetaRocq.PCUIC Require Import PCUICAnnotatedBeta PCUICAnnotatedSpine PCUICGlobalEnv PCUICCaseInstantiation PCUICClosed
  PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICContextSubst PCUICCtxInst PCUICCases.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.

Lemma template_constructor_proof_fields kn count npars inst cd :
  template_constructor_fields_are_proofs (trans_constructor_body kn count npars inst cd) =
  constructor_fields_are_proofs cd.
Proof.
  unfold template_constructor_fields_are_proofs, trans_constructor_body,
    abstract_block_context, constructor_fields_are_proofs. cbn.
  rw /trans_local mapi_map.
  transitivity (forallb template_field_is_proof
    (mapi (fun _ d => trans_decl d) cd.(cstr_args))).
  - apply All_Forall.forallb_mapi. intros k [na [b|] A s] selected; reflexivity.
  - rw mapi_cst_map forallb_map.
    apply forallb_ext. intros [na [b|] A s]; reflexivity.
Qed.

Lemma template_constructor_field_names kn count npars inst cd :
  map TemplateBasicAst.decl_name
    (trans_constructor_body kn count npars inst cd).(Ast.Env.cstr_args) = map decl_name cd.(cstr_args).
Proof.
  unfold trans_constructor_body, abstract_block_context. cbn.
  rw map_mapi /trans_local mapi_map.
  transitivity (mapi (fun _ d => decl_name d) cd.(cstr_args)).
  - apply mapi_ext. intros i [na body A sd]. reflexivity.
  - apply mapi_cst_map.
Qed.

Lemma template_branch_field_names ind md cd :
  map decl_name (cstr_branch_context ind md cd) = map decl_name cd.(cstr_args).
Proof.
  change (forget_types (cstr_branch_context ind md cd) = forget_types cd.(cstr_args)).
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
  now rw !forget_types_fold_context_k.
Qed.

Section SourceData.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ ci p c brs}
  (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (D.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

Lemma template_singleton_branch_context : Δ = inst_case_branch_context p d.(D.ic_branch).
Proof.
  unfold Δ, D.case_branch_result. rw case_branch_type_fst.
  exact (case_branch_context_eq d.(D.ic_branch_context)).
Qed.

Lemma template_singleton_context_trans :
  trans_local (D.ic_context d) = trans_local Δ ++ trans_local Γ.
Proof. unfold D.ic_context, trans_local, app_context. apply map_app. Qed.

Lemma template_singleton_reduct_trans :
  let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl) in
  {values : list term &
    (template_context_values (trans_local Δ)
      (List.rev (template_make_projections ci (template_erased_predicate p) (trans c)
        (map TemplateBasicAst.decl_name rawcd.(Ast.Env.cstr_args)) #|trans_local Δ| (trans_local Δ))) =
      Some (map trans values)) *
    (Ast.subst0 (map trans values) (trans d.(D.ic_branch).(bbody)) = trans (D.ic_reduct d))}.
Proof.
  intro rawcd. unfold rawcd. rw template_constructor_field_names -(template_branch_field_names ci.(ci_ind) d.(D.ic_mdecl) d.(D.ic_cdecl)).
  rw trans_local_length template_make_projections_trans -map_rev.
  assert (arity : #|List.rev (make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
      c p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
      (cstr_branch_context ci.(ci_ind) d.(D.ic_mdecl) d.(D.ic_cdecl)) Δ Δ)| =
    (0 + context_assumptions d.(D.ic_branch).(bcontext))%nat).
  { rw List.length_rev make_projections_length template_singleton_branch_context.
    unfold inst_case_branch_context. now rw inst_case_context_assumptions. }
  destruct (template_iota_substitution 0 p d.(D.ic_branch) _ arity) as [values [computed reduct]].
  exists values. split.
  - rw -template_singleton_branch_context in computed. exact computed.
  - exact reduct.
Qed.
End SourceData.

Section GuardSimulation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {Γ ci p c brs} (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (D.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

(** The runtime computes the motive as a function, as the source rule states
    it. *)
Lemma template_singleton_motive_term {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_motive ci rawmd rawid (template_erased_predicate p) =
  Some (trans (D.case_predicate_term ci d.(D.ic_mdecl) d.(D.ic_idecl) p)).
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  unfold template_motive.
  rw (template_predicate_context_source wfΣ d.(D.ic_declared) side block body) /=.
  unfold D.case_predicate_term, case_motive. now rw trans_it_mkLambda_or_LetIn.
Qed.

(** The runtime computes the branch's declared type exactly as the source
    rule states it, so the right side of the guard is the type the
    certificate's premise describes. *)
Lemma template_singleton_branch_application {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
      #|d.(D.ic_mdecl).(ind_params)|
      (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
    0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans (D.ic_right d)).
Proof.
  set (md := d.(D.ic_mdecl)) in *. set (id := d.(D.ic_idecl)) in *. set (cd := d.(D.ic_cdecl)) in *.
  set (br := d.(D.ic_branch)) in *.
  pose proof (declared := d.(D.ic_declared)).
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    declared d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  pose proof (parameters := template_case_parameters wfΣ declared side).
  assert (hd : declared_constructor Σ (ci.(ci_ind), 0) md id cd).
  { split; [exact declared|]. unfold id, cd. now rw d.(D.ic_one_constructor). }
  pose proof side as side0.
  destruct side0 as [eq_npars wf_pred consistent wf_pctx cache _ _ _ _ _ _ _].
  pose proof (computed := template_branch_application_trans (Σ := Σ) (Γ := Γ) ci md cd rawmd rawid p br 0
    _ block consistent parameters d.(D.ic_branch_context) (template_singleton_motive_term typed block body)).
  cbn zeta in computed.
  rw -(template_singleton_branch_context d) in computed.
  rw computed. do 2 f_equal.
  unfold D.ic_right, D.case_branch_result, D.case_predicate_term.
  rw case_branch_type_snd trans_mkApps_app_spine; [exact (branch_type_spine_arity wfΣ hd cache)|].
  now rw trans_lift.
Qed.

Theorem template_singleton_branch_type {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  {R : term &
    (template_branch_application ci rawmd rawid (template_erased_predicate p)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
        #|d.(D.ic_mdecl).(ind_params)|
        (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
      0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans R)) *
    cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) R (tSort p.(psort))}.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  exists (D.ic_right d). split; [exact (template_singleton_branch_application typed block body)|].
  apply cumul_Refl. exact data.2.2.2.2.2.
Qed.

(** The guard compares the motive at the scrutinee's indices with the
    branch's declared type, up to the conversions the two sides carry. *)
Theorem template_singleton_guard_correct {T L B answer}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
  (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
  (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B answer) :
  template_verdict Σ (D.ic_context d) (tSort p.(psort)) (D.ic_left d) (D.ic_right d) answer.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  pose proof (closed := wf_local_closed_context (wfΣ := wfΣ) data.2.2.2.1).
  unfold template_verdict in *. split.
  - intro accepted. destruct ((proj1 compared) accepted) as [converted]. apply sq.
    eapply cumul_Trans; [exact closed|exact left|].
    eapply cumul_Trans; [exact closed|exact converted|]. now apply cumul_Sym.
  - intros [guard]. apply (proj2 compared). apply sq.
    eapply cumul_Trans; [exact closed|apply cumul_Sym; exact left|].
    eapply cumul_Trans; [exact closed|exact guard|exact right].
Qed.

Corollary template_singleton_accepted_sound {T L B}
  (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
  (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
  (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B true) :
  ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (D.ic_reduct d) T ∥.
Proof.
  destruct ((proj1 (template_singleton_guard_correct typed left right compared)) eq_refl) as [guard].
  apply sq. exact (ComputationalSoundness.irrelevant_iota_step_comparison_sound wfΣ
    d fields guard typed).
Qed.

(** The left side of the guard is the source result type itself, so after
    lifting it is [D.ic_left d]. *)
Lemma template_singleton_motive_application {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans p.(pindices)) (trans c) =
  Some (trans (D.case_result_type ci d.(D.ic_mdecl) d.(D.ic_idecl) p p.(pindices) c)).
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  unfold template_motive_application. rw (template_singleton_motive_term typed block body) /=.
  unfold D.case_result_type, case_type.
  rw trans_mkApps_app_spine.
  - pose proof (walk := case_predicate_ctx_inst (wfΣ := wfΣ) (typing_wf_local scrutinee)
      d.(D.ic_declared) side scrutinee).
    pose proof (bound := ctx_inst_length walk). now rw context_assumptions_rev in bound.
  - now rw map_app.
Qed.

Theorem template_singleton_motive {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  {R : term &
    (template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans p.(pindices)) (trans c) = Some (trans R)) *
    cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) (lift0 #|Δ| R) (tSort p.(psort))}.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  exists (D.case_result_type ci d.(D.ic_mdecl) d.(D.ic_idecl) p p.(pindices) c).
  split; [exact (template_singleton_motive_application typed block body)|].
  apply cumul_Refl. exact data.2.2.2.2.1.
Qed.

End GuardSimulation.

Section SingletonComputation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (universes : template_universe_comparison)
  {Γ ci p c brs} (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (D.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

Lemma template_singleton_permission rawid
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  rawid.(Ast.Env.ind_kelim) = IntoAny.
Proof.
  pose proof (allowed := d.(D.ic_elimination) Sort.type0).
  rw (template_translated_elimination _ _ _ _ _ _ body) in allowed.
  destruct rawid.(Ast.Env.ind_kelim); try reflexivity; discriminate allowed.
Qed.

(** The equation includes both guard outcomes and the syntactic fixed point.
    The motive is instantiated at the indices the match stores, so the
    scrutinee is never read: only the type comparison is recursive. *)
Theorem template_case_step_singleton reduce sort_of compare
  {rawmd rawid R B guard}
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid))
  (motive : template_motive_application ci rawmd rawid (template_erased_predicate p)
    (map trans p.(pindices)) (trans c) = Some (trans R))
  (branch : template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
      #|d.(D.ic_mdecl).(ind_params)|
      (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
    0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans B))
  (compared : template_compare_types compare (trans_local (D.ic_context d))
    (trans (lift0 #|Δ| R)) (trans B) = Some guard) :
  template_case_step declarations universes reduce sort_of compare (trans_local Γ)
    ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
  if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
    if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
    then Some (trans (tCase ci p c brs)) else reduce (trans_local Γ) (trans (D.ic_reduct d))
  else Some (trans (tCase ci p c brs)).
Proof.
  pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
  unfold template_case_step.
  rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) d.(D.ic_relevance).
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) d.(D.ic_one_constructor)
    raw_branches (template_singleton_permission rawid body).
  cbn [map].
  rw template_constructor_proof_fields.
  try change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))).
  rw motive.
  cbn [template_erased_branch]. rw branch /=.
  rw -(template_singleton_context_trans d) trans_local_length -trans_lift compared /=.
  destruct (template_singleton_reduct_trans d) as [values [computed reduct]].
  rw trans_local_length in computed.
  rw computed /= reduct. reflexivity.
Qed.

(** Rejection and the syntactic fixed point require no bound for reducing
    the reduct. *)
Theorem template_singleton_dispatch_eventually {rawmd rawid R B read_sort guard} result
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid))
  (motive : template_motive_application ci rawmd rawid (template_erased_predicate p)
    (map trans p.(pindices)) (trans c) = Some (trans R))
  (branch : template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
      #|d.(D.ic_mdecl).(ind_params)|
      (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
    0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans B)) :
  eventually (fun fuel => template_compare_with fuel (template_compare_worker declarations universes fuel)
    (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
    (trans (lift0 #|Δ| R)) (trans B) = Some guard) ->
  (constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true -> eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs)) = false ->
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (trans (D.ic_reduct d)) = Some result)) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tCase ci p c brs)) =
    if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs)) else Some result
    else Some (trans (tCase ci p c brs))).
Proof.
  intros compared continuation.
  assert (after : eventually (fun fuel =>
    (if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs))
      else template_whnf declarations universes fuel (trans_local Γ) (trans (D.ic_reduct d))
     else Some (trans (tCase ci p c brs))) =
    if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs)) else Some result
    else Some (trans (tCase ci p c brs)))).
  { destruct (constructor_fields_are_proofs d.(D.ic_cdecl)); cbn in *; [|exists 0; reflexivity].
    destruct guard.
    - destruct (eqb_template_term _ _) eqn:fixed_point.
      + exists 0. reflexivity.
      + exact (continuation eq_refl eq_refl).
    - exists 0. reflexivity. }
  destruct (eventually_pair _ _ compared after) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [compared' after'].
  rw -(template_compare_types_at_sort declarations universes fuel _ read_sort) in compared'.
  change (template_whnf declarations universes (S fuel) (trans_local Γ)
    (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) =
    if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs)) else Some result
    else Some (trans (tCase ci p c brs))).
  rw template_whnf_case_next.
  rw (template_case_step_singleton _ _ _ body lookup motive branch compared').
  exact after'.
Qed.

(** A successful guard transfers the reduct's bound even when the
    erased reduct is syntactically identical to the source. *)
Theorem template_singleton_eventually {rawmd rawid R B read_sort guard} result
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid))
  (motive : template_motive_application ci rawmd rawid (template_erased_predicate p)
    (map trans p.(pindices)) (trans c) = Some (trans R))
  (branch : template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
      #|d.(D.ic_mdecl).(ind_params)|
      (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
    0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans B)) :
  eventually (fun fuel => template_compare_with fuel (template_compare_worker declarations universes fuel)
    (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
    (trans (lift0 #|Δ| R)) (trans B) = Some guard) ->
  (constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true ->
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (trans (D.ic_reduct d)) = Some result)) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tCase ci p c brs)) =
    if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 intros compared continuation.
 pose proof (dispatched := template_singleton_dispatch_eventually result body lookup motive
   branch compared (fun accepted _ => continuation accepted)).
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl)); cbn [andb] in *; [|exact dispatched].
 destruct guard; [|exact dispatched].
 destruct (eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))) eqn:fixed.
 - assert (same : trans (D.ic_reduct d) = trans (tCase ci p c brs)).
   { change (eqb (trans (D.ic_reduct d)) (trans (tCase ci p c brs)) = true) in fixed.
     now apply ReflectEq.eqb_eq in fixed. }
   change (eventually (fun fuel => template_whnf declarations universes fuel
     (trans_local Γ) (trans (tCase ci p c brs)) = Some result)).
   rw -same. exact (continuation eq_refl).
 - exact dispatched.
Qed.

(** A single local simulation rule derives the computed motive witness and
    combines the semantic guard, evaluator equation and accepted reduction.
    The smaller comparator call is the induction hypothesis. *)
Theorem template_singleton_simulation {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid)) :
  {R : term & {B : term & forall reduce sort_of compare guard,
    template_compare_types compare (trans_local (D.ic_context d))
      (trans (lift0 #|Δ| R)) (trans B) = Some guard ->
    template_verdict Σ (D.ic_context d) (tSort p.(psort)) (lift0 #|Δ| R) B guard ->
    template_verdict Σ (D.ic_context d) (tSort p.(psort)) (D.ic_left d) (D.ic_right d) guard /\
    (template_case_step declarations universes reduce sort_of compare (trans_local Γ)
      ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
      if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
        if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
        then Some (trans (tCase ci p c brs)) else reduce (trans_local Γ) (trans (D.ic_reduct d))
      else Some (trans (tCase ci p c brs))) /\
    (constructor_fields_are_proofs d.(D.ic_cdecl) = true -> guard = true -> ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (D.ic_reduct d) T ∥)}}.
Proof.
  destruct (template_singleton_motive wfΣ d typed block body) as [R [motive left]].
  destruct (template_singleton_branch_type wfΣ d typed block body) as [B [branch right]].
  exists R, B. intros reduce sort_of compare guard compared correct.
  split.
  - exact (template_singleton_guard_correct wfΣ d typed left right correct).
  - split.
    + exact (template_case_step_singleton reduce sort_of compare body lookup
        motive branch compared).
    + intros fields accepted. subst guard.
      exact (template_singleton_accepted_sound wfΣ d fields typed left right correct).
Qed.
End SingletonComputation.
