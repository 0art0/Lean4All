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
  TemplateConversionComparison TemplateConversionCaseTransport TemplateMetadataCompleteness TemplateSyntaxEquality.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.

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

Lemma template_singleton_body_typing {T} (typed : typing Σ Γ (tCase ci p c brs) T) :
  typing Σ (D.ic_context d) d.(D.ic_branch).(bbody) (D.ic_right d).
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side [[size branches] rest]]]].
  assert (constructor : nth_error d.(D.ic_idecl).(ind_ctors) 0 = Some d.(D.ic_cdecl)).
  { now rw d.(D.ic_one_constructor). }
  assert (branch : nth_error brs 0 = Some d.(D.ic_branch)).
  { exact (f_equal (fun bs => nth_error bs 0) d.(D.ic_one_branch)). }
  exact (All2i_nth_error branches constructor branch).2.2.1.
Qed.

(** The inferred branch type may differ from the declared branch type.
    Typing uniqueness supplies precisely the conversion used by the guard. *)
Theorem template_singleton_guard_correct {T L B answer}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
  (branch_type : typing Σ (D.ic_context d) d.(D.ic_branch).(bbody) B)
  (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B answer) :
  template_verdict Σ (D.ic_context d) (tSort p.(psort)) (D.ic_left d) (D.ic_right d) answer.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  pose proof (right := ComputationalSoundness.chain_comparison_at_sort wfΣ
    (typing_unique wfΣ (D.ic_context d) _ _ _ (template_singleton_body_typing typed) branch_type)
    data.2.2.2.2.2).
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
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
  (branch_type : typing Σ (D.ic_context d) d.(D.ic_branch).(bbody) B)
  (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B true) :
  ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (D.ic_reduct d) T ∥.
Proof.
  destruct ((proj1 (template_singleton_guard_correct typed left branch_type compared)) eq_refl) as [guard].
  apply sq. exact (ComputationalSoundness.irrelevant_iota_step_comparison_sound wfΣ
    d guard typed).
Qed.

Theorem template_singleton_motive {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  {R : term &
    (template_motive_apply rawmd rawid (template_erased_predicate p) (map trans p.(pindices)) (trans c) = Some (trans R)) *
    cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) (lift0 #|Δ| R) (tSort p.(psort))}.
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  destruct (template_case_motive_sound wfΣ d.(D.ic_declared) returned scrutinee side block body)
    as [R [computed converted]].
  exists R. split; [exact computed|].
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  exact (weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := Δ) data.2.2.2.1
    (typing_closed_context (wfΣ := wfΣ) typed) converted).
Qed.

Theorem template_singleton_motive_from_exposed_head
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {T rawmd rawid inst args}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) inst args))
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  {R : term &
    (template_motive_apply rawmd rawid (template_erased_predicate p)
      (map trans (skipn ci.(ci_npar) args)) (trans c) = Some (trans R)) *
    cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d)
      (lift0 #|Δ| R) (tSort p.(psort))}.
Proof.
  destruct (template_case_motive_from_exposed_head wfΣ hInj hNorm typed
    d.(D.ic_declared) scrutinee block body) as [R [computed converted]].
  exists R. split; [exact computed|].
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  exact (weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := Δ) data.2.2.2.1
    (typing_closed_context (wfΣ := wfΣ) typed) converted).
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
    Its reader and comparison equations are the recursive induction premises. *)
Theorem template_case_step_singleton_exposed_head reduce sort_of infer compare
  {T rawmd rawid C R B read_sort guard inst args}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid))
  (read_c : infer (trans_local Γ) (trans c) = Some (trans C))
  (exposed : reduce (trans_local Γ) (trans C) =
    Some (trans (tInd ci.(ci_ind) inst args)))
  (motive : template_motive_apply rawmd rawid (template_erased_predicate p)
    (map trans (skipn ci.(ci_npar) args)) (trans c) = Some (trans R))
  (read_body : infer (trans_local (D.ic_context d)) (trans d.(D.ic_branch).(bbody)) = Some (trans B))
  (sorted : sort_of (trans_local (D.ic_context d)) (trans (lift0 #|Δ| R)) = Some read_sort)
  (compared : compare (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
    (trans (lift0 #|Δ| R)) (trans B) = Some guard) :
  template_case_step declarations universes reduce sort_of infer compare (trans_local Γ)
    ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
  if guard then
    if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
    then Some (trans (tCase ci p c brs)) else reduce (trans_local Γ) (trans (D.ic_reduct d))
  else Some (trans (tCase ci p c brs)).
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  pose proof (parameters := template_case_parameters wfΣ d.(D.ic_declared) side).
  pose proof (consistent := D.ncc_instance _ _ _ _ _ _ d.(D.ic_constraints)).
  pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
  unfold template_case_step.
  rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) d.(D.ic_relevance).
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) d.(D.ic_one_constructor)
    raw_branches (template_singleton_permission rawid body).
  cbn [map]. rw read_c exposed.
  cbn [trans]. rw (AstUtils.decompose_app_mkApps (Ast.tInd _ _) _ eq_refl).
  cbn [template_erased_predicate]. rw ReflectEq.eqb_refl -map_skipn.
  rw motive.
  rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters d.(D.ic_branch_context)).
  rw -(template_singleton_branch_context d).
  cbn [template_erased_branch].
  rw -(template_singleton_context_trans d) read_body trans_local_length -trans_lift sorted compared /=.
  destruct (template_singleton_reduct_trans d) as [values [computed reduct]].
  rw trans_local_length in computed.
  rw computed /= reduct. reflexivity.
Qed.

Theorem template_case_step_singleton reduce sort_of infer compare
  {T rawmd rawid C R B read_sort guard}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid))
  (read_c : infer (trans_local Γ) (trans c) = Some (trans C))
  (exposed : reduce (trans_local Γ) (trans C) =
    Some (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))))
  (motive : template_motive_apply rawmd rawid (template_erased_predicate p)
    (map trans p.(pindices)) (trans c) = Some (trans R))
  (read_body : infer (trans_local (D.ic_context d)) (trans d.(D.ic_branch).(bbody)) = Some (trans B))
  (sorted : sort_of (trans_local (D.ic_context d)) (trans (lift0 #|Δ| R)) = Some read_sort)
  (compared : compare (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
    (trans (lift0 #|Δ| R)) (trans B) = Some guard) :
  template_case_step declarations universes reduce sort_of infer compare (trans_local Γ)
    ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
  if guard then
    if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
    then Some (trans (tCase ci p c brs)) else reduce (trans_local Γ) (trans (D.ic_reduct d))
  else Some (trans (tCase ci p c brs)).
Proof.
  eapply template_case_step_singleton_exposed_head;
    [exact typed|exact block|exact body|exact lookup|exact read_c|exact exposed|
      |exact read_body|exact sorted|exact compared].
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  assert (count : #|p.(pparams)| = ci.(ci_npar)).
  { destruct side. exact (eq_trans (proj1 wf_pred) eq_npars). }
  rw -count skipn_app skipn_all Nat.sub_diag /=. exact motive.
Qed.

(** Rejection and the syntactic fixed point require no bound for reducing
    the reduct. All inferred types remain fixed outside the fuel bound. *)
Theorem template_singleton_dispatch_eventually {T rawmd rawid C R B read_sort guard inst args} result
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid))
  (motive : template_motive_apply rawmd rawid (template_erased_predicate p)
    (map trans (skipn ci.(ci_npar) args)) (trans c) = Some (trans R)) :
  eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans c) = Some (trans C)) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans C) =
    Some (trans (tInd ci.(ci_ind) inst args))) ->
  eventually (fun fuel => template_infer declarations universes fuel (trans_local (D.ic_context d))
    (trans d.(D.ic_branch).(bbody)) = Some (trans B)) ->
  eventually (fun fuel => template_sort declarations universes fuel (trans_local (D.ic_context d))
    (trans (lift0 #|Δ| R)) = Some read_sort) ->
  eventually (fun fuel => template_compare_with fuel (template_compare_worker declarations universes fuel)
    (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
    (trans (lift0 #|Δ| R)) (trans B) = Some guard) ->
  (guard = true -> eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs)) = false ->
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (trans (D.ic_reduct d)) = Some result)) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tCase ci p c brs)) =
    if guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs)) else Some result
    else Some (trans (tCase ci p c brs))).
Proof.
  intros read_c exposed read_body sorted compared continuation.
  assert (after : eventually (fun fuel =>
    (if guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs))
      else template_whnf declarations universes fuel (trans_local Γ) (trans (D.ic_reduct d))
     else Some (trans (tCase ci p c brs))) =
    if guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs)) else Some result
    else Some (trans (tCase ci p c brs)))).
  { destruct guard.
    - destruct (eqb_template_term _ _) eqn:fixed_point.
      + exists 0. reflexivity.
      + exact (continuation eq_refl eq_refl).
    - exists 0. reflexivity. }
  destruct (eventually_pair _ _ read_c
    (eventually_pair _ _ exposed (eventually_pair _ _ read_body
      (eventually_pair _ _ sorted (eventually_pair _ _ compared after))))) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [read_c' [exposed' [read_body' [sorted' [compared' after']]]]].
  change (template_whnf declarations universes (S fuel) (trans_local Γ)
    (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) =
    if guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs)) else Some result
    else Some (trans (tCase ci p c brs))).
  rw template_whnf_case_next.
  rw (template_case_step_singleton_exposed_head _ _ _ _ typed block body lookup
    read_c' exposed' motive read_body' sorted' compared').
  exact after'.
Qed.

(** A successful guard transfers the reduct's bound even when the
    erased reduct is syntactically identical to the source. *)
Theorem template_singleton_eventually {T rawmd rawid C R B read_sort guard inst args} result
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid))
  (motive : template_motive_apply rawmd rawid (template_erased_predicate p)
    (map trans (skipn ci.(ci_npar) args)) (trans c) = Some (trans R)) :
  eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans c) = Some (trans C)) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans C) =
    Some (trans (tInd ci.(ci_ind) inst args))) ->
  eventually (fun fuel => template_infer declarations universes fuel (trans_local (D.ic_context d))
    (trans d.(D.ic_branch).(bbody)) = Some (trans B)) ->
  eventually (fun fuel => template_sort declarations universes fuel (trans_local (D.ic_context d))
    (trans (lift0 #|Δ| R)) = Some read_sort) ->
  eventually (fun fuel => template_compare_with fuel (template_compare_worker declarations universes fuel)
    (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
    (trans (lift0 #|Δ| R)) (trans B) = Some guard) ->
  (guard = true ->
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (trans (D.ic_reduct d)) = Some result)) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tCase ci p c brs)) =
    if guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 intros read_c exposed read_body sorted compared continuation.
 pose proof (dispatched := template_singleton_dispatch_eventually result typed block body lookup motive
   read_c exposed read_body sorted compared (fun accepted _ => continuation accepted)).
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
    The smaller reader and comparator calls are the induction hypotheses. *)
Theorem template_singleton_simulation
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {T rawmd rawid inst args}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) inst args))
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid)) :
  {R : term & forall reduce sort_of infer compare C B read_sort guard,
    infer (trans_local Γ) (trans c) = Some (trans C) ->
    reduce (trans_local Γ) (trans C) =
      Some (trans (tInd ci.(ci_ind) inst args)) ->
    typing Σ (D.ic_context d) d.(D.ic_branch).(bbody) B ->
    infer (trans_local (D.ic_context d)) (trans d.(D.ic_branch).(bbody)) = Some (trans B) ->
    sort_of (trans_local (D.ic_context d)) (trans (lift0 #|Δ| R)) = Some read_sort ->
    compare (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
      (trans (lift0 #|Δ| R)) (trans B) = Some guard ->
    template_verdict Σ (D.ic_context d) (tSort p.(psort)) (lift0 #|Δ| R) B guard ->
    template_verdict Σ (D.ic_context d) (tSort p.(psort)) (D.ic_left d) (D.ic_right d) guard /\
    (template_case_step declarations universes reduce sort_of infer compare (trans_local Γ)
      ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
      if guard then
        if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
        then Some (trans (tCase ci p c brs)) else reduce (trans_local Γ) (trans (D.ic_reduct d))
      else Some (trans (tCase ci p c brs))) /\
    (guard = true -> ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (D.ic_reduct d) T ∥)}.
Proof.
  destruct (template_singleton_motive_from_exposed_head wfΣ d hInj hNorm
    typed scrutinee block body) as [R [motive left]].
  exists R. intros reduce sort_of infer compare C B read_sort guard
    read_c exposed branch_type read_body sorted compared correct.
  split.
  - exact (template_singleton_guard_correct wfΣ d typed left branch_type correct).
  - split.
    + exact (template_case_step_singleton_exposed_head reduce sort_of infer compare typed block body lookup
        read_c exposed motive read_body sorted compared).
    + intro accepted. subst guard.
      exact (template_singleton_accepted_sound wfΣ d typed left branch_type correct).
Qed.
End SingletonComputation.
