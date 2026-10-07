(* Distributed under the terms of the MIT license. *)
(** * Completeness of declared inductive and constructor heads *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCtxInst
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICWfUniverses PCUICEquality
  PCUICSubstitution PCUICGlobalEnv PCUICClosedTyp PCUICAnnotatedBeta PCUICCases PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateElaborationCompleteness
  TemplateMetadataCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICSubstCongr.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ExactArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw)).

Definition exact_argument_inference Γ arg : Type :=
  forall hwΓ, {result & (infer Γ hwΓ (trans arg) = Some result) * (result.π1 = arg)}.

(** Canonical telescope variables are recovered exactly. Checking their types
    may use conversion, but keeps the inferred subjects. *)
Lemma walk_exact_arguments_complete {Γ args Δ}
    (typed : ctx_inst (typing Σ) Γ args Δ)
    (ready : All (exact_argument_inference Γ) args) fuel (enough : #|Δ| <= fuel)
    (hwΓ : wf_local Σ Γ) (hwΔ : wf_local Σ (Γ ,,, List.rev Δ)) :
  {result & (walk_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer fuel Γ hwΓ Δ hwΔ (map trans args) = Some result) * (result.π1 = args)}.
Proof.
  induction typed as [|na sd A a args Δ ha tail ih|na sd b A args Δ tail ih]
    in ready, fuel, enough, hwΔ |- *.
  - destruct fuel; eexists; split; reflexivity.
  - depelim ready. destruct fuel as [|fuel]; [cbn in enough; lia|].
    cbn [walk_arguments vass vdef List.map].
    destruct (e hwΓ) as [[inferred_a [I [hI readI]]] [accepted same]].
    cbn in same. subst inferred_a. rw accepted.
    pose (hA := unlift_TypUniv (All_local_env_tip (telescope_head hwΔ)).2).
    destruct (check_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      hA (existT _ a (existT _ I (hI, readI))) ha) as [[a' [ha' readback']] [checked retained]].
    cbn in retained. rename retained into equal.
    subst a'. rw checked.
    assert (bound : #|subst_telescope [a] 0 Δ| <= fuel).
    { rw PCUICCtxInst.subst_telescope_length. cbn in enough. lia. }
    destruct (ih ready fuel bound (telescope_argument_context wfΣ hwΔ ha')) as [result [success rest]].
    rw success. destruct result as [args' [typed' readargs']].
    eexists. split; [reflexivity|]. change (a :: args' = a :: args). cbn in rest. now rw rest.
  - destruct fuel as [|fuel]; [cbn in enough; lia|]. cbn [walk_arguments vass vdef].
    assert (bound : #|subst_telescope [b] 0 Δ| <= fuel).
    { rw PCUICCtxInst.subst_telescope_length. cbn in enough. lia. }
    destruct (ih ready fuel bound (telescope_definition_context wfΣ hwΔ)) as [result [success rest]].
    rw success. destruct result as [args' [typed' readargs']].
    eexists. split; [reflexivity|exact rest].
Qed.
End ExactArguments.

Section TelescopeAbstractions.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Changing the base type or its universe changes cached codomains throughout
    eta expansion. Those changes are compared by ordinary PCUIC conversion. *)
Lemma reconstructed_telescope_abstraction {Γ Δ t t' T T' s s'}
    (typed : typing Σ (Γ ,,, Δ) t T) (sorted : typing Σ (Γ ,,, Δ) T (tSort s))
    (typed' : typing Σ (Γ ,,, Δ) t' T') (sorted' : typing Σ (Γ ,,, Δ) T' (tSort s'))
    (subjects : cumulSpec0 typing Σ (Γ ,,, Δ) Conv t t' T) :
  cumulSpec0 typing Σ Γ Conv
    (it_mkLambda_or_LetIn Δ T s t) (it_mkLambda_or_LetIn Δ T' s' t')
    (it_type_of_lambda_or_LetIn Δ (T, s)).1.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in t, t', T, T', s, s', typed, sorted, typed', sorted', subjects |- *; cbn.
  - exact subjects.
  - pose proof (hj := (All_local_env_tip (typing_wf_local typed)).2).
    pose proof (types := chain_conversion_at_sort wfΣ
      (typing_unique wfΣ _ t' T T' (cumul_typing wfΣ _ Conv t t' T subjects).2 typed') sorted).
    eapply ih.
    + eapply type_LetIn; eassumption.
    + exact (substitution_let sorted).
    + eapply type_LetIn; eassumption.
    + exact (substitution_let sorted').
    + eapply cumul_LetIn; try eassumption; try reflexivity.
      * exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
      * apply cumul_Refl. exact (unlift_TermTyp hj).
      * apply cumul_Refl. exact (unlift_TypUniv hj).
  - pose proof (hj := (All_local_env_tip (typing_wf_local typed)).2).
    pose proof (types := chain_conversion_at_sort wfΣ
      (typing_unique wfΣ _ t' T T' (cumul_typing wfΣ _ Conv t t' T subjects).2 typed') sorted).
    pose proof (sorts := reconstructed_domain_sort wfΣ hInj hNorm types sorted').
    eapply ih.
    + eapply type_Lambda; eassumption.
    + eapply type_Prod; eassumption.
    + eapply type_Lambda; eassumption.
    + eapply type_Prod; eassumption.
    + eapply cumul_Lambda; try eassumption; try reflexivity.
      * exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
      * exact (typing_wf_sort wfΣ sorted').
      * apply cumul_Refl. exact (unlift_TypUniv hj).
Qed.
End TelescopeAbstractions.

Lemma ctx_inst_argument_typings {cf : checker_flags} {Σ : global_env_ext} {Γ args Δ}
    (typed : ctx_inst (typing Σ) Γ args Δ) : All (fun a => {A & typing Σ Γ a A}) args.
Proof. induction typed; [constructor|constructor; [now exists t|assumption]|assumption]. Qed.

Definition is_variable (t : term) : bool :=
  match t with tRel _ => true | _ => false end.

Section CanonicalVariables.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search :=
  (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).

Lemma infer_variable_exact fuel {Γ n A} (typed : typing Σ Γ (tRel n) A) (hwΓ : wf_local Σ Γ) :
  {result & (search (S fuel) Γ hwΓ (Ast.tRel n) = Some result) * (result.π1 = tRel n)}.
Proof.
  destruct (principal_type_complete wfΣ typed) as [T [found principal]].
  cbn [principal_type] in found.
  destruct (nth_error Γ n) as [decl|] eqn:lookup; [|discriminate found].
  cbn [infer_template]. eapply from_some_complete; [exact lookup|]. intro certificate.
  eexists. split; reflexivity.
Qed.

Lemma canonical_variables_ready fuel {Γ args}
    (typed : All (fun a => {A & typing Σ Γ a A}) args)
    (variables : Forall (fun a => is_variable a = true) args) :
  All (exact_argument_inference (search (S fuel)) Γ) args.
Proof.
  induction typed as [|a args [A ha] rest ih]; [constructor|].
  pose proof (variable := Forall_inv variables).
  pose proof (variables' := Forall_inv_tail variables).
  constructor; [|now apply ih].
  destruct a; cbn [is_variable] in variable; try discriminate variable.
  intro hwΓ. exact (infer_variable_exact fuel ha hwΓ).
Qed.

Lemma extended_variables_ready fuel {Γ Δ}
    (typed : ctx_inst (typing Σ) (Γ ,,, Δ) (to_extended_list Δ) (List.rev Δ)) :
  All (exact_argument_inference (search (S fuel)) (Γ ,,, Δ)) (to_extended_list Δ).
Proof.
  apply canonical_variables_ready; [exact (ctx_inst_argument_typings typed)|].
  eapply Forall_impl; [exact (to_extended_list_lift_above Δ)|].
  intros a [n [same bound]]. now subst a.
Qed.
End CanonicalVariables.

Section EtaHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw)).

Lemma infer_inductive_eta_complete {Γ ind u md id} (hwΓ : wf_local Σ Γ)
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) (Γ ,,, ind_telescope md id u)
      (to_extended_list (ind_telescope md id u)) (List.rev (ind_telescope md id u)))
    (ready : All (exact_argument_inference infer (Γ ,,, ind_telescope md id u))
      (to_extended_list (ind_telescope md id u))) :
  {result & (infer_inductive_head wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer Γ hwΓ ind u = Some result) *
    (result.π1 = it_mkLambda_or_LetIn (ind_telescope md id u) (tSort id.(ind_sort)@[u])
      (Sort.super id.(ind_sort)@[u]) (tInd ind u (to_extended_list (ind_telescope md id u))))}.
Proof.
  pose proof (lookup := declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_inductive_lookup_gen in lookup.
  change (lookup_inductive Σ ind = Some (md, id)) in lookup.
  unfold infer_inductive_head. eapply from_some_complete; [exact lookup|]. intro certificate.
  cbn [fst snd].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [accepted|rejected];
    [|exfalso; exact (rejected instance)].
  match goal with
  | |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ ?hwΓ' _ ?hwΔ _] =>
    destruct (walk_exact_arguments_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer typed ready #|ind_telescope md id u| ltac:(rw List.length_rev; reflexivity) hwΓ' hwΔ)
      as [arguments [success same]]
  end.
  rw success. destruct arguments as [args [hargs readargs]]. cbn in same.
  destruct (Classes.eq_dec args (to_extended_list (ind_telescope md id u))) as [equal|different];
    [|exfalso; exact (different same)].
  eexists. split; reflexivity.
Qed.

Lemma infer_constructor_eta_complete {Γ ind k u md id cd} (hwΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) (Γ ,,, cstr_telescope ind md cd u)
      (to_extended_list (cstr_telescope ind md cd u)) (List.rev (cstr_telescope ind md cd u)))
    (ready : All (exact_argument_inference infer (Γ ,,, cstr_telescope ind md cd u))
      (to_extended_list (cstr_telescope ind md cd u))) :
  {result & (infer_constructor_head wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer Γ hwΓ ind k u = Some result) *
    (result.π1 = it_mkLambda_or_LetIn (cstr_telescope ind md cd u)
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u)))
      id.(ind_sort)@[u] (tConstruct ind k u (to_extended_list (cstr_telescope ind md cd u))))}.
Proof.
  pose proof (lookup := declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_constructor_lookup_gen in lookup.
  change (lookup_constructor Σ ind k = Some (md, id, cd)) in lookup.
  unfold infer_constructor_head. eapply from_some_complete; [exact lookup|]. intro certificate.
  cbn [fst snd].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [accepted|rejected];
    [|exfalso; exact (rejected instance)].
  match goal with
  | |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ ?hwΓ' _ ?hwΔ _] =>
    destruct (walk_exact_arguments_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer typed ready #|cstr_telescope ind md cd u| ltac:(rw List.length_rev; reflexivity) hwΓ' hwΔ)
      as [arguments [success same]]
  end.
  rw success. destruct arguments as [args [hargs readargs]]. cbn in same.
  destruct (Classes.eq_dec args (to_extended_list (cstr_telescope ind md cd u))) as [equal|different];
    [|exfalso; exact (different same)].
  eexists. split; reflexivity.
Qed.
End EtaHeads.

Section ConvertedArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw)).

Definition argument_inference_agreement Γ raw arg : Type :=
  forall hwΓ, {result & (infer Γ hwΓ raw = Some result) *
    {A & cumulSpec0 typing Σ Γ Conv arg result.π1 A}}.

(** The two substitution prefixes retain the arguments already recovered.
    Dependent domains and local definitions are compared using PCUIC's
    substitution congruence, rather than requiring literal annotation equality. *)
Lemma walk_converted_arguments_aux Γ tel :
  forall Δ σ σ' rawargs args,
    wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ->
    conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ ->
    ctx_inst (typing Σ) Γ args (subst_telescope σ 0 tel) ->
    All2 (argument_inference_agreement Γ) rawargs args ->
    forall fuel, #|tel| <= fuel -> forall hwΓ hwTel,
    {result & (walk_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        infer fuel Γ hwΓ (subst_telescope σ' 0 tel) hwTel rawargs = Some result) *
      cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
        Γ args result.π1 (subst_telescope σ 0 tel)}.
Proof.
  induction tel as [|[na [b|] T sd] tel ih];
    intros Δ σ σ' rawargs args hw hsub typed ready fuel enough hwΓ hwTel.
  - cbn in typed. depelim typed. depelim ready.
    destruct fuel; (eexists; split; [reflexivity|exact (PCUICCumulativitySpec.cumul_ctx_inst_nil (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A) Γ)]).
  - rw PCUICContextSubst.subst_telescope_cons in typed. cbn in typed. depelim typed.
    destruct fuel as [|fuel]; [cbn in enough; lia|].
    cbn in hw. rw /app_context -app_assoc in hw.
    pose proof (hwhead := (All_local_env_app_inv hw).1).
    pose proof (hwΔ := (All_local_env_tip hwhead).1).
    pose proof (hb := unlift_TermTyp (All_local_env_tip hwhead).2).
    pose proof (hbL := substitution (Δ := []) (conv_subslet2_left hsub) hb).
    pose proof (hbR := substitution (Δ := []) (conv_subslet2_right hsub) hb).
    pose proof (bodies := typing_subst_congr_list2 hwΓ hwΔ
      (cumul_ctx_pb_refl hwΔ) hsub hb).
    assert (extended : conv_subslet2 (Σ := Σ) Γ
      (subst0 σ b :: σ) (subst0 σ' b :: σ')
      (Δ ,, vdef na sd b T) (Δ ,, vdef na sd b T)).
    { econstructor; eassumption. }
    rw -(PCUICCtxInst.subst_app_telescope [subst0 σ b] σ 0 tel) in typed.
    revert hwTel. rw !PCUICContextSubst.subst_telescope_cons. intro hwTel.
    cbn [walk_arguments map_decl decl_body decl_name decl_type decl_sort option_map].
    match goal with |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ _ _ ?hwTail _] =>
      pose (tail_wf := hwTail)
    end.
    pose proof (tail_complete := ih (Δ ,, vdef na sd b T) _ _ _ _ hw extended typed ready fuel
      ltac:(cbn in enough; lia) hwΓ).
    rw (PCUICCtxInst.subst_app_telescope [subst0 σ' b] σ' 0 tel) in tail_complete.
    cbn [List.length Nat.add] in tail_complete.
    destruct (tail_complete tail_wf) as [result [success comparisons]].
    unfold tail_wf in success.
    rw success. destruct result as [args' [typed' readargs']].
    eexists. split; [reflexivity|]. constructor.
    rw (PCUICCtxInst.subst_app_telescope [subst0 σ b] σ 0 tel) in comparisons.
    exact comparisons.
  - rw PCUICContextSubst.subst_telescope_cons in typed. cbn in typed. depelim typed.
    depelim ready. destruct fuel as [|fuel]; [cbn in enough; lia|].
    cbn in hw. rw /app_context -app_assoc in hw.
    pose proof (hwhead := (All_local_env_app_inv hw).1).
    pose proof (hwΔ := (All_local_env_tip hwhead).1).
    pose proof (hT := unlift_TypUniv (All_local_env_tip hwhead).2).
    pose proof (types := typing_subst_congr_list2 hwΓ hwΔ
      (cumul_ctx_pb_refl hwΔ) hsub hT).
    match goal with h : argument_inference_agreement _ _ _ |- _ =>
      destruct (h hwΓ) as [inferred [accepted [A subjects]]]
    end.
    pose proof (subjects' := reconstructed_subject_retype wfΣ subjects t0).
    rw -(PCUICCtxInst.subst_app_telescope [i] σ 0 tel) in typed.
    revert hwTel. rw !PCUICContextSubst.subst_telescope_cons. intro hwTel.
    cbn [walk_arguments map_decl decl_body decl_name decl_type decl_sort option_map vass vdef].
    rw accepted.
    (* The expected sorting certificate is supplied by the telescope itself. *)
    match goal with |- context [check_inferred _ _ _ _ _ _ _ ?sorting _] =>
      destruct (check_reconstructed_cast wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        sorting types inferred subjects') as [[a'' [ha'' read_a'']] [checked' compared']]
    end.
    rw checked'.
    assert (extended' : conv_subslet2 (Σ := Σ) Γ (i :: σ) (a'' :: σ')
      (Δ ,, vass na sd T) (Δ ,, vass na sd T)).
    { econstructor; [exact hsub|exact t0|exact ha''|exact compared']. }
    match goal with |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ _ _ ?hwTail _] =>
      pose (tail_wf := hwTail)
    end.
    pose proof (tail_complete := ih (Δ ,, vass na sd T) _ _ _ _ hw extended' typed ready fuel
      ltac:(cbn in enough; lia) hwΓ).
    rw (PCUICCtxInst.subst_app_telescope [a''] σ' 0 tel) in tail_complete.
    cbn [List.length Nat.add] in tail_complete.
    destruct (tail_complete tail_wf) as [result [success comparisons]].
    unfold tail_wf in success.
    rw success. destruct result as [args' [typed' readargs']].
    eexists. split; [reflexivity|]. constructor; [exact compared'|].
    rw (PCUICCtxInst.subst_app_telescope [i] σ 0 tel) in comparisons.
    exact comparisons.
Qed.

Lemma walk_converted_arguments_complete {Γ tel rawargs args}
    (typed : ctx_inst (typing Σ) Γ args tel)
    (ready : All2 (argument_inference_agreement Γ) rawargs args)
    fuel (enough : #|tel| <= fuel) (hwΓ : wf_local Σ Γ)
    (hwTel : wf_local Σ (Γ ,,, List.rev tel)) :
  {result & (walk_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer fuel Γ hwΓ tel hwTel rawargs = Some result) *
    cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
      Γ args result.π1 tel}.
Proof.
  pose proof (complete := walk_converted_arguments_aux Γ tel [] [] [] rawargs args
    hwTel (conv_subslet2_nil Γ)).
  rw !PCUICCtxInst.subst_telescope_empty in complete.
  exact (complete typed ready fuel enough hwΓ hwTel).
Qed.
End ConvertedArguments.

Section SaturatedHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw)).

Theorem saturated_inductive_complete {Γ ind u md id rawargs args}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)))
    (ready : All2 (argument_inference_agreement infer Γ) rawargs args) :
  {result & (infer_saturated_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer Γ hwΓ (Ast.tInd ind u) rawargs = Some result) *
    cumulSpec0 typing Σ Γ Conv (tInd ind u args) result.π1 (tSort id.(ind_sort)@[u])}.
Proof.
  pose proof (lookup := declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_inductive_lookup_gen in lookup.
  change (lookup_inductive Σ ind = Some (md, id)) in lookup.
  cbn [infer_saturated_application]. eapply from_some_complete; [exact lookup|]. intro certificate.
  cbn [fst snd].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [accepted|rejected];
    [|exfalso; exact (rejected instance)].
  match goal with
  | |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ ?hwΓ' _ ?hwΔ _] =>
    destruct (walk_converted_arguments_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer typed ready #|ind_telescope md id u| ltac:(rw List.length_rev; reflexivity) hwΓ' hwΔ)
      as [arguments [success compared]]
  end.
  rw success. destruct arguments as [args' [hargs readargs]].
  eexists. split; [reflexivity|]. eapply cumul_Ind; try eassumption.
  apply cmp_universe_instance_refl; intro z; reflexivity.
Qed.

Theorem saturated_constructor_complete {Γ ind k u md id cd rawargs args}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)))
    (ready : All2 (argument_inference_agreement infer Γ) rawargs args) :
  {result & (infer_saturated_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer Γ hwΓ (Ast.tConstruct ind k u) rawargs = Some result) *
    cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) result.π1 (cstr_node_type ind md cd u args)}.
Proof.
  pose proof (lookup := declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_constructor_lookup_gen in lookup.
  change (lookup_constructor Σ ind k = Some (md, id, cd)) in lookup.
  cbn [infer_saturated_application]. eapply from_some_complete; [exact lookup|]. intro certificate.
  cbn [fst snd].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [accepted|rejected];
    [|exfalso; exact (rejected instance)].
  match goal with
  | |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ ?hwΓ' _ ?hwΔ _] =>
    destruct (walk_converted_arguments_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer typed ready #|cstr_telescope ind md cd u| ltac:(rw List.length_rev; reflexivity) hwΓ' hwΔ)
      as [arguments [success compared]]
  end.
  rw success. destruct arguments as [args' [hargs readargs]].
  eexists. split; [reflexivity|]. eapply cumul_Construct; try eassumption.
  apply cmp_universe_instance_refl; intro z; reflexivity.
Qed.
End SaturatedHeads.


Section GlobalSearch.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search :=
  (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).
Local Abbreviation agreement :=
  (inference_agreement wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).

Definition uniform_argument_reconstruction Γ rawargs args : Type :=
  eventually (fun fuel => forall Γ', conv_ctx Σ Γ' Γ ->
    All2 (argument_inference_agreement (search fuel) Γ') rawargs args).

(** Any proved inference completeness results can supply the argument walk,
    including nested global heads. No syntactic restriction is imposed here. *)
Lemma uniform_arguments_from_inference {Γ rawargs args}
    (children : All2 (fun raw arg => {A & uniform Γ raw arg A}) rawargs args) :
  uniform_argument_reconstruction Γ rawargs args.
Proof.
  induction children as [|raw arg raws args [A [head_bound head_complete]] tail ih].
  - exists 0. intros fuel enough Γ' contexts. constructor.
  - destruct ih as [tail_bound tail_complete].
    exists (Nat.max head_bound tail_bound). intros fuel enough Γ' contexts.
    constructor.
    + intro hwΓ'. destruct (head_complete fuel ltac:(lia) Γ' contexts hwΓ')
        as [result [found compared]].
      exists result. split; [exact found|now exists A].
    + exact (tail_complete fuel ltac:(lia) Γ' contexts).
Qed.

Theorem search_saturated_inductive_complete fuel {Γ ind u md id rawargs args}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)))
    (ready : All2 (argument_inference_agreement (search fuel) Γ) rawargs args) :
  agreement Γ (Ast.mkApps (Ast.tInd ind u) rawargs)
    (tInd ind u args) (tSort id.(ind_sort)@[u]) (S fuel) hwΓ.
Proof.
  destruct (saturated_inductive_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    (search fuel) hwΓ declared instance typed ready) as [result [found compared]].
  destruct rawargs as [|rawarg rawargs].
  - unfold inference_agreement. cbn [Ast.mkApps infer_template]. rw found.
    exists result. split; [reflexivity|exact compared].
  - unfold inference_agreement. cbn [Ast.mkApps infer_template infer_application].
    eapply when_verified_complete; [reflexivity|]. intro canonical.
    cbn [Ast.isApp]. rw found. destruct result as [t' [T' [ht' readback']]].
    eexists. split; [reflexivity|exact compared].
Qed.

Theorem search_saturated_constructor_complete fuel {Γ ind k u md id cd rawargs args}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)))
    (ready : All2 (argument_inference_agreement (search fuel) Γ) rawargs args) :
  agreement Γ (Ast.mkApps (Ast.tConstruct ind k u) rawargs)
    (tConstruct ind k u args) (cstr_node_type ind md cd u args) (S fuel) hwΓ.
Proof.
  destruct (saturated_constructor_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    (search fuel) hwΓ declared instance typed ready) as [result [found compared]].
  destruct rawargs as [|rawarg rawargs].
  - unfold inference_agreement. cbn [Ast.mkApps infer_template]. rw found.
    exists result. split; [reflexivity|exact compared].
  - unfold inference_agreement. cbn [Ast.mkApps infer_template infer_application].
    eapply when_verified_complete; [reflexivity|]. intro canonical.
    cbn [Ast.isApp]. rw found. destruct result as [t' [T' [ht' readback']]].
    eexists. split; [reflexivity|exact compared].
Qed.

Theorem uniform_reconstruction_Ind {Γ ind u md id rawargs args}
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)))
    (complete : uniform_argument_reconstruction Γ rawargs args) :
  uniform Γ (Ast.mkApps (Ast.tInd ind u) rawargs) (tInd ind u args) (tSort id.(ind_sort)@[u]).
Proof.
  destruct complete as [bound ready]. exists (S bound).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|fuel]; [lia|].
  eapply search_saturated_inductive_complete; try eassumption.
  - exact (ctx_inst_cumul_ctx (wfΣ := wfΣ) typed (conv_ctx_cumul_ctx contexts) hwΓ').
  - exact (ready fuel ltac:(lia) Γ' contexts).
Qed.

Theorem uniform_reconstruction_Construct {Γ ind k u md id cd rawargs args}
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)))
    (complete : uniform_argument_reconstruction Γ rawargs args) :
  uniform Γ (Ast.mkApps (Ast.tConstruct ind k u) rawargs) (tConstruct ind k u args)
    (cstr_node_type ind md cd u args).
Proof.
  destruct complete as [bound ready]. exists (S bound).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|fuel]; [lia|].
  eapply search_saturated_constructor_complete; try eassumption.
  - exact (ctx_inst_cumul_ctx (wfΣ := wfΣ) typed (conv_ctx_cumul_ctx contexts) hwΓ').
  - exact (ready fuel ltac:(lia) Γ' contexts).
Qed.
End GlobalSearch.

Section DeclaredHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).
Local Abbreviation uniform_args :=
  (uniform_argument_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).

Definition core_arguments_statement (j : elaboration_judgment) : Type :=
  match j with
  | ej_arguments Γ raws args Δ => List.forallb core_fragment raws = true ->
      wf_local Σ Γ -> uniform_args Γ raws args
  | _ => unit
  end.

(** The argument premises use the existing annotation derivation. Their
    completeness bounds combine independently of the declared telescope. *)
Theorem annotation_core_arguments_complete {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hApp normalize conversion_budget j) :
  core_arguments_statement j.
Proof.
  induction derivation; cbn [core_arguments_statement] in *; try exact tt.
  - intros supported hw. exists 0. intros fuel enough Γ' contexts. constructor.
  - intros supported hw. cbn in supported.
    apply andb_true_iff in supported as [head_supported tail_supported].
    destruct (annotation_core_fragment_complete wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel guards derivation1 head_supported hw) as [head_bound head_complete].
    destruct (IHderivation2 tail_supported hw) as [tail_bound tail_complete].
    exists (Nat.max head_bound tail_bound). intros fuel enough Γ' contexts.
    constructor.
    + intro hwΓ'. destruct (head_complete fuel ltac:(lia) Γ' contexts hwΓ')
        as [result [found compared]].
      exists result. split; [exact found|now exists A].
    + exact (tail_complete fuel ltac:(lia) Γ' contexts).
  - intros supported hw. exact (IHderivation supported hw).
Qed.

Theorem annotation_inductive_head_complete {Γ ind u md id rawargs args}
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (arguments : annotation_derivation wfΣ hInj hNorm hApp normalize conversion_budget
      (ej_arguments Γ rawargs args (List.rev (ind_telescope md id u))))
    (supported : List.forallb core_fragment rawargs = true) (hwΓ : wf_local Σ Γ) :
  uniform Γ (Ast.mkApps (Ast.tInd ind u) rawargs) (tInd ind u args) (tSort id.(ind_sort)@[u]).
Proof.
  eapply uniform_reconstruction_Ind; [exact declared|exact instance| |].
  - exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget arguments hwΓ).
  - exact (annotation_core_arguments_complete arguments supported hwΓ).
Qed.

Theorem annotation_constructor_head_complete {Γ ind k u md id cd rawargs args}
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (arguments : annotation_derivation wfΣ hInj hNorm hApp normalize conversion_budget
      (ej_arguments Γ rawargs args (List.rev (cstr_telescope ind md cd u))))
    (supported : List.forallb core_fragment rawargs = true) (hwΓ : wf_local Σ Γ) :
  uniform Γ (Ast.mkApps (Ast.tConstruct ind k u) rawargs) (tConstruct ind k u args)
    (cstr_node_type ind md cd u args).
Proof.
  eapply uniform_reconstruction_Construct; [exact declared|exact instance| |].
  - exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget arguments hwΓ).
  - exact (annotation_core_arguments_complete arguments supported hwΓ).
Qed.
End DeclaredHeads.

Lemma from_some_result {X Y : Type} reading next (result : Y)
    (success : @from_some X Y reading next = Some result) :
  {value & {found : reading = Some value & next value found = Some result}}.
Proof.
  destruct reading as [value|]; [|discriminate success].
  exists value, eq_refl. exact success.
Qed.

Lemma empty_argument_result {cf : checker_flags} {Σ : global_env_ext} {Γ Δ}
    (result : argument_result (Σ := Σ) Γ [] Δ) : result.π1 = [].
Proof.
  destruct result as [args [typed readback]]. cbn.
  pose proof (same := All2_length readback). rw List.length_map in same.
  destruct args; [reflexivity|cbn in same; lia].
Qed.

Lemma app_spine_tel_empty Δ s T σ : app_spine_tel Δ s T σ [] = [].
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in σ |- *; cbn; auto.
Qed.

Section EmptyEta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma empty_telescope_eta_conversion {Γ Δ t T s t0}
    (empty : ctx_inst (typing Σ) Γ [] (List.rev Δ))
    (typed : typing Σ (Γ ,,, Δ) t T) (sorted : typing Σ (Γ ,,, Δ) T (tSort s))
    (collapsed : forall σ, context_subst Δ [] σ -> subst0 σ t = t0) :
  cumulSpec0 typing Σ Γ Conv (it_mkLambda_or_LetIn Δ T s t) t0
    (it_type_of_lambda_or_LetIn Δ (T, s)).1.
Proof.
  destruct (annotated_beta_telescope (wfΣ := wfΣ) empty typed sorted)
    as [σ [substitution compared]].
  assert (context : context_subst Δ [] σ).
  { pose proof (same := ctx_inst_sub_spec empty). rw same in substitution.
    injection substitution as equal. subst σ. exact (ctx_inst_context_subst empty). }
  rw /app_spine app_spine_tel_empty /= (collapsed σ context) in compared.
  eapply (reconstructed_subject_retype wfΣ); [exact compared|].
  exact (type_annotated_lambda (wfΣ := wfΣ) typed sorted).1.
Qed.

Lemma subst_extended_inductive ind u Δ σ args
    (context : context_subst Δ args σ) :
  subst0 σ (tInd ind u (to_extended_list Δ)) = tInd ind u args.
Proof.
  cbn. f_equal. exact (context_subst_subst_to_extended_list_k context).
Qed.

Lemma subst_extended_constructor ind k u Δ σ args
    (context : context_subst Δ args σ) :
  subst0 σ (tConstruct ind k u (to_extended_list Δ)) = tConstruct ind k u args.
Proof.
  cbn. f_equal. exact (context_subst_subst_to_extended_list_k context).
Qed.
End EmptyEta.

Section EmptySaturation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw)).

Lemma saturated_empty_inductive_shape {Γ ind u md id} (hwΓ : wf_local Σ Γ)
    (declared : declared_inductive Σ ind md id)
    (result : inferred_term (Σ := Σ) Γ (Ast.tInd ind u))
    (success : infer_saturated_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer Γ hwΓ (Ast.tInd ind u) [] = Some result) :
  (result.π1 = tInd ind u []) * ctx_inst (typing Σ) Γ [] (List.rev (ind_telescope md id u)).
Proof.
  pose proof (lookup := declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_inductive_lookup_gen in lookup.
  change (lookup_inductive Σ ind = Some (md, id)) in lookup.
  cbn [infer_saturated_application] in success.
  destruct (from_some_result _ _ result success) as [[md' id'] [found accepted]].
  pose proof (equal := eq_trans (eq_sym lookup) found). injection equal as same. inversion same; subst md' id'.
  cbn [fst snd] in accepted.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|discriminate accepted].
  match type of accepted with context [walk_arguments ?a ?b ?c ?d ?e ?f ?g ?i ?n ?Γ ?hw ?tel ?hwt ?raw] =>
    destruct (walk_arguments a b c d e f g i n Γ hw tel hwt raw)
      as [[args [typed readback]]|] eqn:walk
  end; [|discriminate accepted].
  pose proof (empty := empty_argument_result (existT _ args (typed, readback))).
  cbn in empty. subst args. injection accepted as same. subst result. split; [reflexivity|exact typed].
Qed.

Lemma saturated_empty_constructor_shape {Γ ind k u md id cd} (hwΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ind, k) md id cd)
    (result : inferred_term (Σ := Σ) Γ (Ast.tConstruct ind k u))
    (success : infer_saturated_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer Γ hwΓ (Ast.tConstruct ind k u) [] = Some result) :
  (result.π1 = tConstruct ind k u []) * ctx_inst (typing Σ) Γ [] (List.rev (cstr_telescope ind md cd u)).
Proof.
  pose proof (lookup := declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_constructor_lookup_gen in lookup.
  change (lookup_constructor Σ ind k = Some (md, id, cd)) in lookup.
  cbn [infer_saturated_application] in success.
  destruct (from_some_result _ _ result success) as [[[md' id'] cd'] [found accepted]].
  pose proof (equal := eq_trans (eq_sym lookup) found). injection equal as same. inversion same; subst md' id' cd'.
  cbn [fst snd] in accepted.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|discriminate accepted].
  match type of accepted with context [walk_arguments ?a ?b ?c ?d ?e ?f ?g ?i ?n ?Γ ?hw ?tel ?hwt ?raw] =>
    destruct (walk_arguments a b c d e f g i n Γ hw tel hwt raw)
      as [[args [typed readback]]|] eqn:walk
  end; [|discriminate accepted].
  pose proof (empty := empty_argument_result (existT _ args (typed, readback))).
  cbn in empty. subst args. injection accepted as same. subst result. split; [reflexivity|exact typed].
Qed.
End EmptySaturation.

Section BareHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search :=
  (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).
Local Abbreviation agreement :=
  (inference_agreement wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).

Theorem search_inductive_eta_complete fuel {Γ ind u md id s}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) (Γ ,,, ind_telescope md id u)
      (to_extended_list (ind_telescope md id u)) (List.rev (ind_telescope md id u)))
    (sorted : typing Σ (Γ ,,, ind_telescope md id u) (tSort id.(ind_sort)@[u]) (tSort s)) :
  agreement Γ (Ast.tInd ind u)
    (it_mkLambda_or_LetIn (ind_telescope md id u) (tSort id.(ind_sort)@[u]) s
      (tInd ind u (to_extended_list (ind_telescope md id u))))
    (it_type_of_lambda_or_LetIn (ind_telescope md id u) (tSort id.(ind_sort)@[u], s)).1
    (S (S fuel)) hwΓ.
Proof.
  pose proof (hwΔ := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ declared instance).1).
  assert (body : typing Σ (Γ ,,, ind_telescope md id u)
    (tInd ind u (to_extended_list (ind_telescope md id u))) (tSort id.(ind_sort)@[u])).
  { eapply type_Ind; eassumption. }
  remember (S fuel) as remaining eqn:remaining_spec.
  unfold inference_agreement. cbn [infer_template]. subst remaining.
  destruct (infer_saturated_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    (search (S fuel)) Γ hwΓ (Ast.tInd ind u) []) as [saturated|] eqn:saturation.
  - destruct (saturated_empty_inductive_shape wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      (search (S fuel)) hwΓ declared saturated saturation) as [same empty].
    exists saturated. split; [reflexivity|]. rw same.
    eapply (empty_telescope_eta_conversion wfΣ empty body sorted).
    intros σ context. exact (subst_extended_inductive ind u _ _ _ context).
  - destruct (infer_inductive_eta_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      (search (S fuel)) hwΓ declared instance typed
      (extended_variables_ready wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards fuel typed))
      as [result [success same]].
    rw success. exists result. split; [reflexivity|]. rw same.
    eapply (reconstructed_telescope_abstraction wfΣ hInj hNorm body sorted body).
    + apply type_Sort; [exact hwΔ|].
      exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ declared instance).2.
    + now apply cumul_Refl.
Qed.

Theorem search_constructor_eta_complete fuel {Γ ind k u md id cd s}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) (Γ ,,, cstr_telescope ind md cd u)
      (to_extended_list (cstr_telescope ind md cd u)) (List.rev (cstr_telescope ind md cd u)))
    (sorted : typing Σ (Γ ,,, cstr_telescope ind md cd u)
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u))) (tSort s)) :
  agreement Γ (Ast.tConstruct ind k u)
    (it_mkLambda_or_LetIn (cstr_telescope ind md cd u)
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u))) s
      (tConstruct ind k u (to_extended_list (cstr_telescope ind md cd u))))
    (it_type_of_lambda_or_LetIn (cstr_telescope ind md cd u)
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u)), s)).1
    (S (S fuel)) hwΓ.
Proof.
  pose proof (hwΔ := conv_boundary_cstr_telescope (wfΣ := wfΣ) hwΓ declared instance).
  assert (body : typing Σ (Γ ,,, cstr_telescope ind md cd u)
    (tConstruct ind k u (to_extended_list (cstr_telescope ind md cd u)))
    (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u)))).
  { eapply type_Construct; eassumption. }
  remember (S fuel) as remaining eqn:remaining_spec.
  unfold inference_agreement. cbn [infer_template]. subst remaining.
  destruct (infer_saturated_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    (search (S fuel)) Γ hwΓ (Ast.tConstruct ind k u) []) as [saturated|] eqn:saturation.
  - destruct (saturated_empty_constructor_shape wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      (search (S fuel)) hwΓ declared saturated saturation) as [same empty].
    exists saturated. split; [reflexivity|]. rw same.
    eapply (empty_telescope_eta_conversion wfΣ empty body sorted).
    intros σ context. exact (subst_extended_constructor ind k u _ _ _ context).
  - destruct (infer_constructor_eta_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      (search (S fuel)) hwΓ declared instance typed
      (extended_variables_ready wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards fuel typed))
      as [result [success same]].
    rw success. exists result. split; [reflexivity|]. rw same.
    eapply (reconstructed_telescope_abstraction wfΣ hInj hNorm body sorted body).
    + exact (conv_boundary_cstr_type_sorting (wfΣ := wfΣ) hwΔ declared instance typed).
    + now apply cumul_Refl.
Qed.

Theorem uniform_reconstruction_Ind_eta {Γ ind u md id s}
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) (Γ ,,, ind_telescope md id u)
      (to_extended_list (ind_telescope md id u)) (List.rev (ind_telescope md id u)))
    (sorted : typing Σ (Γ ,,, ind_telescope md id u) (tSort id.(ind_sort)@[u]) (tSort s)) :
  uniform Γ (Ast.tInd ind u)
    (it_mkLambda_or_LetIn (ind_telescope md id u) (tSort id.(ind_sort)@[u]) s
      (tInd ind u (to_extended_list (ind_telescope md id u))))
    (it_type_of_lambda_or_LetIn (ind_telescope md id u) (tSort id.(ind_sort)@[u], s)).1.
Proof.
  exists 2. intros fuel enough Γ' contexts hwΓ'.
  destruct fuel as [|[|fuel]]; try lia.
  destruct (context_cumulativity_wf_local (wfΣ := wfΣ) (conv_ctx_cumul_ctx contexts)
    hwΓ' (typing_wf_local sorted)) as [hwΔ' extended].
  eapply search_inductive_eta_complete; [exact declared|exact instance| |].
  - exact (ctx_inst_cumul_ctx (wfΣ := wfΣ) typed extended hwΔ').
  - exact (context_cumulativity_typing (wfΣ := wfΣ) extended hwΔ' sorted).
Qed.

Theorem uniform_reconstruction_Construct_eta {Γ ind k u md id cd s}
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) (Γ ,,, cstr_telescope ind md cd u)
      (to_extended_list (cstr_telescope ind md cd u)) (List.rev (cstr_telescope ind md cd u)))
    (sorted : typing Σ (Γ ,,, cstr_telescope ind md cd u)
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u))) (tSort s)) :
  uniform Γ (Ast.tConstruct ind k u)
    (it_mkLambda_or_LetIn (cstr_telescope ind md cd u)
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u))) s
      (tConstruct ind k u (to_extended_list (cstr_telescope ind md cd u))))
    (it_type_of_lambda_or_LetIn (cstr_telescope ind md cd u)
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u)), s)).1.
Proof.
  exists 2. intros fuel enough Γ' contexts hwΓ'.
  destruct fuel as [|[|fuel]]; try lia.
  destruct (context_cumulativity_wf_local (wfΣ := wfΣ) (conv_ctx_cumul_ctx contexts)
    hwΓ' (typing_wf_local sorted)) as [hwΔ' extended].
  eapply search_constructor_eta_complete; [exact declared|exact instance| |].
  - exact (ctx_inst_cumul_ctx (wfΣ := wfΣ) typed extended hwΔ').
  - exact (context_cumulativity_typing (wfΣ := wfΣ) extended hwΔ' sorted).
Qed.
End BareHeads.


Section DeclaredEtaHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).
Local Abbreviation derivation :=
  (annotation_derivation wfΣ hInj hNorm hApp normalize conversion_budget).

(** These are precisely the premises of the eta rules in the existing
    annotation derivation. No completeness premise is needed for canonical
    telescope arguments: they are variables, recovered exactly by search. *)
Theorem annotation_inductive_eta_complete {Γ ind u md id s}
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (context : derivation (ej_context Γ (ind_telescope md id u)))
    (arguments : derivation (ej_arguments (Γ ,,, ind_telescope md id u)
      (map trans (to_extended_list (ind_telescope md id u)))
      (to_extended_list (ind_telescope md id u)) (List.rev (ind_telescope md id u))))
    (sorting : derivation (ej_sort (Γ ,,, ind_telescope md id u)
      (trans (tSort id.(ind_sort)@[u])) (tSort id.(ind_sort)@[u]) s))
    (hwΓ : wf_local Σ Γ) :
  uniform Γ (Ast.tInd ind u)
    (it_mkLambda_or_LetIn (ind_telescope md id u) (tSort id.(ind_sort)@[u]) s
      (tInd ind u (to_extended_list (ind_telescope md id u))))
    (it_type_of_lambda_or_LetIn (ind_telescope md id u) (tSort id.(ind_sort)@[u], s)).1.
Proof.
  pose proof (hwΔ := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget context hwΓ).
  eapply uniform_reconstruction_Ind_eta; [exact declared|exact instance| |].
  - exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget arguments hwΔ).
  - exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget sorting hwΔ).
Qed.

Theorem annotation_constructor_eta_complete {Γ ind k u md id cd s}
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (context : derivation (ej_context Γ (cstr_telescope ind md cd u)))
    (arguments : derivation (ej_arguments (Γ ,,, cstr_telescope ind md cd u)
      (map trans (to_extended_list (cstr_telescope ind md cd u)))
      (to_extended_list (cstr_telescope ind md cd u)) (List.rev (cstr_telescope ind md cd u))))
    (sorting : derivation (ej_sort (Γ ,,, cstr_telescope ind md cd u)
      (trans (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u))))
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u))) s))
    (hwΓ : wf_local Σ Γ) :
  uniform Γ (Ast.tConstruct ind k u)
    (it_mkLambda_or_LetIn (cstr_telescope ind md cd u)
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u))) s
      (tConstruct ind k u (to_extended_list (cstr_telescope ind md cd u))))
    (it_type_of_lambda_or_LetIn (cstr_telescope ind md cd u)
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u)), s)).1.
Proof.
  pose proof (hwΔ := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget context hwΓ).
  eapply uniform_reconstruction_Construct_eta; [exact declared|exact instance| |].
  - exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget arguments hwΔ).
  - exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget sorting hwΔ).
Qed.
End DeclaredEtaHeads.
