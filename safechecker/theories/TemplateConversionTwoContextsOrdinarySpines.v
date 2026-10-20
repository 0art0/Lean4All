(* Distributed under the terms of the MIT license. *)
(** Ordinary applications retain each argument and each inferred product
    separately. Their bounds refer to the original certificate, including
    when erasure flattens several annotated application nodes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionRank TemplateConversionPartialOrder TemplateConversionTypeOrigins
 TemplateConversionApplicationProgress TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalSources
 TemplateConversionCertifiedReader TemplateConversionInferenceSoundness
 PCUICSafeConversionView PCUICCertifiedComparisonOrder TemplateConversionTwoContexts
 TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsReader
 TemplateConversionTwoContextsApplications TemplateConversionTwoContextsSpineAgreement
 TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsNeutralAgreement
 TemplateConversionTwoContextsNeutral TemplateConversionSpine TemplateConversionTranslation
 TemplateConversionPositive TemplateSyntaxEquality PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Walks.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Inductive template_split_ordinary_walk (Γ : context) (bound : nat) :
 term -> term -> list app_annot -> term -> Type :=
| ordinary_walk_nil h T : template_split_ordinary_walk Γ bound h T [] T
| ordinary_walk_cons h T a args R na sa sb D E sT nx nD
 (red : C.whred Σ Γ T (tProd na sa sb D E))
 (argument : C.deep_normal Σ Γ a.(aa_arg) nx D nD sa) :
 typing Σ Γ T (tSort sT) ->
 typing Σ Γ (tProd na sa sb D E) (tSort sT) ->
 typing Σ Γ h (tProd na sa sb D E) ->
 csize red + 1 < bound -> csize argument < bound ->
 template_split_ordinary_walk Γ bound (mkApp a h) (subst0 [a.(aa_arg)] E) args R ->
 template_split_ordinary_walk Γ bound h T (a :: args) R.
Derive Signature for template_split_ordinary_walk.

Lemma template_split_ordinary_walk_weaken Γ bound h T args R
 (walk : template_split_ordinary_walk Γ bound h T args R) bigger :
 bound <= bigger -> template_split_ordinary_walk Γ bigger h T args R.
Proof.
 intro enough. induction walk.
 - constructor.
 - eapply ordinary_walk_cons with (red := red) (argument := argument); try eassumption; lia.
Qed.

Lemma template_split_ordinary_walk_append Γ bound h T args U
 (walk : template_split_ordinary_walk Γ bound h T args U) more R :
 template_split_ordinary_walk Γ bound (mkApps h args) U more R ->
 template_split_ordinary_walk Γ bound h T (args ++ more) R.
Proof.
 induction walk; intro tail; [exact tail|].
 eapply ordinary_walk_cons with (red := red) (argument := argument); try eassumption. now apply IHwalk.
Qed.

Record template_split_ordinary_plan Γ t n A s (cert : C.deep_neutral Σ Γ t n A s) := {
 ordinary_head : term;
 ordinary_arguments : list app_annot;
 ordinary_head_type : term;
 ordinary_result_type : term;
 ordinary_head_form : normal_form;
 ordinary_head_certificate_type : term;
 ordinary_head_sort : sort;
 ordinary_head_certificate : C.deep_neutral Σ Γ ordinary_head ordinary_head_form
   ordinary_head_certificate_type ordinary_head_sort;
 ordinary_head_shape : template_split_application_head ordinary_head = true;
 ordinary_source_shape : t = mkApps ordinary_head ordinary_arguments;
 ordinary_head_source : template_principal_source (Σ := Σ) Γ ordinary_head ordinary_head_type;
 ordinary_source : template_principal_source (Σ := Σ) Γ t ordinary_result_type;
 ordinary_typing : typing Σ Γ t ordinary_result_type;
 ordinary_walk : template_split_ordinary_walk Γ (csize cert) ordinary_head ordinary_head_type
   ordinary_arguments ordinary_result_type;
 ordinary_head_bound : csize ordinary_head_certificate <= csize cert;
 ordinary_head_strict : ordinary_arguments <> [] -> csize ordinary_head_certificate < csize cert
}.
End Walks.

Section Selection.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let model := template_split_reader_model wfΣ translated universes.

Lemma template_split_ordinary_plan_bare Γ t n A s (cert : C.deep_neutral Σ Γ t n A s)
 (ordinary : template_split_application_head t = true) : template_split_ordinary_plan _ _ _ _ _ cert.
Proof.
 destruct (template_neutral_principal_source wfΣ hInj hNorm Γ t n A s cert)
   as [T [source typed]].
 refine {| ordinary_head := t; ordinary_arguments := []; ordinary_head_type := T;
   ordinary_result_type := T; ordinary_head_certificate := cert;
   ordinary_head_shape := ordinary; ordinary_source_shape := eq_refl;
   ordinary_head_source := source; ordinary_source := source; ordinary_typing := typed;
   ordinary_walk := ordinary_walk_nil _ _ _ _; ordinary_head_bound := Nat.le_refl _ |}.
 contradiction.
Qed.

Theorem template_split_ordinary_plan_of t : forall Γ n A s (cert : C.deep_neutral Σ Γ t n A s),
 template_split_application_head (head t) = true -> template_split_ordinary_plan _ _ _ _ _ cert.
Proof.
 induction t; intros Γ nf0 X sx cert ordinary;
   try (apply template_split_ordinary_plan_bare; exact ordinary).
 all: try discriminate ordinary.
 (* The application node contributes the last argument to the flattened walk. *)
 change (template_split_application_head (head (mkApp (mk_app_annot na sA sB t1 t2 t4) t3)) = true) in ordinary.
 rw head_tapp in ordinary.
 assert (nonfix : C.isFixApp t3 = false).
 { unfold C.isFixApp. destruct (head t3); reflexivity || discriminate ordinary. }
 destruct (template_split_retained_application _ cert na sA sB t1 t2 t3 t4 eq_refl nonfix)
   as [view smaller].
 destruct view as [nb sc sd D E sT nf nx nD nP headcert argcert productcert].
 change (csize headcert + csize argcert < csize cert) in smaller.
 destruct (IHt3 Γ nf (tProd nb sc sd D E) sT headcert ordinary)
   as [h args T R nh Ah sh bare bare_shape source_shape source_h source_f typed_f walk bounded strict].
 destruct (template_model_reader wfΣ hNorm hInj model _ headcert R source_f)
   as [red [[sorted red_bound] reads]].
 pose proof (product := C.deep_type_has_type Σ _ _ _ _ productcert).
 pose proof (head_typed := C.normal_derivation_typing Σ _ headcert).
 pose proof (whole := C.normal_derivation_typing Σ _ cert).
 destruct (inversion_App_parts whole) as [domain [codomain [function argument]]].
 pose proof (typed := template_application_retyping wfΣ hInj function argument head_typed).
 assert (path : template_split_ordinary_walk (Σ := Σ) Γ (csize cert) h T
   (args ++ [mk_app_annot na sA sB t1 t2 t4]) (subst0 [t4] E)).
 { apply (template_split_ordinary_walk_append _ _ _ _ _ _
     (template_split_ordinary_walk_weaken _ _ _ _ _ _ walk (csize cert) ltac:(lia))).
   rw -source_shape. eapply ordinary_walk_cons with (red := red) (argument := argcert);
     [exact sorted|exact product|exact head_typed| | |constructor].
   - pose proof (certified_derivation_size_positive _ argcert). lia.
   - eapply Nat.le_lt_trans; [apply Nat.le_add_l|exact smaller]. }
 refine {| ordinary_head := h; ordinary_arguments := args ++ [mk_app_annot na sA sB t1 t2 t4];
   ordinary_head_type := T; ordinary_result_type := subst0 [t4] E;
   ordinary_head_certificate := bare; ordinary_head_shape := bare_shape;
   ordinary_head_source := source_h; ordinary_typing := typed; ordinary_walk := path |}.
 - rw mkApps_app. cbn [mkApps mkApp]. now rw -source_shape.
 - eapply principal_inferred_application; eassumption.
 - lia.
 - intro nonempty. lia.
Qed.
End Selection.

Section WalkView.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).
Record template_split_ordinary_step Γ bound h T a args R := {
 ordinary_step_name : aname;
 ordinary_step_domain_sort : sort;
 ordinary_step_codomain_sort : sort;
 ordinary_step_domain : term;
 ordinary_step_codomain : term;
 ordinary_step_type_sort : sort;
 ordinary_step_argument_form : normal_form;
 ordinary_step_domain_form : normal_form;
 ordinary_step_red : C.whred Σ Γ T (tProd ordinary_step_name ordinary_step_domain_sort
   ordinary_step_codomain_sort ordinary_step_domain ordinary_step_codomain);
 ordinary_step_argument : C.deep_normal Σ Γ a.(aa_arg) ordinary_step_argument_form
   ordinary_step_domain ordinary_step_domain_form ordinary_step_domain_sort;
 ordinary_step_sorted : typing Σ Γ T (tSort ordinary_step_type_sort);
 ordinary_step_product : typing Σ Γ (tProd ordinary_step_name ordinary_step_domain_sort
   ordinary_step_codomain_sort ordinary_step_domain ordinary_step_codomain) (tSort ordinary_step_type_sort);
 ordinary_step_function : typing Σ Γ h (tProd ordinary_step_name ordinary_step_domain_sort
   ordinary_step_codomain_sort ordinary_step_domain ordinary_step_codomain);
 ordinary_step_red_bound : csize ordinary_step_red + 1 < bound;
 ordinary_step_argument_bound : csize ordinary_step_argument < bound;
 ordinary_step_rest : template_split_ordinary_walk (Σ := Σ) Γ bound (mkApp a h)
   (subst0 [a.(aa_arg)] ordinary_step_codomain) args R
}.
Lemma template_split_ordinary_step_of Γ bound h T a args R
 (walk : template_split_ordinary_walk (Σ := Σ) Γ bound h T (a :: args) R) :
 template_split_ordinary_step Γ bound h T a args R.
Proof.
 depelim walk.
 refine {| ordinary_step_type_sort := sT; ordinary_step_red := red; ordinary_step_argument := argument;
   ordinary_step_rest := walk |}; assumption.
Qed.
End WalkView.

Section WalkAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations) (Γ Δ : context)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥) (boundL boundR : nat) (evidence : template_partial_evidence (Σ := Σ)).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).
Variable earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
 template_partial_evidence_lt
   (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
 forall s, typing Σ Ξ T (tSort s) ->
 graph body (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Theorem template_split_ordinary_arguments_agreement (args : list app_annot) :
 forall h T R (left : template_split_ordinary_walk (Σ := Σ) Γ boundL h T args R)
 k U bs S (right : template_split_ordinary_walk (Σ := Σ) Δ boundR k U bs S),
 template_heterogeneous_conversion Σ Γ h k ->
 boundL + boundR <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ) (trans T) (trans U)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) bs)) (Some answer) /\
   (answer = true <-> template_split_spine_arguments_agree (Σ := Σ) Γ args bs) /\
   (All2 (fun a b => template_partial_shortcut (trans a.(aa_arg)) (trans b.(aa_arg)) = true) args bs ->
     answer = true).
Proof.
 induction args as [|a args ih]; intros h T R left k U bs S right heads bounded;
   destruct bs as [|b bs].
 - exists true. split; [constructor|]. split; [|reflexivity].
   split; [intro; apply sq; constructor|reflexivity].
 - exists false. split; [constructor|]. split.
   + split; [discriminate|intros [impossible]; depelim impossible].
   + intro impossible; depelim impossible.
 - exists false. split; [constructor|]. split.
   + split; [discriminate|intros [impossible]; depelim impossible].
   + intro impossible; depelim impossible.
 - destruct (template_split_ordinary_step_of _ _ _ _ _ _ _ left)
     as [na sa sb D E sT nx nD redL argL sortedL productL headL redBoundL argBoundL restL].
   destruct (template_split_ordinary_step_of _ _ _ _ _ _ _ right)
     as [nb sc sd F G sU ny nF redR argR sortedR productR headR redBoundR argBoundR restR].
   pose proof (relevanceL := template_binder_relevance_sort (inversion_tProd productL).1).
   pose proof (relevanceR := template_binder_relevance_sort (inversion_tProd productR).1).
   pose (queryL := ({| head_task_end := tProd na sa sb D E;
     head_task_red := redL; head_task_stop := C.dn_whnf_prod Σ Γ na sa sb D E |} : template_head_task (Σ := Σ) Γ T)).
   pose (queryR := ({| head_task_end := tProd nb sc sd F G;
     head_task_red := redR; head_task_stop := C.dn_whnf_prod Σ Δ nb sc sd F G |} : template_head_task (Σ := Σ) Δ U)).
   assert (lowerL : template_partial_evidence_lt
     (template_task_forest (task_head Γ T queryL), template_task_syntax (task_head Γ T queryL)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (csize redL + 1 < comparison_forest_size evidence.1). lia. }
   assert (lowerR : template_partial_evidence_lt
     (template_task_forest (task_head Δ U queryR), template_task_syntax (task_head Δ U queryR)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (csize redR + 1 < comparison_forest_size evidence.1). lia. }
   pose proof (exposedL := earlier_heads Γ T queryL lowerL sT sortedL).
   pose proof (exposedR := earlier_heads Δ U queryR lowerR sU sortedR).
   pose proof (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ argL).
   pose proof (typedR := C.deep_normal_soundness Σ _ _ _ _ _ _ argR).
   pose proof (domain := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ argL)).
   destruct (template_split_spine_argument_common wfΣ hInj Γ Δ h k na sa sb D E nb sc sd F G sT sU
     b.(aa_arg) contexts heads headL headR productL productR domain typedR) as [names common].
   assert (namesb : eqb na.(binder_relevance) nb.(binder_relevance) = true).
   { change (na.(binder_relevance) = nb.(binder_relevance)) in names. rw names. apply ReflectEq.eqb_refl. }
   assert (argument_lower : csize argL + csize argR < comparison_forest_size evidence.1) by lia.
   destruct (template_split_retained_argument_agreement declarations evidence earlier_values
     Γ Δ a.(aa_arg) b.(aa_arg) D F sa sc nD nF nx ny argL argR contexts common argument_lower)
     as [answer [compared correct]].
   assert (argument : graph body
     (split_compare (trans_local Γ) (trans D) (template_relevance_sort na.(binder_relevance))
       (trans_local Δ) (trans F) (template_relevance_sort nb.(binder_relevance))
       (trans a.(aa_arg)) (trans b.(aa_arg))) (Some answer)).
   { eapply template_split_compare_relevance; [symmetry; exact relevanceL|symmetry; exact relevanceR|exact compared]. }
   assert (argument_iff : answer = true <-> template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)).
   { split.
     - intro yes. apply (template_split_conversion_heterogeneous wfΣ _ _ _ D). now apply correct.
     - intro related. apply correct. destruct common as [common]. exact (related _ _ typedL common). }
   destruct answer.
   + pose proof (argument_converted := proj1 argument_iff eq_refl).
     pose proof (applied := template_application_heterogeneous_conversion wfΣ hInj heads argument_converted).
     destruct (ih _ _ _ restL _ _ _ _ restR applied bounded) as [last [continued [agrees shortcuts]]].
     exists last. split.
     * cbn [map]. eapply template_split_arguments_cons;
         [exact exposedL|exact exposedR|exact namesb|exact argument|].
       rw -(trans_subst E [a.(aa_arg)] 0) -(trans_subst G [b.(aa_arg)] 0). exact continued.
     * split.
       -- rw agrees. split.
          ++ intros [tail]. apply sq. constructor; assumption.
          ++ intros [all]. depelim all. exact (sq all).
       -- intro all. depelim all. apply shortcuts. assumption.
   + exists false. split.
     * cbn [map]. eapply template_split_arguments_cons;
         [exact exposedL|exact exposedR|exact namesb|exact argument|constructor].
     * split.
       -- split; [discriminate|]. intros [all]. depelim all.
          apply (proj2 argument_iff). assumption.
       -- intro all. depelim all.
          eapply template_split_shortcut_answer; [exact compared|assumption].
Qed.
End WalkAgreement.

Section WalkApplications.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations) (Γ Δ : context)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥) (boundL boundR : nat) (evidence : template_partial_evidence (Σ := Σ)).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Variable earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
 template_partial_evidence_lt
   (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
 forall s, typing Σ Ξ T (tSort s) ->
 graph body (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Theorem template_split_ordinary_application_agreement h T args R
 (left : template_split_ordinary_walk (Σ := Σ) Γ boundL h T args R) k U bs S
 (right : template_split_ordinary_walk (Σ := Σ) Δ boundR k U bs S)
 (bounded : boundL + boundR <= comparison_forest_size evidence.1)
 (left_head : isApp h = false) (right_head : isApp k = false)
 (left_prefix : template_origin_prefix h = []) (right_prefix : template_origin_prefix k = [])
 (left_nonempty : args <> []) (right_nonempty : bs <> [])
 (left_stopped : template_surface_step (trans (mkApps h args)) = None)
 (right_stopped : template_surface_step (trans (mkApps k bs)) = None)
 (heads : template_split_neutral_agreement (Σ := Σ) declarations Γ Δ h k)
 (inferredL : graph body (split_local (request_infer (trans_local Γ) (trans h))) (Some (trans T)))
 (inferredR : graph body (split_local (request_infer (trans_local Δ) (trans k))) (Some (trans U))) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ (mkApps h args) (mkApps k bs).
Proof.
 intro related.
 pose proof (erasedL := template_trans_application_spine h args left_head left_prefix left_nonempty).
 pose proof (erasedR := template_trans_application_spine k bs right_head right_prefix right_nonempty).
 rw erasedL in left_stopped. rw erasedR in right_stopped.
 destruct (heads related) as [answer [compared [positive negative]]].
 destruct answer.
 - pose proof (head_conversion := positive eq_refl).
   destruct (template_split_ordinary_arguments_agreement wfΣ hInj declarations Γ Δ contexts boundL boundR evidence
     earlier_heads earlier_values args h T R left k U bs S right head_conversion bounded)
     as [answer [arguments [correct shortcuts]]].
   exists answer. split.
   + rw erasedL erasedR.
     destruct (template_partial_shortcut (Ast.tApp (trans h) (map (fun a => trans a.(aa_arg)) args))
       (Ast.tApp (trans k) (map (fun b => trans b.(aa_arg)) bs))) eqn:shortcut.
     * destruct (template_split_stopped_application_shortcut _ _ _ _ left_stopped right_stopped shortcut)
         as [_ argument_shortcuts].
       pose proof (yes := shortcuts (All2_map_inv argument_shortcuts)). subst answer.
       apply template_split_neutral_shortcut. exact shortcut.
     * eapply template_split_application; eassumption.
   + split.
     * intro yes. destruct (proj1 correct yes) as [arguments_converted].
       exact (template_mkApps_heterogeneous_conversion wfΣ hInj head_conversion arguments_converted).
     * intros no agreed.
       destruct (template_split_spine_declarative_components wfΣ Γ h k args bs left_head right_head agreed)
         as [_ args_agree].
       pose proof (yes := proj2 correct args_agree). congruence.
 - exists false. split.
   + rw erasedL erasedR. apply template_split_application_heads_false; [|exact compared].
     destruct (template_partial_shortcut (Ast.tApp (trans h) (map (fun a => trans a.(aa_arg)) args))
       (Ast.tApp (trans k) (map (fun b => trans b.(aa_arg)) bs))) eqn:shortcut; [|reflexivity].
     destruct (template_split_stopped_application_shortcut _ _ _ _ left_stopped right_stopped shortcut)
       as [head_shortcut _].
     pose proof (accepted := template_split_neutral_shortcut declarations (template_constraint_universes Σ)
       (trans_local Γ) (trans_local Δ) (trans h) (trans k) head_shortcut).
     discriminate (graph_functional body _ _ _ compared accepted).
   + split; [discriminate|]. intros no agreed.
     apply (negative eq_refl).
     exact (proj1 (template_split_spine_declarative_components wfΣ Γ h k args bs left_head right_head agreed)).
Qed.
End WalkApplications.


Lemma template_split_ordinary_head_not_app h
 (ordinary : template_split_application_head h = true) : isApp h = false.
Proof. destruct h; reflexivity || discriminate ordinary. Qed.
Lemma template_split_ordinary_head_no_prefix h
 (ordinary : template_split_application_head h = true) : template_origin_prefix h = [].
Proof. destruct h; reflexivity || discriminate ordinary. Qed.
Lemma template_split_ordinary_source_nonempty h args
 (ordinary : template_split_application_head h = true) (applied : isApp (mkApps h args) = true) :
 args <> [].
Proof.
 intro same. subst args. cbn [mkApps] in applied.
 rw (template_split_ordinary_head_not_app h ordinary) in applied. discriminate.
Qed.
Lemma template_split_ordinary_source_stopped h args
 (ordinary : template_split_application_head h = true) (nonempty : args <> []) :
 template_surface_step (trans (mkApps h args)) = None.
Proof.
 rw trans_mkApps. destruct args as [|a args]; [contradiction|].
 destruct h; try discriminate ordinary; reflexivity.
Qed.

Section SourceAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Let model := template_split_reader_model wfΣ translated universes.
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_certified_ordinary_spines_agreement Γ Δ t u n m A B s r
 (left : C.deep_neutral Σ Γ t n A s) (right : C.deep_neutral Σ Δ u m B r)
 (ordinaryL : template_split_application_head (head t) = true)
 (ordinaryR : template_split_application_head (head u) = true)
 (appliedL : isApp t = true) (appliedR : isApp u = true)
 evidence (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall v, typing Σ Ξ V (tSort v) ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_neutrals : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 intro contexts.
 destruct (template_split_ordinary_plan_of wfΣ hInj hNorm translated universes t Γ n A s left ordinaryL)
   as [h args T R nh Ah sh bareL bare_shapeL shapeL source_h source_t typed_t walkL head_boundL head_strictL].
 destruct (template_split_ordinary_plan_of wfΣ hInj hNorm translated universes u Δ m B r right ordinaryR)
   as [k bs U V nk Ak sk bareR bare_shapeR shapeR source_k source_u typed_u walkR head_boundR head_strictR].
 assert (nonemptyL : args <> []).
 { eapply template_split_ordinary_source_nonempty; [exact bare_shapeL|now rw -shapeL]. }
 assert (nonemptyR : bs <> []).
 { eapply template_split_ordinary_source_nonempty; [exact bare_shapeR|now rw -shapeR]. }
 assert (selected : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ h k)
   ([pack_comparison_certificate bareL; pack_comparison_certificate bareR],0)).
 { split; [|reflexivity]. exists nh, nk, Ah, Ak, sh, sk, bareL, bareR. reflexivity. }
 assert (smaller : template_partial_evidence_lt
   ([pack_comparison_certificate bareL; pack_comparison_certificate bareR],0) evidence).
 { left. change (csize bareL + (csize bareR + 0) < comparison_forest_size evidence.1).
   specialize (head_strictL nonemptyL). specialize (head_strictR nonemptyR). lia. }
 pose proof (heads := earlier_neutrals Γ Δ h k _ selected smaller).
 destruct (template_model_reader wfΣ hNorm hInj model _ bareL T source_h)
   as [traceL [[sortL trace_boundL] readL]].
 destruct (template_model_reader wfΣ hNorm hInj model _ bareR U source_k)
   as [traceR [[sortR trace_boundR] readR]].
 assert (ready : forall Ξ W (query : template_head_task (Σ := Σ) Ξ W),
   template_head_task_size query < comparison_forest_size evidence.1 ->
   forall w, typing Σ Ξ W (tSort w) -> reader_head model Ξ W query.(head_task_end)).
 { intros Ξ W query lower w typed. apply (earlier_heads Ξ W query) with (v := w); [|exact typed].
   left. cbn [fst]. now rw template_task_forest_size. }
 pose proof (inferredL := readL (comparison_forest_size evidence.1) ltac:(lia) ready).
 pose proof (inferredR := readR (comparison_forest_size evidence.1) ltac:(lia) ready).
 rw shapeL shapeR.
 exact (template_split_ordinary_application_agreement wfΣ hInj declarations Γ Δ contexts
   (csize left) (csize right) evidence earlier_heads earlier_values h T args R walkL k U bs V walkR bounded
   (template_split_ordinary_head_not_app h bare_shapeL) (template_split_ordinary_head_not_app k bare_shapeR)
   (template_split_ordinary_head_no_prefix h bare_shapeL) (template_split_ordinary_head_no_prefix k bare_shapeR)
   nonemptyL nonemptyR (template_split_ordinary_source_stopped h args bare_shapeL nonemptyL)
   (template_split_ordinary_source_stopped k bs bare_shapeR nonemptyR) heads inferredL inferredR contexts).
Qed.
End SourceAgreement.

Definition template_split_ordinary_applications t u : bool :=
 isApp t && isApp u && template_split_application_head (head t) && template_split_application_head (head u).

Section Dispatch.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).

Theorem template_split_ordinary_spines_agreement Γ Δ t u evidence
 (applications : template_split_ordinary_applications t u = true)
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall v, typing Σ Ξ V (tSort v) ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_neutrals : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 unfold template_split_ordinary_applications in applications.
 apply andb_true_iff in applications as [applications ordinaryR].
 apply andb_true_iff in applications as [applications ordinaryL].
 apply andb_true_iff in applications as [appliedL appliedR].
 destruct represented as [[n [m [A [B [s [r [left [right forest]]]]]]]] syntax].
 apply (template_split_certified_ordinary_spines_agreement wfΣ hInj hNorm translated
   Γ Δ t u n m A B s r left right ordinaryL ordinaryR appliedL appliedR evidence);
   [|exact earlier_heads|exact earlier_values|exact earlier_neutrals].
 rw forest. change (certified_derivation_size _ left + certified_derivation_size _ right <=
   certified_derivation_size _ left + (certified_derivation_size _ right + 0)). lia.
Qed.
End Dispatch.
