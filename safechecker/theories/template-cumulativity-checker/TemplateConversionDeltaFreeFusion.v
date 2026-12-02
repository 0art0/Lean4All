(* Distributed under the terms of the MIT license. *)
(** Counted application-spine reassociation for retained weak-head execution. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution
 TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeWork.
From MetaRocq.SafeChecker Require TemplateBetaSpine.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
Module TemplateDeltaFreeFusion.
Import ListNotations TemplateDeltaFreeTotality TemplateDeltaFreeWork.
Section Counted.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (backend : TemplateDeltaFreeWork.head_backend declarations universes).
Local Abbreviation reference := (@TemplateDeltaFreeWork.head_backend_step declarations universes backend).
Local Abbreviation split_calls := (TemplateDeltaFreeWork.split_calls declarations universes backend).
Local Abbreviation local_calls := (TemplateDeltaFreeWork.local_calls declarations universes backend).
Local Abbreviation local_work := (weighted local_calls).
Definition head_work Γ subject result work :=
 execution_work reference (reference (split_local (request_whnf Γ subject))) (Some result) work.

Lemma head_weighted Γ subject result work :
 head_work Γ subject result work ->
 local_work (TemplatePartial.whnf_step declarations universes Γ subject) (Some result) work.
Proof.
 intro execution. apply (import_weighted_inv declarations universes backend).
 apply (execution_weighted declarations universes backend) with (q := split_local (request_whnf Γ subject)).
 unfold head_work in execution. rewrite TemplateDeltaFreeWork.head_backend_whnf in execution.
 exact execution.
Qed.
Lemma weighted_head Γ subject result work :
 local_work (TemplatePartial.whnf_step declarations universes Γ subject) (Some result) work ->
 head_work Γ subject result work.
Proof.
 intro execution. unfold head_work. rewrite TemplateDeltaFreeWork.head_backend_whnf.
 apply (weighted_execution declarations universes backend).
 exact (import_weighted declarations universes backend _ _ _ execution).
Qed.
Lemma local_graph {X} (tree : orec template_request template_response X) result work :
 local_work tree result work -> orec_returns reference (template_split_import tree) result.
Proof.
 intro execution. induction execution; cbn [template_split_import].
 - constructor.
 - econstructor; exact IHexecution.
 - destruct query; econstructor; first [eapply execution_work_graph; exact H|exact IHexecution].
Qed.

Lemma imported_returns_functional
 (tree : orec template_request template_response (option Ast.term)) first second :
 orec_returns reference (template_split_import tree) first ->
 orec_returns reference (template_split_import tree) second -> first = second.
Proof.
 intros left right. eapply (@orec_graph_functional template_split_request template_split_response
 reference (split_local (request_whnf [] (Ast.tRel 0))) (template_split_import tree)).
 - exact (orec_returns_graph reference (split_local (request_whnf [] (Ast.tRel 0))) _ _ left).
 - exact (orec_returns_graph reference (split_local (request_whnf [] (Ast.tRel 0))) _ _ right).
Qed.
Lemma local_work_functional
 (tree : orec template_request template_response (option Ast.term)) first second w1 w2 :
 local_work tree first w1 -> local_work tree second w2 -> first = second.
Proof. intros left right. eapply imported_returns_functional;
 [eapply local_graph; exact left|eapply local_graph; exact right]. Qed.

Definition head_graph Γ subject target :=
 graph reference (split_local (request_whnf Γ subject)) (Some target).
Definition normal Γ subject :=
 head_graph Γ subject subject /\
 let '(head,arguments) := AstUtils.decompose_app subject in
 Ast.isApp head = false /\ Ast.mkApps head arguments = subject /\ head_graph Γ head head.

Lemma atom_decompose subject : Ast.isApp subject = false ->
 AstUtils.decompose_app subject = (subject,[]).
Proof. destruct subject; cbn; intros; try reflexivity; discriminate. Qed.

Lemma dispatch_empty_atom Γ subject result work :
 Ast.isApp subject = false ->
 local_work (TemplatePartial.p_application_step declarations universes Γ subject [])
   (Some result) work -> result = subject.
Proof.
 destruct subject; cbn [Ast.isApp TemplatePartial.p_application_step];
 intros atom execution; try discriminate atom;
 try solve [depelim execution; reflexivity].
 - destruct (template_quot_registered universes c) eqn:registered;
   cbn [TemplatePartial.lift_option] in execution.
   2: now depelim execution.
   destruct (template_lookup declarations c) as [decl|] eqn:found;
   cbn [TemplatePartial.lift_option] in execution.
   2: now depelim execution.
   destruct decl as [cb|md]; cbn [TemplatePartial.lift_option] in execution.
   2: now depelim execution.
   destruct cb.(Ast.Env.cst_quot) as [kind|];
   cbn [TemplatePartial.lift_option] in execution.
   2: now depelim execution.
   destruct kind; cbn [TemplatePartial.p_quot_step TemplatePartial.lift_option] in execution;
   now depelim execution.
 - destruct (template_unfold false mfix idx) as [[rarg body]|] eqn:unfolded;
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
   + destruct rarg; cbn in execution; now depelim execution.
   + now depelim execution.
Qed.

Lemma dispatch_empty Γ subject result work : normal Γ subject ->
 local_work (let '(head,arguments) := AstUtils.decompose_app subject in
 TemplatePartial.p_application_step declarations universes Γ head (arguments ++ []))
 (Some result) work -> result = subject.
Proof.
 intros [self shape] execution.
 destruct subject; try solve [eapply dispatch_empty_atom; [reflexivity|exact execution]].
 cbn [AstUtils.decompose_app] in shape,execution.
 destruct shape as [atom [rebuilt atom_self]].
 pose proof (continued := orec_graph_returns reference _ _ _ self).
 rewrite TemplateDeltaFreeWork.head_backend_whnf in continued.
 cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_share TemplatePartial.whnf_step
 TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf
 orec_bind template_split_import] in continued.
 destruct (orec_returns_call_inv reference _ _ _ continued) as [value [called continued']].
 assert (same : value = Some subject) by (eapply graph_functional; eassumption).
 subst value. rewrite (atom_decompose subject atom) in continued'.
 cbn in continued'. rewrite app_nil_r in execution.
 pose proof (equal := imported_returns_functional _ _ _ continued' (local_graph _ _ _ execution)).
 now injection equal.
Qed.

Lemma dispatch_reflexive_fuse Γ head arguments extra middle result first last :
 Ast.isApp head = false ->
 local_work (o_ret (Some (Ast.mkApps head arguments))) (Some middle) first ->
 local_work (let '(h,prefix) := AstUtils.decompose_app middle in
  TemplatePartial.p_application_step declarations universes Γ h (prefix ++ extra))
  (Some result) last ->
 exists work, local_work (TemplatePartial.p_application_step declarations universes Γ head
  (arguments ++ extra)) (Some result) work /\ work <= first + last + 1.
Proof.
 intros atom start finish. depelim start.
 rewrite (AstUtils.decompose_app_mkApps head arguments ltac:(rewrite atom; reflexivity)) in finish.
 exists last. split; [exact finish|lia].
Qed.

(** Weak-head evaluation of a lambda applied to a nonempty spine is the
    multi-argument beta step, at a strictly smaller cost. *)
Lemma lambda_application_work Γ na domain body argument arguments result work :
 head_work Γ (Ast.tApp (Ast.tLambda na domain body) (argument :: arguments)) result work ->
 exists remaining, head_work Γ (TemplateBetaSpine.beta_spine argument [] body arguments) result remaining /\ S remaining <= work.
Proof.
 intro execution. apply head_weighted in execution.
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
 depelim execution. destruct value as [middle|]; cbn in execution; [|now depelim execution].
 pose proof (head_weighted Γ _ middle called H) as lambda.
 cbn [TemplatePartial.whnf_step] in lambda. depelim lambda.
 cbn [AstUtils.decompose_app app TemplatePartial.p_application_step TemplatePartial.call_whnf] in execution.
 depelim execution. depelim execution.
 lazymatch goal with
 | call : local_calls (request_whnf Γ (TemplateBetaSpine.beta_spine _ _ _ _)) _ ?cost |- _ =>
    exists cost; split; [exact call|lia]
 end.
Qed.

(** Pending arguments resumed after a multi-argument beta step extend its
    spine, at no greater cost. *)
Lemma beta_spine_resume Γ argument body arguments extra result work :
 head_work Γ (Ast.mkApps (TemplateBetaSpine.beta_spine argument [] body arguments) extra) result work ->
 exists remaining, head_work Γ (TemplateBetaSpine.beta_spine argument [] body (arguments ++ extra)) result remaining /\ remaining <= work.
Proof.
 intro execution.
 destruct (TemplateBetaSpine.beta_spine_app arguments argument [] body extra eq_refl)
  as [same|[na [domain [inner [first [rest [stuck spine]]]]]]].
 - rewrite same in execution. exists work. split; [exact execution|lia].
 - rewrite stuck in execution. rewrite spine.
   destruct (lambda_application_work Γ na domain inner first rest result work execution)
    as [remaining [computed cost]].
   exists remaining. split; [exact computed|lia].
Qed.

Definition head_resumption budget := forall Γ subject middle extra result first last,
 first + last < budget -> head_work Γ subject middle first ->
 local_work (let '(h,prefix) := AstUtils.decompose_app middle in
  TemplatePartial.p_application_step declarations universes Γ h (prefix ++ extra))
  (Some result) last ->
 exists work, head_work Γ (Ast.mkApps subject extra) result work /\
 work <= first + last + 1.

Lemma lambda_dispatch_fuse budget (resume : head_resumption budget)
 Γ na domain body arguments extra middle result first last :
 first + last <= budget ->
 local_work (TemplatePartial.p_application_step declarations universes Γ
  (Ast.tLambda na domain body) arguments) (Some middle) first ->
 local_work (let '(h,prefix) := AstUtils.decompose_app middle in
  TemplatePartial.p_application_step declarations universes Γ h (prefix ++ extra))
  (Some result) last ->
 exists work, local_work (TemplatePartial.p_application_step declarations universes Γ
  (Ast.tLambda na domain body) (arguments ++ extra)) (Some result) work /\
 work <= first + last + 1.
Proof.
 intros bound start finish. destruct arguments as [|argument arguments].
 - eapply dispatch_reflexive_fuse; [reflexivity|exact start|exact finish].
 - cbn [TemplatePartial.p_application_step TemplatePartial.call_whnf] in start.
   depelim start. depelim start.
   destruct (resume Γ (TemplateBetaSpine.beta_spine argument [] body arguments) middle extra result
    called last ltac:(lia) H finish) as [work [computed cost]].
   destruct (beta_spine_resume Γ argument body arguments extra result work computed)
    as [fused [fused_computed fused_cost]].
   exists (S (fused + 1)). split; [|lia].
   cbn [TemplatePartial.p_application_step TemplatePartial.call_whnf].
   econstructor; [exact fused_computed|constructor].
Qed.

Lemma selected_append {X} (arguments extra : list X) index value :
 nth_error arguments index = Some value ->
 nth_error (arguments ++ extra) index = Some value.
Proof.
 intro selected. rewrite nth_error_app1; [exact selected|].
 apply nth_error_Some. congruence.
Qed.
Lemma replace_append {X} (arguments extra : list X) index value old :
 nth_error arguments index = Some old ->
 firstn index (arguments ++ extra) ++ value :: skipn (S index) (arguments ++ extra) =
 (firstn index arguments ++ value :: skipn (S index) arguments) ++ extra.
Proof.
 intro selected. assert (bound : index < length arguments).
 { apply nth_error_Some. congruence. }
 rewrite firstn_app, skipn_app.
 replace (index - length arguments) with 0 by lia.
 replace (S index - length arguments) with 0 by lia.
 cbn. now rewrite app_nil_r, <-app_assoc.
Qed.
Lemma selected_replaced {X} (arguments : list X) index value old :
 nth_error arguments index = Some old ->
 nth_error (firstn index arguments ++ value :: skipn (S index) arguments) index = Some value.
Proof.
 intro selected. assert (bound : index < length arguments).
 { apply nth_error_Some. congruence. }
 rewrite nth_error_app2 by (rewrite length_firstn; lia).
 rewrite length_firstn, Nat.min_l by lia.
 replace (index-index) with 0 by lia. reflexivity.
Qed.
Lemma replace_replaced {X} (arguments : list X) index value old :
 nth_error arguments index = Some old ->
 firstn index (firstn index arguments ++ value :: skipn (S index) arguments) ++
 value :: skipn (S index) (firstn index arguments ++ value :: skipn (S index) arguments) =
 firstn index arguments ++ value :: skipn (S index) arguments.
Proof.
 intro selected. assert (bound : index < length arguments).
 { apply nth_error_Some. congruence. }
 rewrite firstn_app, skipn_app, length_firstn, Nat.min_l by lia.
 replace (index-index) with 0 by lia.
 replace (S index-index) with 1 by lia. cbn.
 rewrite firstn_firstn, Nat.min_id, app_nil_r, skipn_all2 by (rewrite length_firstn; lia).
 reflexivity.
Qed.

Definition constructor_head subject :=
 let '(head,_) := AstUtils.decompose_app subject in
 match head with Ast.tConstruct _ _ _ => true | _ => false end.
Lemma constructor_switch {X : Type} subject (yes no : X) :
 (let '(head,_) := AstUtils.decompose_app subject in
 match head with Ast.tConstruct _ _ _ => yes | _ => no end) =
 if constructor_head subject then yes else no.
Proof.
 unfold constructor_head. destruct (AstUtils.decompose_app subject) as [head args].
 destruct head; reflexivity.
Qed.

Context (endpoints : forall Γ subject result work,
 head_work Γ subject result work -> normal Γ result).

Lemma fix_dispatch_fuse budget (resume : head_resumption budget)
 Γ definitions index arguments extra middle result first last :
 first + last <= budget ->
 local_work (TemplatePartial.p_application_step declarations universes Γ
  (Ast.tFix definitions index) arguments) (Some middle) first ->
 local_work (let '(h,prefix) := AstUtils.decompose_app middle in
  TemplatePartial.p_application_step declarations universes Γ h (prefix ++ extra))
  (Some result) last ->
 exists work, local_work (TemplatePartial.p_application_step declarations universes Γ
  (Ast.tFix definitions index) (arguments ++ extra)) (Some result) work /\
 work <= first + last + 1.
Proof.
 intros bound start finish.
 cbn [TemplatePartial.p_application_step] in start.
 destruct (template_unfold false definitions index) as [[rarg body]|] eqn:unfolded;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in start.
 2: now depelim start.
 destruct (nth_error arguments rarg) as [argument|] eqn:selected.
 2: eapply dispatch_reflexive_fuse; [reflexivity|exact start|exact finish].
 destruct (template_fix_relevance definitions index) as [relevance|] eqn:relevant;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in start.
 2: now depelim start.
 destruct relevance.
 2: eapply dispatch_reflexive_fuse; [reflexivity|exact start|exact finish].
 cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in start.
 depelim start. destruct value as [computed|]; cbn in start; [|now depelim start].
 rewrite constructor_switch in start. destruct (constructor_head computed) eqn:constructor.
 - cbn [TemplatePartial.call_whnf] in start. depelim start. depelim start.
   destruct (resume Γ (Ast.mkApps body (firstn rarg arguments ++ computed :: skipn (S rarg) arguments))
    middle extra result called0 last ltac:(lia) H0 finish) as [work [continued cost]].
   rewrite AstUtils.mkApps_app in continued.
   exists (S (called + S (work + 1))). split; [|lia].
   cbn [TemplatePartial.p_application_step]. rewrite unfolded.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rewrite (selected_append arguments extra rarg argument selected), relevant.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
   econstructor; [exact H|]. cbn.
   rewrite constructor_switch, constructor.
   rewrite (replace_append arguments extra rarg computed argument selected).
   cbn [TemplatePartial.call_whnf]. econstructor; [exact continued|constructor].
 - depelim start.
   rewrite (AstUtils.decompose_app_mkApps (Ast.tFix definitions index)
    (firstn rarg arguments ++ computed :: skipn (S rarg) arguments) eq_refl) in finish.
   cbn [TemplatePartial.p_application_step] in finish. rewrite unfolded in finish.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in finish.
   rewrite (selected_append _ extra rarg computed (selected_replaced arguments rarg computed argument selected)),
    relevant in finish.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind] in finish.
   depelim finish. destruct value as [next|]; cbn in finish; [|now depelim finish].
   assert (same : next = computed).
   { destruct (endpoints Γ argument computed called H) as [self shape].
     assert (same' : Some next = Some computed).
     { eapply (@graph_functional template_split_request template_split_response reference
       (split_local (request_whnf Γ computed)) (Some next) (Some computed));
       [eapply execution_work_graph; exact H0|exact self]. }
     congruence. }
   subst next. rewrite constructor_switch, constructor in finish.
   rewrite (replace_append _ extra rarg computed computed
    (selected_replaced arguments rarg computed argument selected)) in finish.
   rewrite (replace_replaced arguments rarg computed argument selected) in finish.
   depelim finish.
   exists (S (called + 1)). split; [|lia].
   cbn [TemplatePartial.p_application_step]. rewrite unfolded.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rewrite (selected_append arguments extra rarg argument selected), relevant.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
   econstructor; [exact H|]. cbn. rewrite constructor_switch, constructor.
   rewrite (replace_append arguments extra rarg computed argument selected). constructor.
Qed.

Lemma quot_dispatch_fuse budget (resume : head_resumption budget)
 Γ head cb instance matched arguments extra middle result first last :
 Ast.isApp head = false -> 3 < matched ->
 (forall args, TemplatePartial.p_application_step declarations universes Γ head args =
  TemplatePartial.p_quot_step declarations Γ head cb instance args matched) ->
 first + last <= budget ->
 local_work (TemplatePartial.p_quot_step declarations Γ head cb instance arguments matched)
  (Some middle) first ->
 local_work (let '(h,prefix) := AstUtils.decompose_app middle in
  TemplatePartial.p_application_step declarations universes Γ h (prefix ++ extra))
  (Some result) last ->
 exists work, local_work (TemplatePartial.p_application_step declarations universes Γ head
  (arguments ++ extra)) (Some result) work /\ work <= first + last + 1.
Proof.
 intros atom matched_bound dispatch bound start finish.
 unfold TemplatePartial.p_quot_step in start.
 destruct (nth_error arguments matched) as [argument|] eqn:selected.
 2: eapply dispatch_reflexive_fuse; [exact atom|exact start|exact finish].
 destruct (TemplatePartial.template_quot_relevance cb instance matched) as [relevance|] eqn:relevant;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in start.
 2: now depelim start.
 destruct relevance.
 2: eapply dispatch_reflexive_fuse; [exact atom|exact start|exact finish].
 assert (selected_bound : matched < length arguments).
 { apply nth_error_Some. congruence. }
 destruct (nth_error arguments 3) as [handler|] eqn:handler_at.
 2: apply nth_error_None in handler_at; lia.
 cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in start.
 depelim start. destruct value as [computed|]; cbn in start; [|now depelim start].
 destruct (TemplatePartial.p_quot_mk_spine declarations computed) as [element|] eqn:node;
 try rewrite handler_at in start.
 - cbn [TemplatePartial.call_whnf] in start. depelim start. depelim start.
   destruct (resume Γ (Ast.mkApps handler (element :: skipn (S matched) arguments))
    middle extra result called0 last ltac:(lia) H0 finish) as [work [continued cost]].
   rewrite AstUtils.mkApps_app in continued. cbn [app] in continued.
   exists (S (called + S (work + 1))). split; [|lia].
   rewrite dispatch. unfold TemplatePartial.p_quot_step.
   rewrite (selected_append arguments extra matched argument selected), relevant.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
   econstructor; [exact H|]. cbn -[nth_error]. rewrite node.
   rewrite (selected_append arguments extra 3 handler handler_at).
   cbn [TemplatePartial.call_whnf]. econstructor; [|constructor].
   rewrite skipn_app. replace (S matched - length arguments) with 0 by lia. cbn.
   exact continued.
 - depelim start.
   rewrite (AstUtils.decompose_app_mkApps head
    (firstn matched arguments ++ computed :: skipn (S matched) arguments)
    ltac:(rewrite atom; reflexivity)) in finish.
   rewrite dispatch in finish. unfold TemplatePartial.p_quot_step in finish.
   rewrite (selected_append _ extra matched computed
    (selected_replaced arguments matched computed argument selected)), relevant in finish.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind] in finish.
   depelim finish. destruct value as [next|]; cbn in finish; [|now depelim finish].
   assert (same : next = computed).
   { destruct (endpoints Γ argument computed called H) as [self shape].
     assert (same' : Some next = Some computed).
     { eapply (@graph_functional template_split_request template_split_response reference
       (split_local (request_whnf Γ computed)) (Some next) (Some computed));
       [eapply execution_work_graph; exact H0|exact self]. }
     congruence. }
   subst next. rewrite node in finish.
   rewrite (replace_append _ extra matched computed computed
    (selected_replaced arguments matched computed argument selected)) in finish.
   rewrite (replace_replaced arguments matched computed argument selected) in finish.
   depelim finish.
   exists (S (called + 1)). split; [|lia].
   rewrite dispatch. unfold TemplatePartial.p_quot_step.
   rewrite (selected_append arguments extra matched argument selected), relevant.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
   econstructor; [exact H|]. cbn -[nth_error]. rewrite node.
   rewrite (replace_append arguments extra matched computed argument selected). constructor.
Qed.

Lemma constant_dispatch_fuse budget (resume : head_resumption budget)
 Γ name instance arguments extra middle result first last :
 first + last <= budget ->
 local_work (TemplatePartial.p_application_step declarations universes Γ
  (Ast.tConst name instance) arguments) (Some middle) first ->
 local_work (let '(h,prefix) := AstUtils.decompose_app middle in
  TemplatePartial.p_application_step declarations universes Γ h (prefix ++ extra))
  (Some result) last ->
 exists work, local_work (TemplatePartial.p_application_step declarations universes Γ
  (Ast.tConst name instance) (arguments ++ extra)) (Some result) work /\
 work <= first + last + 1.
Proof.
 intros bound start finish. unfold TemplatePartial.p_application_step in start.
 destruct (template_quot_registered universes name) eqn:registered.
 2: eapply dispatch_reflexive_fuse; [reflexivity|exact start|exact finish].
 destruct (template_lookup declarations name) as [decl|] eqn:found.
 2: eapply dispatch_reflexive_fuse; [reflexivity|exact start|exact finish].
 destruct decl as [cb|md].
 2: eapply dispatch_reflexive_fuse; [reflexivity|exact start|exact finish].
 destruct cb.(Ast.Env.cst_quot) as [kind|] eqn:tagged.
 2: eapply dispatch_reflexive_fuse; [reflexivity|exact start|exact finish].
 destruct kind;
 try solve [eapply dispatch_reflexive_fuse; [reflexivity|exact start|exact finish]].
 - eapply quot_dispatch_fuse with (matched := 5) (resume := resume);
    [reflexivity|lia| |exact bound|exact start|exact finish].
   intro args. unfold TemplatePartial.p_application_step.
   rewrite registered, found, tagged. reflexivity.
 - eapply quot_dispatch_fuse with (matched := 4) (resume := resume);
    [reflexivity|lia| |exact bound|exact start|exact finish].
   intro args. unfold TemplatePartial.p_application_step.
   rewrite registered, found, tagged. reflexivity.
Qed.

Lemma dispatch_fuse budget (resume : head_resumption budget)
 Γ head arguments extra middle result first last :
 Ast.isApp head = false -> first + last <= budget ->
 local_work (TemplatePartial.p_application_step declarations universes Γ head arguments)
  (Some middle) first ->
 local_work (let '(h,prefix) := AstUtils.decompose_app middle in
  TemplatePartial.p_application_step declarations universes Γ h (prefix ++ extra))
  (Some result) last ->
 exists work, local_work (TemplatePartial.p_application_step declarations universes Γ head
  (arguments ++ extra)) (Some result) work /\ work <= first + last + 1.
Proof.
 intros atom bound start finish. destruct head; try discriminate atom;
 try solve [eapply dispatch_reflexive_fuse; [reflexivity|exact start|exact finish]].
 - eapply lambda_dispatch_fuse; eassumption.
 - eapply constant_dispatch_fuse; eassumption.
 - eapply fix_dispatch_fuse; eassumption.
Qed.

Lemma atomic_head_resumption Γ subject middle argument extra result first last :
 Ast.isApp subject = false -> head_work Γ subject middle first ->
 local_work (let '(h,prefix) := AstUtils.decompose_app middle in
  TemplatePartial.p_application_step declarations universes Γ h (prefix ++ argument :: extra))
  (Some result) last ->
 exists work, head_work Γ (Ast.mkApps subject (argument :: extra)) result work /\
 work <= first + last + 1.
Proof.
 intros atom start finish.
 assert (application : Ast.mkApps subject (argument :: extra) = Ast.tApp subject (argument :: extra)).
 { destruct subject; try reflexivity; discriminate atom. }
 exists (S (first + last)). split; [|lia]. apply weighted_head. rewrite application.
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
 econstructor; [exact start|]. cbn. exact finish.
Qed.
Definition head_fusion budget := forall Γ subject middle extra result first last,
 first + last <= budget -> head_work Γ subject middle first ->
 local_work (let '(h,prefix) := AstUtils.decompose_app middle in
  TemplatePartial.p_application_step declarations universes Γ h (prefix ++ extra))
  (Some result) last ->
 exists work, head_work Γ (Ast.mkApps subject extra) result work /\
 work <= first + last + 1.

Theorem head_fusion_bounded budget : head_fusion budget.
Proof.
 induction budget using lt_wf_ind.
 assert (resume : head_resumption budget).
 { intros Γ subject middle extra result first last smaller start finish.
   eapply (H (first+last) smaller); [lia|exact start|exact finish]. }
 intros Γ subject middle extra result first last bound start finish.
 destruct extra as [|argument extra].
 - destruct (AstUtils.decompose_app middle) as [head prefix] eqn:spine.
   rewrite app_nil_r in finish.
   assert (same : result = middle).
   { eapply dispatch_empty; [exact (endpoints Γ subject middle first start)|].
     rewrite spine, app_nil_r. exact finish. }
   subst result. exists first. split; [exact start|lia].
 - destruct subject;
   try solve [eapply atomic_head_resumption; [reflexivity|exact start|exact finish]].
   lazymatch type of start with
   | head_work _ (Ast.tApp ?f ?args) _ _ => rename f into head_function; rename args into arguments
   end.
   pose proof (head_weighted Γ (Ast.tApp head_function arguments) middle first start) as initial.
   cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in initial.
   depelim initial.
   lazymatch goal with
   | call : local_calls (request_whnf Γ head_function) ?answer ?cost |- _ =>
      rename call into called_graph; rename answer into head_answer; rename cost into head_cost
   end.
   destruct head_answer as [exposed|]; cbn in initial; [|now depelim initial].
   lazymatch type of initial with local_work _ _ ?cost => rename cost into prefix_cost end.
   destruct (AstUtils.decompose_app exposed) as [head prefix] eqn:spine.
   destruct (endpoints Γ head_function exposed head_cost called_graph) as [fixed shape].
   rewrite spine in shape. destruct shape as [atom [rebuild fixed_head]].
   destruct (dispatch_fuse budget resume Γ head (prefix ++ arguments) (argument :: extra)
    middle result prefix_cost last atom ltac:(lia) initial finish) as [work [computed cost]].
   rewrite <-app_assoc in computed.
   exists (S (head_cost + work)). split; [|lia]. apply weighted_head.
   cbn [Ast.mkApps TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
   econstructor; [exact called_graph|]. cbn. rewrite spine. exact computed.
Qed.

Theorem retained_application_flatten Γ function arguments result work :
 head_work Γ (Ast.tApp function arguments) result work ->
 exists remaining, head_work Γ (Ast.mkApps function arguments) result remaining /\ remaining <= work.
Proof.
 intro execution. apply head_weighted in execution.
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
 depelim execution. destruct value as [middle|]; cbn in execution; [|now depelim execution].
 destruct (head_fusion_bounded (called + continued) Γ function middle arguments result called continued
  ltac:(lia) H execution) as [remaining [computed cost]].
 exists remaining. split; [exact computed|lia].
Qed.
End Counted.
End TemplateDeltaFreeFusion.
