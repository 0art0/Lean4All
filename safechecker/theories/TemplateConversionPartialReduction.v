(* Distributed under the terms of the MIT license. *)
(** Operational graph rules for weak-head reduction. A rule carries only
    the recursive executions it actually uses; rejected guards and blocked
    eliminations require no execution of their continuations. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateSyntaxEquality
 PartialFixpointGraph TemplateConversionPartialGraph.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.
Local Ltac partial_execution := template_local_execution.

Section Reduction.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).

Lemma template_generic_whnf_leaf Γ t :
 (match t with
  | T.tRel _ | T.tConst _ _ | T.tApp _ _ | T.tCase _ _ _ _ | T.tProj _ _
  | T.tLetIn _ _ _ _ | T.tCast _ _ _ => False
  | _ => True end) ->
 template_local_call (request_whnf Γ t) (Some t).
Proof.
 intro leaf. partial_execution.
 destruct t; try contradiction; template_local_constructor.
Qed.

Lemma template_generic_whnf_atomic_spine Γ head args :
 (match head with T.tInd _ _ | T.tConstruct _ _ _ | T.tCoFix _ _ => True | _ => False end) ->
 template_local_call (request_whnf Γ (T.mkApps head args)) (Some (T.mkApps head args)).
Proof.
 intro atom. destruct head; try contradiction; destruct args as [|arg args];
   try (apply template_generic_whnf_leaf; exact I).
 all: partial_execution; cbn [TemplatePartial.step TemplatePartial.whnf_step T.mkApps].
 all: eapply template_generic_bind;
   [apply template_generic_head, template_generic_whnf_leaf; exact I|template_local_constructor].
Qed.

Lemma template_generic_whnf_assumption Γ k d :
 nth_error Γ k = Some d -> d.(B.decl_body) = None ->
 template_local_call (request_whnf Γ (T.tRel k)) (Some (T.tRel k)).
Proof.
 intros selected assumption. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tRel k)) (Some (T.tRel k))).
 cbn [TemplatePartial.whnf_step]. rw selected assumption. template_local_constructor.
Qed.

Lemma template_generic_whnf_definition Γ k d value (result : option T.term) :
 nth_error Γ k = Some d -> d.(B.decl_body) = Some value ->
 template_local_call (request_whnf Γ (T.lift (S k) 0 value)) result ->
 template_local_call (request_whnf Γ (T.tRel k)) result.
Proof.
 intros selected defined child. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tRel k)) result).
 cbn [TemplatePartial.whnf_step]. rw selected defined.
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_constant Γ kn inst cb value (result : option T.term) :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = Some value ->
 template_local_call (request_whnf Γ (subst_instance inst value)) result ->
 template_local_call (request_whnf Γ (T.tConst kn inst)) result.
Proof.
 intros declared defined child. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tConst kn inst)) result).
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared defined. apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_axiom Γ kn inst cb :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = None ->
 template_local_call (request_whnf Γ (T.tConst kn inst)) (Some (T.tConst kn inst)).
Proof.
 intros declared axiom. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tConst kn inst)) (Some (T.tConst kn inst))).
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared axiom. template_local_constructor.
Qed.

Lemma template_generic_application_blocked Γ f args :
 (match f,args with
  | T.tLambda _ _ _,_ :: _ | T.tFix _ _,_ => False
  | _,_ => True end) ->
 exec (TemplatePartial.p_application_step Γ f args) (Some (T.mkApps f args)).
Proof.
 intro blocked. destruct f; try contradiction; try template_local_constructor.
 destruct args; [template_local_constructor|contradiction].
Qed.

Lemma template_generic_application_fix_irrelevant Γ ds idx args rarg value arg :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg ->
 template_fix_relevance ds idx = Some Irrelevant ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof.
 intros unfolded selected relevance.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded selected relevance. template_local_constructor.
Qed.

Lemma template_generic_application_fix_short Γ ds idx args rarg value :
 template_unfold false ds idx = Some (rarg,value) -> nth_error args rarg = None ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof.
 intros unfolded short.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded short. template_local_constructor.
Qed.

Lemma template_generic_application_fix Γ ds idx args rarg value arg arg' ind k inst fields (result : option T.term) :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg -> template_fix_relevance ds idx = Some Relevant ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 AstUtils.decompose_app arg' = (T.tConstruct ind k inst,fields) ->
 template_local_call (request_whnf Γ
   (T.mkApps value (firstn rarg args ++ arg' :: skipn (S rarg) args))) result ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args) result.
Proof.
 intros unfolded selected relevance argument constructor child.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded selected relevance.
 eapply template_generic_bind; [apply template_generic_head; exact argument|].
 rw constructor. apply template_generic_head. exact child.
Qed.

Lemma template_generic_application_fix_stuck Γ ds idx args rarg value arg arg' head fields :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg -> template_fix_relevance ds idx = Some Relevant ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 AstUtils.decompose_app arg' = (head,fields) ->
 (match head with T.tConstruct _ _ _ => False | _ => True end) ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) (firstn rarg args ++ arg' :: skipn (S rarg) args))).
Proof.
 intros unfolded selected relevance argument decomposed stuck.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded selected relevance.
 eapply template_generic_bind; [apply template_generic_head; exact argument|].
 rw decomposed. destruct head; try contradiction; template_local_constructor.
Qed.

Lemma template_generic_projection_cofix Γ pr ds idx args rarg value (result : option T.term) :
 template_unfold true ds idx = Some (rarg,value) ->
 template_local_call (request_whnf Γ (T.tProj pr (T.mkApps value args))) result ->
 exec (TemplatePartial.p_projection_step Γ pr (T.mkApps (T.tCoFix ds idx) args)) result.
Proof.
 intros unfolded child. unfold TemplatePartial.p_projection_step.
 rw decompose_app_mkApps //=.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded. apply template_generic_head. exact child.
Qed.

Lemma template_generic_projection_stuck Γ pr c head args :
 AstUtils.decompose_app c = (head,args) ->
 (match head with T.tConstruct _ _ _ | T.tCoFix _ _ => False | _ => True end) ->
 exec (TemplatePartial.p_projection_step Γ pr c) (Some (T.tProj pr c)).
Proof.
 intros decomposed stuck. unfold TemplatePartial.p_projection_step. rw decomposed.
 destruct head; try contradiction; template_local_constructor.
Qed.
Local Abbreviation case_step :=
 (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare).

Lemma template_generic_whnf_case Γ ci p c brs (result : option T.term) :
 exec (case_step Γ ci p c brs) result ->
 template_local_call (request_whnf Γ (T.tCase ci p c brs)) result.
Proof. intro execution. partial_execution. exact execution. Qed.

Lemma template_generic_case_stuck Γ ci p c brs md id c' head args :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Relevant ->
 template_local_call (request_whnf Γ c) (Some c') ->
 AstUtils.decompose_app c' = (head,args) ->
 (match head with T.tConstruct _ _ _ | T.tCoFix _ _ => False | _ => True end) ->
 exec (case_step Γ ci p c brs) (Some (T.tCase ci p c' brs)).
Proof.
 intros declared relevance scrutinee decomposed stuck.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared relevance.
 eapply template_generic_bind; [apply template_generic_head; exact scrutinee|].
 rw decomposed. destruct head; try contradiction; template_local_constructor.
Qed.

Lemma template_generic_case_iota Γ ci p c brs md id c' ind k inst args br cd fields values
 (result : option T.term) :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Relevant ->
 template_local_call (request_whnf Γ c) (Some c') ->
 AstUtils.decompose_app c' = (T.tConstruct ind k inst,args) ->
 eqb ind ci.(ci_ind) = true ->
 universes.(template_instance_compare) inst p.(T.puinst) = Some true ->
 nth_error brs k = Some br -> nth_error id.(E.ind_ctors) k = Some cd ->
 template_fields_context ci.(ci_ind) p.(T.puinst) md cd p.(T.pparams) br.(T.bcontext) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) args) = Some values ->
 template_local_call (request_whnf Γ (T.subst0 values br.(T.bbody))) result ->
 exec (case_step Γ ci p c brs) result.
Proof.
 intros declared relevance scrutinee decomposed same instances branch constructor fields_ready values_ready child.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared relevance.
 eapply template_generic_bind; [apply template_generic_head; exact scrutinee|].
 rw decomposed same.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw instances branch constructor fields_ready values_ready.
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_case_irrelevant Γ ci p c brs md id :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Irrelevant ->
 (match id.(E.ind_ctors),brs,id.(E.ind_kelim) with
  | [_],[_],IntoAny => False | _,_,_ => True end) ->
 exec (case_step Γ ci p c brs) (Some (T.tCase ci p c brs)).
Proof.
 intros declared relevance other. unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared relevance.
 destruct (E.ind_ctors id) as [|cd [|cd' ctors]];
   destruct brs as [|br [|br' branches]]; try template_local_constructor.
 destruct (E.ind_kelim id); try template_local_constructor; contradiction.
Qed.

(** The guard and its continuation are independent recursive executions.
    In particular, rejecting the guard does not evaluate the scrutinee. *)
Lemma template_generic_case_singleton Γ ci p c md id cd br indices result_type fields branch_type
 guard (result : option T.term) :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Irrelevant ->
 id.(E.ind_ctors) = [cd] -> id.(E.ind_kelim) = IntoAny -> p.(T.pinvert) = Some indices ->
 template_motive_application ci md id p indices c = Some result_type ->
 template_branch_application ci md id p cd 0 br.(T.bcontext) = Some (fields,branch_type) ->
 template_local_call (request_compare (fields ++ Γ) (T.tSort Sort.type0) (Sort.super Sort.type0)
   (T.lift (List.length fields) 0 result_type) branch_type) (Some guard) ->
 exec (if template_constructor_fields_are_proofs cd && guard then
   TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c [br] cd br fields
   else TemplatePartial.lift_option (Some (T.tCase ci p c [br]))) result ->
 exec (case_step Γ ci p c [br]) result.
Proof.
 intros declared relevance constructors elimination indices_ready motive branch compared continued.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared relevance constructors elimination indices_ready motive branch.
 eapply template_generic_bind.
 - apply template_generic_compare. exact compared.
 - exact continued.
Qed.

Lemma template_generic_singleton_finish Γ ci p c brs cd br fields values
 (result : option T.term) :
 template_context_values fields
   (List.rev (template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args))
     (List.length fields) fields)) = Some values ->
 eqb_template_term (T.subst0 values br.(T.bbody)) (T.tCase ci p c brs) = false ->
 template_local_call (request_whnf Γ (T.subst0 values br.(T.bbody))) result ->
 exec (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c brs cd br fields) result.
Proof.
 intros values_ready different child. unfold TemplatePartial.p_singleton_finish.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw values_ready different. apply template_generic_head. exact child.
Qed.

Lemma template_generic_singleton_self Γ ci p c brs cd br fields values :
 template_context_values fields
   (List.rev (template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args))
     (List.length fields) fields)) = Some values ->
 eqb_template_term (T.subst0 values br.(T.bbody)) (T.tCase ci p c brs) = true ->
 exec (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c brs cd br fields)
   (Some (T.tCase ci p c brs)).
Proof.
 intros values_ready same. unfold TemplatePartial.p_singleton_finish.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw values_ready same. template_local_constructor.
Qed.
End Reduction.

(** The original checker instantiates the same local execution rules. *)
Section Reduction.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_partial_whnf_leaf Γ t :
 (match t with
  | T.tRel _ | T.tConst _ _ | T.tApp _ _ | T.tCase _ _ _ _ | T.tProj _ _
  | T.tLetIn _ _ _ _ | T.tCast _ _ _ => False
  | _ => True end) ->
 graph body (request_whnf Γ t) (Some t).
Proof. intros; eapply (template_generic_whnf_leaf Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_atomic_spine Γ head args :
 (match head with T.tInd _ _ | T.tConstruct _ _ _ | T.tCoFix _ _ => True | _ => False end) ->
 graph body (request_whnf Γ (T.mkApps head args)) (Some (T.mkApps head args)).
Proof. intros; eapply (template_generic_whnf_atomic_spine Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_assumption Γ k d :
 nth_error Γ k = Some d -> d.(B.decl_body) = None ->
 graph body (request_whnf Γ (T.tRel k)) (Some (T.tRel k)).
Proof. intros; eapply (template_generic_whnf_assumption Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_definition Γ k d value (result : option T.term) :
 nth_error Γ k = Some d -> d.(B.decl_body) = Some value ->
 graph body (request_whnf Γ (T.lift (S k) 0 value)) result ->
 graph body (request_whnf Γ (T.tRel k)) result.
Proof. intros; eapply (template_generic_whnf_definition Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_constant Γ kn inst cb value (result : option T.term) :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = Some value ->
 graph body (request_whnf Γ (subst_instance inst value)) result ->
 graph body (request_whnf Γ (T.tConst kn inst)) result.
Proof. intros; eapply (template_generic_whnf_constant Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_axiom Γ kn inst cb :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = None ->
 graph body (request_whnf Γ (T.tConst kn inst)) (Some (T.tConst kn inst)).
Proof. intros; eapply (template_generic_whnf_axiom Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_blocked Γ f args :
 (match f,args with
  | T.tLambda _ _ _,_ :: _ | T.tFix _ _,_ => False
  | _,_ => True end) ->
 exec (TemplatePartial.p_application_step Γ f args) (Some (T.mkApps f args)).
Proof. intros; eapply (template_generic_application_blocked Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_fix_irrelevant Γ ds idx args rarg value arg :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg ->
 template_fix_relevance ds idx = Some Irrelevant ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof. intros; eapply (template_generic_application_fix_irrelevant Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_fix_short Γ ds idx args rarg value :
 template_unfold false ds idx = Some (rarg,value) -> nth_error args rarg = None ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof. intros; eapply (template_generic_application_fix_short Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_fix Γ ds idx args rarg value arg arg' ind k inst fields (result : option T.term) :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg -> template_fix_relevance ds idx = Some Relevant ->
 graph body (request_whnf Γ arg) (Some arg') ->
 AstUtils.decompose_app arg' = (T.tConstruct ind k inst,fields) ->
 graph body (request_whnf Γ
   (T.mkApps value (firstn rarg args ++ arg' :: skipn (S rarg) args))) result ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args) result.
Proof. intros; eapply (template_generic_application_fix Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_fix_stuck Γ ds idx args rarg value arg arg' head fields :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg -> template_fix_relevance ds idx = Some Relevant ->
 graph body (request_whnf Γ arg) (Some arg') ->
 AstUtils.decompose_app arg' = (head,fields) ->
 (match head with T.tConstruct _ _ _ => False | _ => True end) ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) (firstn rarg args ++ arg' :: skipn (S rarg) args))).
Proof. intros; eapply (template_generic_application_fix_stuck Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_projection_cofix Γ pr ds idx args rarg value (result : option T.term) :
 template_unfold true ds idx = Some (rarg,value) ->
 graph body (request_whnf Γ (T.tProj pr (T.mkApps value args))) result ->
 exec (TemplatePartial.p_projection_step Γ pr (T.mkApps (T.tCoFix ds idx) args)) result.
Proof. intros; eapply (template_generic_projection_cofix Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_projection_stuck Γ pr c head args :
 AstUtils.decompose_app c = (head,args) ->
 (match head with T.tConstruct _ _ _ | T.tCoFix _ _ => False | _ => True end) ->
 exec (TemplatePartial.p_projection_step Γ pr c) (Some (T.tProj pr c)).
Proof. intros; eapply (template_generic_projection_stuck Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.
Local Abbreviation case_step :=
 (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare).

Lemma template_partial_whnf_case Γ ci p c brs (result : option T.term) :
 exec (case_step Γ ci p c brs) result ->
 graph body (request_whnf Γ (T.tCase ci p c brs)) result.
Proof. intros; eapply (template_generic_whnf_case Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_case_stuck Γ ci p c brs md id c' head args :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Relevant ->
 graph body (request_whnf Γ c) (Some c') ->
 AstUtils.decompose_app c' = (head,args) ->
 (match head with T.tConstruct _ _ _ | T.tCoFix _ _ => False | _ => True end) ->
 exec (case_step Γ ci p c brs) (Some (T.tCase ci p c' brs)).
Proof. intros; eapply (template_generic_case_stuck Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_case_iota Γ ci p c brs md id c' ind k inst args br cd fields values
 (result : option T.term) :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Relevant ->
 graph body (request_whnf Γ c) (Some c') ->
 AstUtils.decompose_app c' = (T.tConstruct ind k inst,args) ->
 eqb ind ci.(ci_ind) = true ->
 universes.(template_instance_compare) inst p.(T.puinst) = Some true ->
 nth_error brs k = Some br -> nth_error id.(E.ind_ctors) k = Some cd ->
 template_fields_context ci.(ci_ind) p.(T.puinst) md cd p.(T.pparams) br.(T.bcontext) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) args) = Some values ->
 graph body (request_whnf Γ (T.subst0 values br.(T.bbody))) result ->
 exec (case_step Γ ci p c brs) result.
Proof. intros; eapply (template_generic_case_iota Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_case_irrelevant Γ ci p c brs md id :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Irrelevant ->
 (match id.(E.ind_ctors),brs,id.(E.ind_kelim) with
  | [_],[_],IntoAny => False | _,_,_ => True end) ->
 exec (case_step Γ ci p c brs) (Some (T.tCase ci p c brs)).
Proof. intros; eapply (template_generic_case_irrelevant Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

(** The guard and its continuation are independent recursive executions.
    In particular, rejecting the guard does not evaluate the scrutinee. *)
Lemma template_partial_case_singleton Γ ci p c md id cd br indices result_type fields branch_type
 guard (result : option T.term) :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Irrelevant ->
 id.(E.ind_ctors) = [cd] -> id.(E.ind_kelim) = IntoAny -> p.(T.pinvert) = Some indices ->
 template_motive_application ci md id p indices c = Some result_type ->
 template_branch_application ci md id p cd 0 br.(T.bcontext) = Some (fields,branch_type) ->
 graph body (request_compare (fields ++ Γ) (T.tSort Sort.type0) (Sort.super Sort.type0)
   (T.lift (List.length fields) 0 result_type) branch_type) (Some guard) ->
 exec (if template_constructor_fields_are_proofs cd && guard then
   TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c [br] cd br fields
   else TemplatePartial.lift_option (Some (T.tCase ci p c [br]))) result ->
 exec (case_step Γ ci p c [br]) result.
Proof. intros; eapply (template_generic_case_singleton Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_singleton_finish Γ ci p c brs cd br fields values
 (result : option T.term) :
 template_context_values fields
   (List.rev (template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args))
     (List.length fields) fields)) = Some values ->
 eqb_template_term (T.subst0 values br.(T.bbody)) (T.tCase ci p c brs) = false ->
 graph body (request_whnf Γ (T.subst0 values br.(T.bbody))) result ->
 exec (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c brs cd br fields) result.
Proof. intros; eapply (template_generic_singleton_finish Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_singleton_self Γ ci p c brs cd br fields values :
 template_context_values fields
   (List.rev (template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args))
     (List.length fields) fields)) = Some values ->
 eqb_template_term (T.subst0 values br.(T.bbody)) (T.tCase ci p c brs) = true ->
 exec (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c brs cd br fields)
   (Some (T.tCase ci p c brs)).
Proof. intros; eapply (template_generic_singleton_self Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.
End Reduction.
