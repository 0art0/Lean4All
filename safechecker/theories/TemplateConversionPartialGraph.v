(* Distributed under the terms of the MIT license. *)
(** Compositional execution rules for the direct partial Template checker. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial PartialFixpointGraph TemplateConversionLocalModel.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From Partial Require Import Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Graph.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).

Lemma template_generic_call q result :
 template_local_call q result -> exec (o_rec q o_ret) result.
Proof. intro called. eapply template_local_rec; [exact called|template_local_constructor]. Qed.

Lemma template_generic_call_inv q result :
 exec (o_rec q o_ret) result -> template_local_call q result.
Proof.
 intro execution.
 destruct (template_local_rec_inv q o_ret result execution) as [value [called returned]].
 apply (template_local_ret_inv) in returned. subst result. exact called.
Qed.

Lemma template_generic_head Γ t result :
 template_local_call (request_whnf Γ t) result ->
 exec (TemplatePartial.call_whnf Γ t) result.
Proof. exact (template_generic_call (request_whnf Γ t) result). Qed.

Lemma template_generic_head_inv Γ t result :
 exec (TemplatePartial.call_whnf Γ t) result -> template_local_call (request_whnf Γ t) result.
Proof. exact (template_generic_call_inv (request_whnf Γ t) result). Qed.

Lemma template_generic_infer Γ t result :
 template_local_call (request_infer Γ t) result -> exec (TemplatePartial.infer Γ t) result.
Proof. exact (template_generic_call (request_infer Γ t) result). Qed.

Lemma template_generic_sort Γ t result :
 template_local_call (request_sort Γ t) result -> exec (TemplatePartial.sort_of Γ t) result.
Proof. exact (template_generic_call (request_sort Γ t) result). Qed.

Lemma template_generic_compare Γ A s t u result :
 template_local_call (request_compare Γ A s t u) result -> exec (TemplatePartial.compare Γ A s t u) result.
Proof. exact (template_generic_call (request_compare Γ A s t u) result). Qed.

Lemma template_generic_neutral Γ t u result :
 template_local_call (request_neutral Γ t u) result -> exec (TemplatePartial.neutral Γ t u) result.
Proof. exact (template_generic_call (request_neutral Γ t u) result). Qed.

Lemma template_generic_step_execution q result (local : template_local_request q = true) :
 template_local_call q result <-> exec (TemplatePartial.step Σ universes q) result.
Proof. apply template_local_step. exact local. Qed.

Lemma template_generic_bind {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) x result :
 exec tree (Some x) -> exec (k x) result ->
 exec (TemplatePartial.action_bind tree k) result.
Proof.
 intros first last. unfold TemplatePartial.action_bind.
 eapply template_local_bind; [exact first|exact last].
Qed.

Lemma template_generic_bind_none {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) :
 exec tree None -> exec (TemplatePartial.action_bind tree k) None.
Proof.
 intro first. unfold TemplatePartial.action_bind.
 eapply template_local_bind; [exact first|template_local_constructor].
Qed.

Lemma template_generic_bind_inv {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) result :
 exec (TemplatePartial.action_bind tree k) result ->
 (exec tree None /\ result = None) \/
 exists x, exec tree (Some x) /\ exec (k x) result.
Proof.
 intro execution.
 destruct (template_local_bind_inv tree _ result execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|].
   symmetry. exact (template_local_ret_inv None result last).
Qed.

Lemma template_generic_and_true first next result :
 exec first (Some true) -> exec (next tt) result ->
 exec (TemplatePartial.action_and first next) result.
Proof.
 intros accepted rest. unfold TemplatePartial.action_and.
 eapply template_generic_bind; [exact accepted|exact rest].
Qed.

Lemma template_generic_and_false first next :
 exec first (Some false) -> exec (TemplatePartial.action_and first next) (Some false).
Proof.
 intro rejected. unfold TemplatePartial.action_and.
 eapply template_generic_bind; [exact rejected|template_local_constructor].
Qed.

Lemma template_generic_and_none first next :
 exec first None -> exec (TemplatePartial.action_and first next) None.
Proof. intro failed. apply template_generic_bind_none. exact failed. Qed.

Lemma template_generic_list_accepts {X} (compare : X -> X -> TemplatePartial.action bool) xs ys :
 Forall2 (fun x y => exec (compare x y) (Some true)) xs ys ->
 exec (TemplatePartial.p_compare_list compare xs ys) (Some true).
Proof.
 intro comparisons. induction comparisons; cbn [TemplatePartial.p_compare_list].
 - template_local_constructor.
 - apply template_generic_and_true; assumption.
Qed.

Lemma template_generic_list_progress {X} (compare : X -> X -> TemplatePartial.action bool) xs ys :
 Forall2 (fun x y => exists answer, exec (compare x y) (Some answer)) xs ys ->
 exists answer, exec (TemplatePartial.p_compare_list compare xs ys) (Some answer).
Proof.
 intro comparisons. induction comparisons as [|x y xs ys [answer first] rest ih].
 - exists true. template_local_constructor.
 - cbn [TemplatePartial.p_compare_list]. destruct answer.
   + destruct ih as [last complete]. exists last.
     apply template_generic_and_true; assumption.
   + exists false. apply template_generic_and_false. exact first.
Qed.

Lemma template_generic_whnf_cast Γ t kind A result :
 template_local_call (request_whnf Γ t) result ->
 template_local_call (request_whnf Γ (Ast.tCast t kind A)) result.
Proof.
 intro child. template_local_execution.
 change (exec (TemplatePartial.call_whnf Γ t) result).
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_let Γ na value A t result :
 template_local_call (request_whnf Γ (Ast.subst0 [value] t)) result ->
 template_local_call (request_whnf Γ (Ast.tLetIn na value A t)) result.
Proof.
 intro child. template_local_execution.
 change (exec (TemplatePartial.call_whnf Γ (Ast.subst0 [value] t)) result).
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_application Γ f args head prefix h result :
 template_local_call (request_whnf Γ f) (Some h) ->
 AstUtils.decompose_app h = (head, prefix) ->
 exec (TemplatePartial.p_application_step Γ head (prefix ++ args)) result ->
 template_local_call (request_whnf Γ (Ast.tApp f args)) result.
Proof.
 intros exposed decomposed continued. template_local_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tApp f args)) result).
 cbn [TemplatePartial.whnf_step].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 rw decomposed. exact continued.
Qed.

Lemma template_generic_whnf_projection Γ pr c c' result :
 template_local_call (request_whnf Γ c) (Some c') ->
 exec (TemplatePartial.p_projection_step Γ pr c') result ->
 template_local_call (request_whnf Γ (Ast.tProj pr c)) result.
Proof.
 intros exposed continued. template_local_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj pr c)) result).
 cbn [TemplatePartial.whnf_step].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|exact continued].
Qed.

Lemma template_generic_application_beta Γ na A t a args result :
 template_local_call (request_whnf Γ (Ast.mkApps (Ast.subst0 [a] t) args)) result ->
 exec (TemplatePartial.p_application_step Γ (Ast.tLambda na A t) (a :: args)) result.
Proof. apply template_generic_head. Qed.

Lemma template_generic_projection_constructor Γ pr ind k inst args c result :
 eqb ind pr.(proj_ind) = true ->
 nth_error args (pr.(proj_npars) + pr.(proj_arg)) = Some c ->
 template_local_call (request_whnf Γ c) result ->
 exec (TemplatePartial.p_projection_step Γ pr (Ast.mkApps (Ast.tConstruct ind k inst) args)) result.
Proof.
 intros same field child. unfold TemplatePartial.p_projection_step.
 rw decompose_app_mkApps //= same field.
 apply template_generic_head. exact child.
Qed.
End Graph.

(** The original checker instantiates the same local execution rules. *)
Section Graph.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_partial_call q result :
 graph body q result -> exec (o_rec q o_ret) result.
Proof. intros; eapply (template_generic_call Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_call_inv q result :
 exec (o_rec q o_ret) result -> graph body q result.
Proof. intros; eapply (template_generic_call_inv Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_head Γ t result :
 graph body (request_whnf Γ t) result ->
 exec (TemplatePartial.call_whnf Γ t) result.
Proof. intros; eapply (template_generic_head Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_head_inv Γ t result :
 exec (TemplatePartial.call_whnf Γ t) result -> graph body (request_whnf Γ t) result.
Proof. intros; eapply (template_generic_head_inv Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_infer Γ t result :
 graph body (request_infer Γ t) result -> exec (TemplatePartial.infer Γ t) result.
Proof. intros; eapply (template_generic_infer Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_sort Γ t result :
 graph body (request_sort Γ t) result -> exec (TemplatePartial.sort_of Γ t) result.
Proof. intros; eapply (template_generic_sort Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_compare Γ A s t u result :
 graph body (request_compare Γ A s t u) result -> exec (TemplatePartial.compare Γ A s t u) result.
Proof. intros; eapply (template_generic_compare Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_neutral Γ t u result :
 graph body (request_neutral Γ t u) result -> exec (TemplatePartial.neutral Γ t u) result.
Proof. intros; eapply (template_generic_neutral Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_step_execution q result :
 graph body q result <-> exec (body q) result.
Proof. split; [apply orec_graph_returns|apply orec_returns_graph]. Qed.

Lemma template_partial_bind {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) x result :
 exec tree (Some x) -> exec (k x) result ->
 exec (TemplatePartial.action_bind tree k) result.
Proof. intros; eapply (template_generic_bind Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_bind_none {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) :
 exec tree None -> exec (TemplatePartial.action_bind tree k) None.
Proof. intros; eapply (template_generic_bind_none Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_bind_inv {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) result :
 exec (TemplatePartial.action_bind tree k) result ->
 (exec tree None /\ result = None) \/
 exists x, exec tree (Some x) /\ exec (k x) result.
Proof. intros; eapply (template_generic_bind_inv Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_and_true first next result :
 exec first (Some true) -> exec (next tt) result ->
 exec (TemplatePartial.action_and first next) result.
Proof. intros; eapply (template_generic_and_true Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_and_false first next :
 exec first (Some false) -> exec (TemplatePartial.action_and first next) (Some false).
Proof. intros; eapply (template_generic_and_false Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_and_none first next :
 exec first None -> exec (TemplatePartial.action_and first next) None.
Proof. intros; eapply (template_generic_and_none Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_list_accepts {X} (compare : X -> X -> TemplatePartial.action bool) xs ys :
 Forall2 (fun x y => exec (compare x y) (Some true)) xs ys ->
 exec (TemplatePartial.p_compare_list compare xs ys) (Some true).
Proof. intros; eapply (template_generic_list_accepts Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_list_progress {X} (compare : X -> X -> TemplatePartial.action bool) xs ys :
 Forall2 (fun x y => exists answer, exec (compare x y) (Some answer)) xs ys ->
 exists answer, exec (TemplatePartial.p_compare_list compare xs ys) (Some answer).
Proof. intros; eapply (template_generic_list_progress Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_cast Γ t kind A result :
 graph body (request_whnf Γ t) result ->
 graph body (request_whnf Γ (Ast.tCast t kind A)) result.
Proof. intros; eapply (template_generic_whnf_cast Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_let Γ na value A t result :
 graph body (request_whnf Γ (Ast.subst0 [value] t)) result ->
 graph body (request_whnf Γ (Ast.tLetIn na value A t)) result.
Proof. intros; eapply (template_generic_whnf_let Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_application Γ f args head prefix h result :
 graph body (request_whnf Γ f) (Some h) ->
 AstUtils.decompose_app h = (head, prefix) ->
 exec (TemplatePartial.p_application_step Γ head (prefix ++ args)) result ->
 graph body (request_whnf Γ (Ast.tApp f args)) result.
Proof. intros; eapply (template_generic_whnf_application Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_projection Γ pr c c' result :
 graph body (request_whnf Γ c) (Some c') ->
 exec (TemplatePartial.p_projection_step Γ pr c') result ->
 graph body (request_whnf Γ (Ast.tProj pr c)) result.
Proof. intros; eapply (template_generic_whnf_projection Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_beta Γ na A t a args result :
 graph body (request_whnf Γ (Ast.mkApps (Ast.subst0 [a] t) args)) result ->
 exec (TemplatePartial.p_application_step Γ (Ast.tLambda na A t) (a :: args)) result.
Proof. intros; eapply (template_generic_application_beta Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_projection_constructor Γ pr ind k inst args c result :
 eqb ind pr.(proj_ind) = true ->
 nth_error args (pr.(proj_npars) + pr.(proj_arg)) = Some c ->
 graph body (request_whnf Γ c) result ->
 exec (TemplatePartial.p_projection_step Γ pr (Ast.mkApps (Ast.tConstruct ind k inst) args)) result.
Proof. intros; eapply (template_generic_projection_constructor Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.
End Graph.
