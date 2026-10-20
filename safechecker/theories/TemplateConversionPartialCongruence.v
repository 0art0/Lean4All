(* Distributed under the terms of the MIT license. *)
(** Weak-head execution agreement through the frames that force a subterm. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialGraph TemplateConversionPartialPrefixes TemplateConversionPartialReduction
 PartialFixpointGraph TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Congruence.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.
Local Abbreviation exec := (template_local_exec).

Definition template_generic_head_equal Γ t u : Prop :=
 template_generic_prefix declarations universes Γ t u /\
 template_generic_prefix declarations universes Γ u t.

Lemma template_generic_head_equal_value Γ t u value
 (left : template_local_call (request_whnf Γ t) (Some value))
 (right : template_local_call (request_whnf Γ u) (Some value)) :
 template_generic_head_equal Γ t u.
Proof.
 split; intros result execution.
 - pose proof (same := template_local_functional _ _ _ right execution). subst result. exact left.
 - pose proof (same := template_local_functional _ _ _ left execution). subst result. exact right.
Qed.

Lemma template_generic_head_equal_progress Γ t u value :
 template_generic_head_equal Γ t u ->
 template_local_call (request_whnf Γ u) (Some value) ->
 template_local_call (request_whnf Γ t) (Some value).
Proof. intros [forward _] ready. exact (forward _ ready). Qed.

Lemma template_generic_head_equal_application Γ t u args :
 template_generic_head_equal Γ t u ->
 template_generic_head_equal Γ (Ast.tApp t args) (Ast.tApp u args).
Proof.
 intros [left right]. split; apply template_generic_prefix_application; assumption.
Qed.

Lemma template_generic_head_equal_projection Γ pr t u :
 template_generic_head_equal Γ t u ->
 template_generic_head_equal Γ (Ast.tProj pr t) (Ast.tProj pr u).
Proof.
 intros [left right]. split; apply template_generic_prefix_projection; assumption.
Qed.

Lemma template_generic_head_equal_case Γ ci p t u brs md id
 (declared : template_inductive declarations ci.(ci_ind) = Some (md,id))
 (relevant : id.(Ast.Env.ind_relevance) = Relevant) :
 template_generic_head_equal Γ t u ->
 template_generic_head_equal Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof.
 intros [left right]. split; eapply template_generic_prefix_relevant_case; eassumption.
Qed.

(** Invert a finite application execution at an independently established
    head result. Functionality identifies the head used by its dispatch. *)
Lemma template_generic_application_dispatch Γ f args h head prefix result
 (exposed : template_local_call (request_whnf Γ f) (Some h))
 (parts : AstUtils.decompose_app h = (head,prefix))
 (execution : template_local_call (request_whnf Γ (Ast.tApp f args)) result) :
 exec (TemplatePartial.p_application_step Γ head (prefix ++ args)) result.
Proof.
 template_local_unfold execution.
 change (exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ f)
   (fun h => let '(head,prefix) := AstUtils.decompose_app h in
     TemplatePartial.p_application_step Γ head (prefix ++ args))) result) in execution.
 destruct (template_generic_bind_inv declarations universes _ _ _ execution)
   as [[failed same]|[h' [called continued]]].
 - apply template_generic_head_inv in failed.
   pose proof (impossible := template_local_functional _ _ _ exposed failed). discriminate.
 - apply template_generic_head_inv in called.
   pose proof (same := template_local_functional _ _ _ exposed called).
   injection same as <-. now rw parts in continued.
Qed.

Lemma template_generic_flat_application Γ source h prefix args result
 (source_atom : Ast.isApp source = false) (head_atom : Ast.isApp h = false)
 (nonempty : args <> [])
 (source_ready : template_local_call (request_whnf Γ source) (Some (Ast.mkApps h prefix)))
 (atom_ready : template_local_call (request_whnf Γ h) (Some h))
 (continued : template_local_call (request_whnf Γ (Ast.mkApps h (prefix ++ args))) result) :
 template_local_call (request_whnf Γ (Ast.mkApps source args)) result.
Proof.
 destruct args as [|a args]; [contradiction|].
 replace (Ast.mkApps source (a :: args)) with (Ast.tApp source (a :: args))
   by (destruct source; reflexivity || discriminate source_atom).
 assert (target : Ast.mkApps h (prefix ++ a :: args) = Ast.tApp h (prefix ++ a :: args)).
 { destruct prefix; destruct h; reflexivity || discriminate head_atom. }
 rw target in continued.
 eapply template_generic_whnf_application with (head := h) (prefix := prefix)
   (h := Ast.mkApps h prefix).
 - exact source_ready.
 - apply AstUtils.decompose_app_mkApps. now rw head_atom.
 - exact (template_generic_application_dispatch Γ h (prefix ++ a :: args) h h [] result
     atom_ready (AstUtils.atom_decompose_app h ltac:(now rw head_atom)) continued).
Qed.

Local Lemma recursive_argument_parts {X} (pre : list X) arg suffix :
 nth_error (pre ++ arg :: suffix) #|pre| = Some arg /\
 firstn #|pre| (pre ++ arg :: suffix) = pre /\
 skipn (S #|pre|) (pre ++ arg :: suffix) = suffix.
Proof.
 induction pre as [|x pre ih]; cbn; [auto|]. destruct ih as [selected [first last]].
 repeat split; congruence.
Qed.

Lemma template_generic_fix_argument_prefix Γ ds idx pre arg suffix arg' fn
 (unfolded : template_unfold false ds idx = Some (#|pre|,fn))
 (relevant : template_fix_relevance ds idx = Some Relevant)
 (equal : template_generic_prefix declarations universes Γ arg arg') :
 template_generic_prefix declarations universes Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix)).
Proof.
 intros result execution.
 assert (left_app : Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix) =
   Ast.tApp (Ast.tFix ds idx) (pre ++ arg :: suffix)) by (destruct pre; reflexivity).
 assert (right_app : Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix) =
   Ast.tApp (Ast.tFix ds idx) (pre ++ arg' :: suffix)) by (destruct pre; reflexivity).
 rw left_app. rw right_app in execution.
 assert (atom : template_local_call (request_whnf Γ (Ast.tFix ds idx)) (Some (Ast.tFix ds idx)))
   by (apply template_generic_whnf_leaf; exact I).
 pose proof (continued := template_generic_application_dispatch Γ _ _ _ _ [] _ atom eq_refl execution).
 eapply template_generic_whnf_application with (prefix := []); [exact atom|reflexivity|].
 destruct (recursive_argument_parts pre arg suffix) as [selected [first last]].
 destruct (recursive_argument_parts pre arg' suffix) as [selected' [first' last']].
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]
   in continued |- *.
 rw unfolded selected relevant first last.
 rw unfolded selected' relevant first' last' in continued.
 eapply template_generic_prefix_bind; [exact equal|exact continued].
Qed.

Lemma template_generic_head_equal_fix_argument Γ ds idx pre arg suffix arg' fn
 (unfolded : template_unfold false ds idx = Some (#|pre|,fn))
 (relevant : template_fix_relevance ds idx = Some Relevant) :
 template_generic_head_equal Γ arg arg' ->
 template_generic_head_equal Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix)).
Proof.
 intros [left right]. split; eapply template_generic_fix_argument_prefix; eassumption.
Qed.
End Congruence.

(** The original checker instantiates the same local execution rules. *)
Section Congruence.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Definition template_partial_head_equal Γ t u : Prop :=
 template_partial_prefix declarations universes Γ t u /\
 template_partial_prefix declarations universes Γ u t.

Lemma template_partial_head_equal_value Γ t u value
 (left : graph body (request_whnf Γ t) (Some value))
 (right : graph body (request_whnf Γ u) (Some value)) :
 template_partial_head_equal Γ t u.
Proof. intros; eapply (template_generic_head_equal_value declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_head_equal_progress Γ t u value :
 template_partial_head_equal Γ t u ->
 graph body (request_whnf Γ u) (Some value) ->
 graph body (request_whnf Γ t) (Some value).
Proof. intros; eapply (template_generic_head_equal_progress declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_head_equal_application Γ t u args :
 template_partial_head_equal Γ t u ->
 template_partial_head_equal Γ (Ast.tApp t args) (Ast.tApp u args).
Proof. intros; eapply (template_generic_head_equal_application declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_head_equal_projection Γ pr t u :
 template_partial_head_equal Γ t u ->
 template_partial_head_equal Γ (Ast.tProj pr t) (Ast.tProj pr u).
Proof. intros; eapply (template_generic_head_equal_projection declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_head_equal_case Γ ci p t u brs md id
 (declared : template_inductive declarations ci.(ci_ind) = Some (md,id))
 (relevant : id.(Ast.Env.ind_relevance) = Relevant) :
 template_partial_head_equal Γ t u ->
 template_partial_head_equal Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof. intros; eapply (template_generic_head_equal_case declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

(** Invert a finite application execution at an independently established
    head result. Functionality identifies the head used by its dispatch. *)
Lemma template_partial_application_dispatch Γ f args h head prefix result
 (exposed : graph body (request_whnf Γ f) (Some h))
 (parts : AstUtils.decompose_app h = (head,prefix))
 (execution : graph body (request_whnf Γ (Ast.tApp f args)) result) :
 exec (TemplatePartial.p_application_step Γ head (prefix ++ args)) result.
Proof. intros; eapply (template_generic_application_dispatch declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_flat_application Γ source h prefix args result
 (source_atom : Ast.isApp source = false) (head_atom : Ast.isApp h = false)
 (nonempty : args <> [])
 (source_ready : graph body (request_whnf Γ source) (Some (Ast.mkApps h prefix)))
 (atom_ready : graph body (request_whnf Γ h) (Some h))
 (continued : graph body (request_whnf Γ (Ast.mkApps h (prefix ++ args))) result) :
 graph body (request_whnf Γ (Ast.mkApps source args)) result.
Proof. intros; eapply (template_generic_flat_application declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.


Lemma template_partial_fix_argument_prefix Γ ds idx pre arg suffix arg' fn
 (unfolded : template_unfold false ds idx = Some (#|pre|,fn))
 (relevant : template_fix_relevance ds idx = Some Relevant)
 (equal : template_partial_prefix declarations universes Γ arg arg') :
 template_partial_prefix declarations universes Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix)).
Proof. intros; eapply (template_generic_fix_argument_prefix declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_head_equal_fix_argument Γ ds idx pre arg suffix arg' fn
 (unfolded : template_unfold false ds idx = Some (#|pre|,fn))
 (relevant : template_fix_relevance ds idx = Some Relevant) :
 template_partial_head_equal Γ arg arg' ->
 template_partial_head_equal Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix)).
Proof. intros; eapply (template_generic_head_equal_fix_argument declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.
End Congruence.
