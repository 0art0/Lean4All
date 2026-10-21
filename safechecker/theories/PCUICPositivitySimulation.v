(* Distributed under the terms of the MIT license. *)
(** Substitution preserves the computation used to expose positive types. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICClosed PCUICSigmaCalculus PCUICInstDef PCUICInstConv
  PCUICPositivityReduction PCUICOnFreeVars PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce PCUICPositivityAnnotations.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Lemma positivity_skeleton_up σ k n :
  annotation_skeleton (up k σ n) =
  up k (fun n => annotation_skeleton (σ n)) n.
Proof.
  unfold up. destruct (k <=? n); [|reflexivity].
  rw -!lift0_rename. apply annotation_skeleton_lift.
Qed.

Lemma positivity_inst_skeleton_up σ k t :
  inst (fun n => annotation_skeleton (up k σ n)) t =
  inst (up k (fun n => annotation_skeleton (σ n))) t.
Proof. apply inst_ext. intro n. apply positivity_skeleton_up. Qed.

Lemma annotation_skeleton_inst t σ :
  annotation_skeleton (inst σ t) =
  inst (fun n => annotation_skeleton (σ n)) (annotation_skeleton t).
Proof.
  induction t in σ |- * using term_forall_list_ind; cbn [inst annotation_skeleton];
    autorewrite with map;
    unfold map_def, map_def_su, map_predicate_shift, map_branch_shift, erased_context in *;
    cbn in *; autorewrite with map; solve_all; try easy;
    repeat progress (f_equal; solve_all; rw ?positivity_inst_skeleton_up).
  all: match goal with
  | H : forall ρ, annotation_skeleton (inst ρ ?b) = _ |-
      annotation_skeleton (inst ?ρ ?b) = _ =>
      rw (H ρ); apply positivity_inst_skeleton_up
  end.
Qed.

Lemma same_annotations_inst σ τ t t'
    (values : forall n, same_computational_annotations (σ n) (τ n))
    (same : same_computational_annotations t t') :
  same_computational_annotations (inst σ t) (inst τ t').
Proof.
  unfold same_computational_annotations in *.
  rw !annotation_skeleton_inst same. apply inst_ext. exact values.
Qed.

Lemma positivity_inst_telescope_binder k t σ na :
  telescope_binder k t = Some na ->
  telescope_binder k (inst σ t) = Some na.
Proof.
  induction t in k, σ |- *; cbn; try discriminate.
  - destruct k; cbn; [easy|apply IHt2].
  - apply IHt3.
Qed.

Lemma positivity_inst_fix_relevance ds idx σ rel :
  fix_recursive_relevance ds idx = Some rel ->
  fix_recursive_relevance
    (map (map_def (inst σ) (inst (up #|ds| σ))) ds) idx = Some rel.
Proof.
  unfold fix_recursive_relevance. rw nth_error_map.
  destruct (nth_error ds idx) as [d|]; cbn; [|discriminate].
  destruct (telescope_binder d.(rarg) d.(dtype)) as [na|] eqn:binder;
    cbn; [|discriminate].
  intros <-. now rw (positivity_inst_telescope_binder _ _ σ _ binder).
Qed.

Lemma positivity_inst_iota ind md cd npar p args br σ
    (arguments : #|skipn npar args| = context_assumptions (cstr_branch_context ind md cd))
    (parameters : #|p.(pparams)| = md.(ind_npars))
    (closed : closedn_ctx md.(ind_npars) (cstr_branch_context ind md cd))
    (binders : #|br.(bcontext)| = #|cd.(cstr_args)|) :
  inst σ (positivity_iota_red ind md cd npar p args br) =
  positivity_iota_red ind md cd npar (inst_predicate σ p)
    (map (inst σ) args) (inst_branch σ br).
Proof.
  unfold positivity_iota_red, pre_case_branch_context_gen.
  rw inst_subst0 map_rev map_skipn. f_equal.
  rw List.length_rev arguments.
  rw -(inst_case_context_assumptions p.(pparams) p.(puinst)
    (cstr_branch_context ind md cd)).
  rw inst_expand_lets.
  rw (inst_inst_case_context_wf σ p.(pparams) p.(puinst)
    (cstr_branch_context ind md cd)).
  1: { rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars.
       now rw parameters. }
  f_equal. cbn [inst_branch map_branch_shift].
  unfold inst_case_context. rw subst_context_length subst_instance_length.
  rw cstr_branch_context_length.
  change (inst (⇑^#|cd.(cstr_args)| σ) br.(bbody) =
    inst (up #|br.(bcontext)| σ) br.(bbody)).
  now rw binders up_Upn.
Qed.

Lemma positivity_inst_fix_spine Σ Γ t u σ
    (step : positivity_step Σ Γ t u) :
  fix_spine (inst σ t) = fix_spine t.
Proof.
  induction step; cbn [inst]; try reflexivity.
  - rw inst_mkApps. cbn [inst]. now rw !fix_spine_fix.
  - rw inst_mkApps. cbn [inst]. now rw !fix_spine_fix.
  - now rw !fix_spine_app IHstep.
Qed.

Section Instantiation.
Context {cf : checker_flags} (Σ : global_env_ext).

Theorem positivity_step_inst Γ t u (step : positivity_step Σ Γ t u) :
  forall σ Γ', positivity_step Σ Γ' (inst σ t) (inst σ u).
Proof.
  induction step as [na sA sB A B na' sA' sB' A' B' b a
    |na sB b B t T
    |c decl body u lookup has_body bodyclosed
    |ci k u args p brs br md id cd lookup relevant ctor branch count params closed binders
    |p u pars s ds idx args narg fn unfold
    |p u pars s args u' arg found
    |ds idx args narg fn fixrel unfold constructor
    |ds idx pre a suffix a' narg fn fixrel unfold count step IH
    |na sA sB A B f f' a notfix step IH
    |ci p c c' brs md id lookup relevant step IH
    |p u pars s c c' step IH]; intros σ Γ'.
  - rw inst_app inst_lam inst_subst0. cbn [List.map List.length].
    assert (same : inst (⇑^1 σ) b = inst (⇑ σ) b).
    { apply inst_ext. exact (Upn_1_Up σ). }
    rw same. apply pos_beta.
  - rw inst_letin inst_subst0. cbn [List.map List.length].
    assert (same : inst (⇑^1 σ) t = inst (⇑ σ) t).
    { apply inst_ext. exact (Upn_1_Up σ). }
    rw same. apply pos_zeta.
  - cbn [inst].
    assert (body_closed : closedn 0 (body@[u])).
    { now rw closedn_subst_instance. }
    rw (inst_closed0 σ _ body_closed).
    eapply pos_delta; eassumption.
  - assert (arguments : #|skipn ci.(ci_npar) args| =
        context_assumptions (cstr_branch_context ci.(ci_ind) md cd)).
    { rw List.length_skipn count cstr_branch_context_assumptions. lia. }
    rw (positivity_inst_iota _ _ _ _ _ _ _ σ arguments params closed binders).
    cbn [inst]. eapply pos_iota; try eassumption.
    + now rw nth_error_map branch.
    + now rw length_map.
    + cbn [inst_predicate map_predicate_shift]. now rw length_map.
  - cbn [inst]. rw !inst_mkApps. cbn [inst].
    eapply pos_cofix_proj. exact (inst_unfold_cofix ds idx narg fn σ unfold).
  - cbn [inst]. eapply pos_proj. now rw nth_error_map found.
  - rw !inst_mkApps. cbn [inst]. eapply pos_fix.
    + exact (positivity_inst_fix_relevance ds idx σ _ fixrel).
    + exact (inst_unfold_fix ds idx narg fn σ unfold).
    + rw map_map_compose.
      change (is_constructor narg (map (fun a => inst σ a.(aa_arg)) args) = true).
      rw -map_map_compose. apply is_constructor_inst. exact constructor.
  - rw !inst_mkApps. cbn [inst]. rw !map_app. cbn [List.map].
    destruct a as [na sA sB A B a]. unfold map_annot_shift.
    cbn [aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg] in *.
    eapply pos_fix_arg.
    + exact (positivity_inst_fix_relevance ds idx σ _ fixrel).
    + exact (inst_unfold_fix ds idx narg fn σ unfold).
    + now rw length_map.
    + exact (IH σ Γ').
  - cbn [inst]. apply pos_step_app; [|exact (IH σ Γ')].
    now rw (positivity_inst_fix_spine Σ Γ f f' σ step).
  - cbn [inst]. eapply pos_step_case; [exact lookup|exact relevant|exact (IH σ Γ')].
  - cbn [inst]. apply pos_step_proj. exact (IH σ Γ').
Qed.

Corollary positivity_reduction_inst Γ t u (red : positivity_reduction Σ Γ t u) :
  forall σ Γ', positivity_reduction Σ Γ' (inst σ t) (inst σ u).
Proof.
  induction red as [t|t u v step red IH]; intros σ Γ'.
  - apply pos_red_refl.
  - eapply pos_red_step; [exact (positivity_step_inst Γ t u step σ Γ')|exact (IH σ Γ')].
Qed.
End Instantiation.

Section AnnotationInstantiation.
Context {cf : checker_flags} (Σ : global_env_ext).

(** The images must retain their computational structure. Preserving only
    positivity of each image does not control an image used as a function. *)
Theorem positivity_reduction_instantiation_simulation Γ Γ' t u σ τ t'
    (red : positivity_reduction Σ Γ t u)
    (values : forall n, same_computational_annotations (σ n) (τ n))
    (subjects : same_computational_annotations t t') :
  {u' : term & positivity_reduction Σ Γ' (inst τ t') u' *
    same_computational_annotations (inst σ u) u'}.
Proof.
  exact (skeleton_reduction_simulation Σ Γ Γ' (inst σ t) (inst σ u)
    (positivity_reduction_inst Σ Γ t u red σ Γ) (inst τ t')
    (same_annotations_inst σ τ t t' values subjects)).
Qed.

Theorem positive_argument_instantiation_annotations kn md Γ Γ' t t' σ τ
    (positive : positive_cstr_arg Σ kn md Γ (inst σ t))
    (values : forall n, same_computational_annotations (σ n) (τ n))
    (subjects : same_computational_annotations t t')
    (closed : closedn #|Γ'| (inst τ t')) :
  positive_cstr_arg Σ kn md Γ' (inst τ t').
Proof.
  eapply positive_argument_annotation_transport;
    [exact positive|exact (same_annotations_inst σ τ t t' values subjects)|exact closed].
Qed.

Theorem positive_constructor_instantiation_annotations kn md i Γ Γ' t t' σ τ
    (positive : positive_cstr Σ kn md i Γ (inst σ t))
    (values : forall n, same_computational_annotations (σ n) (τ n))
    (subjects : same_computational_annotations t t')
    (closed : closedn #|Γ'| (inst τ t')) :
  positive_cstr Σ kn md i Γ' (inst τ t').
Proof.
  eapply positive_constructor_annotation_transport;
    [exact positive|exact (same_annotations_inst σ τ t t' values subjects)|exact closed].
Qed.
End AnnotationInstantiation.
