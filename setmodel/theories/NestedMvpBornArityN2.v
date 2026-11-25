(** * Run 125 (L2a): the arity check of an emitted copy body

    The arity of a copy body of the emitted block ([mvp_copy_body_bixk_n2])
    is typed from the per-entry facts of the final acceptance: the n15
    argument check of the key (only its capture telescope is used, through
    the parameter-free twin of the key, [copy_caps_wf_gen] and
    [copy_cap_typed] depending on the capture list only), the index facts
    of the container, and the born capture sort [mvp_cap_sort_u]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section ArityN2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Notation D := Σ0.(declarations).
Context {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0)
  (onI : on_inductive (lift_typing typing) Σ kn md) (hpa : forallb is_assumption md.(ind_params)).
Context (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (k : mvp_key) (cmd : mutual_inductive_body) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (kc : list nested_binder) (mt0 : mutual_inductive_body)
  (hargs15 : mvp_args_capb_n15 ue D kn target md mt0 kc k cmd = true).

Let cmd' : mutual_inductive_body :=
  {| ind_finite := cmd.(ind_finite); ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := cmd.(ind_bodies); ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}.
Let k' : mvp_key := (k.1, []).

Lemma copy_n2_twin_args : mvp_args_capb_mt ue D target md mt0 kc k' cmd' = true.
Proof.
  rewrite /mvp_args_capb_mt /mvp_args_r11_capb_mt /=. by rewrite (mvp_args_capb_n15_telescope _ _ _ _ _ _ _ _ _ hargs15).
Qed.

Lemma copy_cap_typed_n15 nb : In nb kc ->
  (Σ ;;; [] |- nb.(nb_type) : tSort nb.(nb_sort)) × (closedn 0 nb.(nb_type)) ×
  (relevance_of_sort nb.(nb_sort) = nb.(nb_name).(binder_relevance)).
Proof. exact (copy_cap_typed Σ0 target md (hup := hup) ue hue k' cmd' kc mt0 copy_n2_twin_args nb). Qed.

Lemma copy_cap_sort_u_wf_n15 s : wf_sort Σ s -> wf_sort Σ (mvp_cap_sort_u kc k.1.2 cmd s).
Proof.
  intros hs. rewrite /mvp_cap_sort_u. destruct mvp_cap_sorts_okb_u; [exact hs|].
  destruct s as [| |u]; try exact hs. apply mvp_sort_lift_wf; [exact hs|].
  apply Forall_forall. intros nb hin.
  exact (typing_wf_sort (Σ := Σ) wfΣ0 (fst (copy_cap_typed_n15 nb hin))).
Qed.

Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.

Lemma copy_arity_wf_n15 b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  wf_local Σ (nested_binders_context (mvp_params md ++ kc ++ mvp_copy_indices k bc)).
Proof.
  intros hb hc.
  set Γc := nested_binders_context kc.
  have e : nested_binders_context (mvp_params md ++ kc ++ mvp_copy_indices k bc) =
    (nested_binders_context (mvp_params md) ,,, Γc) ,,, nested_binders_context (mvp_copy_indices k bc).
  { by rewrite /Γc /nested_binders_context /app_context !map_app !List.rev_app_distr app_assoc. }
  rewrite e (fst (copy_indices_wf Σ0 kn md (hup := hup) wfΣ0 onI ue hue k cmd hcm hcons (hcvx := hcvx) b0 bc hb hc))
    (mvp_params_context md hpa).
  destruct (copy_indices_facts Σ0 md (hup := hup) wfΣ0 ue hue k cmd hcm hcons (hcvx := hcvx) b0 bc hb hc) as (hcl & _ & hwi).
  have hwp : wf_local Σ (md.(ind_params) ,,, Γc).
  { apply (copy_caps_wf_gen Σ0 target md (hup := hup) ue hue k' cmd' kc mt0 copy_n2_twin_args Σ);
      [|exact (mvp_params_wf Σ0 kn md onI)].
    intros Γ B s ht hca hw.
    have h2 : Σ ;;; [] ,,, [] |- B : tSort s by exact ht.
    have hw' : wf_local Σ ([] ,,, Γ) by rewrite app_context_nil_l; exact hw.
    have h3 := weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ0) hw' h2.
    rewrite (lift_closed _ _ _ hca) /= !app_context_nil_l in h3. exact h3. }
  have h : wf_local Σ ([] ,,, (md.(ind_params) ,,, Γc) ,,, lift_context #|md.(ind_params) ,,, Γc| 0 (mvp_key_indices k bc)).
  { apply (weakening_wf_local (Σ := Σ) (wfΣ := wfΣ0)); [rewrite app_context_nil_l; exact hwi|rewrite app_context_nil_l; exact hwp]. }
  rewrite app_context_nil_l closed_ctx_lift in h; [exact hcl|exact h].
Qed.

(** The arity check of an emitted copy body. *)
Theorem mvp_copy_arity_check_n2 {ft : mvp_ftab} {ft2 : mvp_ftab2} (sb : bool) ik keys T
  (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0) mt o r b0 bc :
  nth_error cmd.(ind_bodies) b0 = Some bc -> mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  nested_arity_check Σ target mt o (mvp_params md) r
    (mvp_copy_body_bixk_n2 sb D target md ik keys T k.1.1 cmd k kc bc).
Proof.
  intros hb hc.
  have ob := Alli_nth_error _ _ _ _ _ _ (onInductives (@copy_onI cf gc _ pst gcc Σ0 wfΣ0 k cmd hcm)) hb.
  split.
  - apply (nested_declaration_arity_typed Σ wfp).
    + cbn. exact (copy_arity_wf_n15 b0 bc hb hc).
    + exact (copy_cap_sort_u_wf_n15 _ (copy_body_sort_wf Σ0 md wfΣ0 k cmd hcm hcons b0 bc hb)).
  - have hr' := ind_relevance_compat ob. cbn [mvp_copy_body_bixk_n2 nbv_sort nbv_relevance].
    rewrite mvp_cap_sort_u_relevance.
    move: hr'. now destruct (ind_sort bc).
Qed.
End ArityN2.
