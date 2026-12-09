(* Distributed under the terms of the MIT license. *)
(** * Run 135 (A5): positivity of the regrouped block

    The production positivity criterion ([comparison_positivity_criterion])
    reads the declared block [md] only through the bodies it names
    ([mdecl_at_i], with the number of arguments [ind_realargs] of the body,
    computed from [ind_type]) and its abstract instance.  So a derivation
    for [md] is one for any [md'] with the same abstract instance whose
    bodies, at the same positions, have the same [ind_realargs]
    ([cpa_transfer], [cpc_transfer], [cpcons_transfer]).  The regrouped block
    [mvp_np_md md] is such a block ([mvp_np_positive]). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.SetModel Require Import NestedMvpNonUniform.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section Transfer.
Context {cf : checker_flags} {gc : GuardChecker}.
Context {pred : PositivityReduction} (pr : global_env_ext -> context -> term -> term -> term -> Type) (Σ : global_env_ext) (kn : kername) (md md' : mutual_inductive_body).
Context (hinst : abstract_ind_instance md' = abstract_ind_instance md)
  (hbody : forall body ind, mdecl_at_i kn md body ind ->
     ∑ body', mdecl_at_i kn md' body' ind × ind_realargs body' = ind_realargs body).

Fixpoint cpa_transfer heads Γ t (h : comparison_positive_argument pr Σ kn md heads Γ t) {struct h} :
  comparison_positive_argument pr Σ kn md' heads Γ t
with cpc_transfer heads Γ marker u t (h : comparison_positive_container pr Σ kn md heads Γ marker u t) {struct h} :
  comparison_positive_container pr Σ kn md' heads Γ marker u t.
Proof.
  - destruct h.
    + now eapply cpa_closed.
    + match goal with hm0 : mdecl_at_i _ _ _ _ |- _ => destruct (hbody _ _ hm0) as [body' [hm hr]] end.
      rw -hinst. eapply cpa_recursive; [|eassumption|exact hm]. now rw hr.
    + eapply cpa_product; [eassumption|exact (cpa_transfer _ _ _ h)].
    + eapply cpa_let; exact (cpa_transfer _ _ _ h).
    + eapply cpa_reduction; [eassumption|exact (cpa_transfer _ _ _ h)].
    + eapply cpa_head; eassumption.
    + eapply cpa_nested; try eassumption.
      intros marker h1 h2 h3 h4 h5 h6.
      match goal with a0 : forall marker, _ |- _ => specialize (a0 marker h1 h2 h3 h4 h5 h6); rename a0 into A0 end.
      clear -A0 cpc_transfer.
      induction A0 as [|cd l [ab [hab hc]] rest IH].
      * exact All_nil.
      * exact (All_cons (ab; (hab, cpc_transfer _ _ _ _ _ hc)) IH).
    + eapply cpa_up; exact (cpa_transfer _ _ _ h).
    + eapply cpa_upA; exact (cpa_transfer _ _ _ h).
  - destruct h.
    + now eapply cpc_conclusion.
    + eapply cpc_product; [apply cpa_transfer; eassumption|exact (cpc_transfer _ _ _ _ _ h)].
    + eapply cpc_let; exact (cpc_transfer _ _ _ _ _ h).
    + eapply cpc_reduction; [eassumption|exact (cpc_transfer _ _ _ _ _ h)].
Defined.

Lemma cpcons_transfer i Γ t :
  comparison_positive_constructor pr Σ kn md i Γ t -> comparison_positive_constructor pr Σ kn md' i Γ t.
Proof.
  induction 1.
  - rw -hinst. now eapply cpc_outer_conclusion.
  - eapply cpc_outer_product; [apply cpa_transfer; eassumption|exact IHX].
  - eapply cpc_outer_let; exact IHX.
Qed.
End Transfer.

(** The regrouped block. *)
Lemma mvp_np_mdecl_at_i kn md body ind :
  mdecl_at_i kn md body ind ->
  ∑ body', mdecl_at_i kn (mvp_np_md md) body' ind × ind_realargs body' = ind_realargs body.
Proof.
  intros [hk hn]. destruct (mvp_np_okb md) eqn:hok.
  - exists (mvp_np_body (mvp_np_gs md) body). split; [split; [exact hk|]|].
    + rw (mvp_np_md_bodies md hok) nth_error_map hn. reflexivity.
    + rw /ind_realargs mvp_np_body_type. reflexivity.
  - rw (mvp_np_md_id md hok). exists body. split; [split; assumption|reflexivity].
Defined.

Lemma mvp_np_abstract_inst md : abstract_ind_instance (mvp_np_md md) = abstract_ind_instance md.
Proof. rw /abstract_ind_instance mvp_np_md_universes. reflexivity. Qed.

Theorem mvp_np_positive {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) kn md :
  positive_inductive (PositivityCriterion := pcuic_positivity_criterion) Σ kn md ->
  positive_inductive (PositivityCriterion := pcuic_positivity_criterion) Σ kn (mvp_np_md md).
Proof.
  intro positive.
  destruct (mvp_np_okb md) eqn:regrouped; [|now rw (mvp_np_md_id md regrouped)].
  change (positive_mutual_inductive_body
    (fun i cd => comparison_positive_constructor (convSpec0 typing) Σ kn
      (mvp_np_md md) i [] cd.(cstr_type)) (mvp_np_md md)).
  unfold positive_mutual_inductive_body, positive_inductive_body.
  rewrite (mvp_np_md_bodies md regrouped).
  change (Alli (fun i b => All (fun cd =>
    comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type))
    b.(ind_ctors)) 0 md.(ind_bodies)) in positive.
  induction positive as [|i body bodies accepted rest ih]; constructor; [|exact ih].
  cbn [mvp_np_body ind_ctors]. apply All_map.
  eapply All_impl; [exact accepted|]. intros ctor proof.
  rewrite mvp_np_ctor_type.
  exact (cpcons_transfer (convSpec0 typing) Σ kn md (mvp_np_md md) (mvp_np_abstract_inst md)
    (mvp_np_mdecl_at_i kn md) i [] _ proof).
Qed.

(* ---- run 211: merged from NestedMvpNpOnInd.v ---- *)
(** * Run 135 (A5): the regrouped block is a well-formed inductive

    [np_on_inductive_chk]: for [md' := mvp_np_md md] with [mvp_np_okbw md],
    [on_inductive Σ kn md'] follows from [on_inductive Σ kn md], the
    re-check [mvp_np_checkb2] (run 132, proved sound), a decidable
    universe-well-formedness check on the regrouped constructors
    ([mvp_np_wfub]), the variance being [None], the absence of
    projections, and the sort condition [check_ind_sorts] of each regrouped
    body ([hsorts]: new, the moved parameters become constructor fields).
    Positivity comes from the source (NestedMvpNpPositivity). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICGuardSpecification
  PCUICWfUniverses PCUICUnivSubstitutionConv PCUICAbstractUniverseIdentity PCUICTelescopeType
  PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import ModelPCUICLemmas SupportedNestedSpec NestedMvpInfer NestedMvpCompile NestedMvpTarget NestedStagedTyping NestedMvpArgSOpen NestedMvpNonUniform NestedMvpNpOnCtor NestedMvpNonUniformCheck2 NestedMvpNonUniformCheck2Sound.
Import MetaRocq.SetModel.Nested.NestedMvpNpOnCtor.NestedMvpNonUniformTyping.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** The universes read by the re-check are well formed (decidable). *)
Definition mvp_np_wfub {cf : checker_flags} (Σ : global_env_ext) (m : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c =>
    forallb (mvp_np_wfud Σ) c.(cstr_args) &&
    forallb (mvp_np_wfud Σ) (lift_context #|c.(cstr_args)| 0 b.(ind_indices)) &&
    forallb (wf_universes Σ) c.(cstr_indices)) b.(ind_ctors)) m.(ind_bodies).

(** The positivity transfer to the regrouped block, as a class over the
    criterion: [pcuic_positivity_criterion] by [mvp_np_positive], and any
    criterion that accepts everything. *)
Class MvpNpPos {cf : checker_flags} {gc : GuardChecker} (pc : PositivityCriterion) :=
  mvp_np_pos : forall Σ kn md, @positive_inductive pc Σ kn md ->
    @positive_inductive pc Σ kn (mvp_np_md md).
#[export] Instance mvp_np_pos_pcuic {cf : checker_flags} {gc : GuardChecker} : MvpNpPos pcuic_positivity_criterion :=
  mvp_np_positive.

Section OnInd.
Context {orc : mvp_orc} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {hnpos : MvpNpPos pc} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn : kername) (md : mutual_inductive_body) (hok : mvp_np_okbw md = true).
Let Σ : global_env_ext := (Σ0, md.(ind_universes)).
Let md' := mvp_np_md md.
Let gs := mvp_np_gs md.
Let Σa := arities_env Σ kn md'.
Context {hup : mvp_up_sound (global_constraints Σ0)}
  (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn Σ0.(declarations))
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hvar : md.(ind_variance) = None)
  (hchk : mvp_np_checkb2 Σ0.(declarations) kn md)
  (hwu : mvp_np_wfub Σa md')
  (hprojs : forall b, In b md.(ind_bodies) -> b.(ind_projs) = [])
  (hsorts : forall i b, nth_error md.(ind_bodies) i = Some b -> on_ind_body (lift_typing typing) Σ kn md i b ->
     check_ind_sorts Σ b.(ind_kelim) (mvp_np_body gs b).(ind_ctors)
       (map (fun c => mvp_np_sorts (mvp_np_ctor gs c).(cstr_args)) b.(ind_ctors)) md.(ind_finite) b.(ind_sort)).

Lemma np_wk : wf_ext_wk Σ.
Proof.
  split; [exact wfΣ0|]. cbn. move: hud. case: (ind_universes md) => [|ctx] h.
  - intros x hx. cbn in hx. now apply UnivConstraintSet.empty_spec in hx.
  - exact (on_udecl_on_udecl_prop Σ0 ctx h).
Qed.

Lemma np_wf_a : wf Σa.1.
Proof.
  move: wfΣ0 fkn hud onI. rw /Σa /Σ /md'. clear.
  destruct Σ0 as [u d r]. intros [hu hd] fkn' hud' onI'.
  exact (mvp_np_wf_arities_env (unbox hu) hd fkn' hud' onI').
Qed.

Lemma np_wka : wf_ext_wk Σa.
Proof. split; [exact np_wf_a|]. exact np_wk.2. Qed.

Lemma np_wf_params : wf_local Σa md'.(ind_params).
Proof.
  have h := weaken_wf_local Σ Σa.1 _ wfΣ0 (nested_arities_extends Σ kn md') np_wf_a (onParams onI).
  have h' := h gcc. move: h'. rw /md' (mvp_np_md_params_w md hok).
  rw -(mvp_np_params_split md) => h'.
  exact (All_local_env_app_inv h').1.
Qed.

Lemma np_indices_wf i b : nth_error md.(ind_bodies) i = Some b -> wf_local Σ (md.(ind_params) ,,, b.(ind_indices)).
Proof.
  intros hb. pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives onI) hb) as ob.
  destruct (onArity ob) as [_ [s' [ht _]]]. rw (ind_arity_eq ob) in ht.
  have [T1 h1] := PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σ) (wfΣ := wfΣ0) _ [] _ _ _ ht.
  have h2 := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (Σ := Σ) (wfΣ := wfΣ0) _ _ _ _ _ h1.
  by rw app_context_nil_l in h2.
Qed.

Lemma np_body_sort_wf i b : nth_error md.(ind_bodies) i = Some b -> wf_sort Σ b.(ind_sort).
Proof.
  intros hb. pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives onI) hb) as ob.
  destruct (onArity ob) as [_ [s' [ht _]]].
  have hu : is_true (wf_universes Σ (ind_type b)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ0 ht))).
  rw (ind_arity_eq ob) in hu. destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu)) as [_ hu'].
  clear hu. rename hu' into hu.
  have [_ hu'] := andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu). cbn in hu'.
  now apply/wf_sort_reflect.
Qed.

Lemma np_chk b c : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  sorts_local_ctx (lift_typing typing) Σa md'.(ind_params) (mvp_np_ctor gs c).(cstr_args)
    (mvp_np_sorts (mvp_np_ctor gs c).(cstr_args)) ×
  ctx_inst (fun Γ t T => lift_typing typing Σa Γ (TermTyp t T)) (md'.(ind_params) ,,, (mvp_np_ctor gs c).(cstr_args))
    (mvp_np_ctor gs c).(cstr_indices)
    (List.rev (lift_context #|(mvp_np_ctor gs c).(cstr_args)| 0 (mvp_np_body gs b).(ind_indices))).
Proof.
  intros hb hc.
  have hb' : In (mvp_np_body gs b) md'.(ind_bodies) by rw /md' (mvp_np_md_bodies_w md hok); exact (in_map _ _ _ hb).
  have hc' : In (mvp_np_ctor gs c) (mvp_np_body gs b).(ind_ctors) by exact (in_map _ _ _ hc).
  have hw := proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) hwu _ hb') _ hc'.
  destruct (andb_prop _ _ hw) as [hw12 hw3]. destruct (andb_prop _ _ hw12) as [hw1 hw2].
  exact (mvp_np_checkb2_sound Σa np_wf_a (hup := hup) Σ0.(declarations) kn md eq_refl hchk _ _ hb' hc'
    np_wf_params hw1 hw2 hw3).
Qed.

Theorem np_on_inductive_chk : on_inductive (lift_typing typing) Σ kn md'.
Proof.
  apply (np_on_inductive Σ0 kn md hok np_wk np_wka onI hvar
    (fun c => mvp_np_sorts (mvp_np_ctor gs c).(cstr_args)) np_wf_params np_indices_wf np_body_sort_wf).
  - intros b c hb hc. exact (np_chk b c hb hc).1.
  - intros b c hb hc. exact (np_chk b c hb hc).2.
  - exact (mvp_np_pos Σ kn md).
  - exact hprojs.
  - exact hsorts.
Qed.
End OnInd.
