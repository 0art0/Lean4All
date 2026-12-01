(* Distributed under the terms of the MIT license. *)
(** Counted replay of lazy application prefixes. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Environment.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution TemplateConversionDeltaFree
 TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeProgress TemplateConversionHeadStable
 TemplateConversionHeadStableComplete TemplateConversionDeltaFreePrefixWork
 TemplateConversionDeltaFreePrefixWorkEliminations.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
Module TemplateDeltaFreePrefixWorkApplications.
Import ListNotations TemplateDeltaFreeTotality TemplateDeltaFreeProgress TemplateHeadStable
 TemplateDeltaFreePrefixWorkEliminations.
Section Application.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (backend : template_split_backend declarations universes).
Local Abbreviation reference := (@template_split_body declarations universes backend).
Local Abbreviation machine := (@TemplateDeltaFree.step declarations universes backend).
Local Abbreviation head_work := (@TemplateDeltaFreeProgress.head_work declarations universes backend).
Local Abbreviation prefix_calls := (@TemplateDeltaFreePrefixWork.prefix_calls declarations universes backend).
Local Abbreviation prefix_work := (@TemplateDeltaFreePrefixWork.prefix_work declarations universes backend).
Local Abbreviation head_graph Γ source result := (graph machine (request_whnf Γ source) (Some result)).
Local Abbreviation normal_constant := (@TemplateHeadStable.normal_constant declarations universes backend).
Local Abbreviation normal_canonical := (@TemplateHeadStable.normal_canonical declarations universes backend).
Local Abbreviation normal_atom := (@TemplateHeadStable.normal_atom declarations universes backend).
Local Abbreviation base_calls := (@TemplateHeadStable.base_calls declarations universes backend).

Definition dispatch_replay Γ head actual retained budget :=
  actual = retained \/
  (exists remaining, head_work Γ actual retained remaining /\ remaining <= budget) \/
  (exists arguments remaining, actual = Ast.mkApps head arguments /\
    weighted base_calls (TemplatePartial.p_application_step declarations universes Γ head arguments)
      (Some retained) remaining /\ remaining <= budget).

Definition dispatch_prefix Γ head arguments retained budget :=
  exists actual, orec_returns machine
    (TemplatePartial.p_application_step declarations universes Γ head arguments) (Some actual) /\
    @answer_prefix declarations universes retained actual /\
    dispatch_replay Γ head actual retained budget.

Lemma replace_updated_argument {X} (arguments : list X) matched original actual retained :
  nth_error arguments matched = Some original ->
  firstn matched (firstn matched arguments ++ actual :: skipn (S matched) arguments) ++
    retained :: skipn (S matched) (firstn matched arguments ++ actual :: skipn (S matched) arguments) =
  firstn matched arguments ++ retained :: skipn (S matched) arguments.
Proof.
  induction matched in arguments |- *; destruct arguments; cbn; try discriminate.
  - reflexivity.
  - intro selected. f_equal. now apply IHmatched.
Qed.

Lemma skipn_updated_argument {X} (arguments : list X) matched original actual :
  nth_error arguments matched = Some original ->
  skipn (S matched) (firstn matched arguments ++ actual :: skipn (S matched) arguments) =
  skipn (S matched) arguments.
Proof.
  induction matched in arguments |- *; destruct arguments; cbn; try discriminate.
  - reflexivity.
  - intro selected. now apply IHmatched.
Qed.

Lemma opaque_dispatch Γ head arguments : constant_endpoint declarations head ->
  TemplateDeltaFree.application_step declarations universes Γ head arguments =
  TemplatePartial.p_application_step declarations universes Γ head arguments.
Proof.
  destruct head; cbn [constant_endpoint TemplateDeltaFree.application_step]; try reflexivity.
  intros [cb [found opaque]]. now rewrite found,opaque.
Qed.
Lemma dispatch_replay_mono Γ head actual retained first last :
  first <= last -> dispatch_replay Γ head actual retained first ->
  dispatch_replay Γ head actual retained last.
Proof.
  intros bound [same|[[remaining [replay bounded]]|[arguments [remaining [same [replay bounded]]]]]].
  - now left.
  - right;left. exists remaining. split;assumption||lia.
  - right;right. exists arguments,remaining. repeat split;assumption||lia.
Qed.

Ltac terminal_tree := repeat first
 [ apply terminal_head | apply terminal_value
 | apply terminal_condition; intro
 | apply terminal_request; [exact I|intro]
 | progress cbn [TemplatePartial.action_bind TemplatePartial.lift_option
    TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
    TemplatePartial.p_compare_types TemplatePartial.p_singleton_finish orec_bind]
 | match goal with |- terminal_at _ (match ?choice with _=>_ end) => destruct choice end ].

Lemma terminal_dispatch Γ head arguments retained work :
  terminal_at Γ (TemplatePartial.p_application_step declarations universes Γ head arguments) ->
  weighted prefix_calls (TemplatePartial.p_application_step declarations universes Γ head arguments)
    (Some retained) work -> dispatch_prefix Γ head arguments retained work.
Proof.
  intros shape original.
  destruct (terminal_weak_prefix declarations universes backend Γ _ retained work shape original)
    as [actual [computed [related replay]]].
  exists actual. repeat split;try assumption.
  destruct replay as [same|replay]; [now left|right;now left].
Qed.

Lemma fix_dispatch_prefix Γ definitions index arguments retained work :
  weighted prefix_calls (TemplatePartial.p_application_step declarations universes Γ
    (Ast.tFix definitions index) arguments) (Some retained) work ->
  dispatch_prefix Γ (Ast.tFix definitions index) arguments retained work.
Proof.
  intro original.
  destruct (template_unfold false definitions index) as [[matched body]|] eqn:unfolded.
  2: { apply terminal_dispatch; [unfold TemplatePartial.p_application_step;rewrite unfolded;terminal_tree|exact original]. }
  destruct (nth_error arguments matched) as [argument|] eqn:selected.
  2: { apply terminal_dispatch; [unfold TemplatePartial.p_application_step;rewrite unfolded;
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];rewrite selected;terminal_tree|exact original]. }
  destruct (template_fix_relevance definitions index) as [relevance|] eqn:relevant.
  2: { apply terminal_dispatch; [unfold TemplatePartial.p_application_step;rewrite unfolded;
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];rewrite selected,relevant;terminal_tree|exact original]. }
  destruct relevance.
  2: { apply terminal_dispatch; [unfold TemplatePartial.p_application_step;rewrite unfolded;
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];rewrite selected,relevant;terminal_tree|exact original]. }
  unfold TemplatePartial.p_application_step in original. rewrite unfolded in original.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in original.
  rewrite selected,relevant in original.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind] in original.
  depelim original. destruct value as [middle|]; [|now depelim original].
  cbn in original. destruct H as [argument_work [actual [remaining [computed [related [replay bounded]]]]]].
  destruct related as [same|stopped].
  - subst actual. match type of original with weighted _ ?tree _ _ =>
      destruct (terminal_weak_prefix declarations universes backend Γ tree retained continued
        ltac:(terminal_tree) original) as [actual [continued_opaque [related replayed]]]
    end.
    exists actual. split.
    + unfold TemplatePartial.p_application_step. rewrite unfolded.
      cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. rewrite selected,relevant.
      cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
      econstructor; [exact computed|exact continued_opaque].
    + split;[exact related|].
      apply (dispatch_replay_mono Γ (Ast.tFix definitions index) actual retained continued
        (S (called+continued))); [lia|].
      destruct replayed as [same|replayed]; [now left|right;now left].
  - exists (Ast.mkApps (Ast.tFix definitions index)
      (firstn matched arguments ++ actual :: skipn (S matched) arguments)). split.
    + unfold TemplatePartial.p_application_step. rewrite unfolded.
      cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. rewrite selected,relevant.
      cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
      econstructor; [exact computed|]. cbn [orec_bind].
      pose proof (blocked_not_discriminator declarations universes actual stopped) as discriminator.
      unfold is_discriminator in discriminator.
      destruct (AstUtils.decompose_app actual) as [head prefix] eqn:spine.
      cbn in discriminator. destruct head;try discriminate;constructor.
    + split.
      * right. eapply blocked_fix;try eassumption. now apply selected_argument_replace with (original:=argument).
      * right;right. exists (firstn matched arguments ++ actual :: skipn (S matched) arguments),
          (S (remaining+continued)). split;[reflexivity|]. split;[|lia].
        unfold TemplatePartial.p_application_step. rewrite unfolded.
        cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
        rewrite (selected_argument_replace arguments matched argument actual selected),relevant.
        cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
        econstructor;[exact replay|]. cbn [orec_bind].
        rewrite (replace_updated_argument arguments matched argument actual middle selected).
        exact (TemplateDeltaFreePrefixWork.prefix_forget declarations universes backend _ _ _ original).
Qed.

Lemma quotient_dispatch_prefix (opaque : quotient_bodies_opaque declarations)
  Γ name instance cb kind arguments matched retained work
  (found : template_lookup declarations name = Some (Ast.Env.ConstantDecl cb))
  (body_opaque : cb.(Ast.Env.cst_body) = None)
  (tagged : cb.(Ast.Env.cst_quot) = Some kind)
  (registered : template_quot_registered universes name = true)
  (selected_kind : match kind with QuotLift => matched=5 | QuotInd => matched=4 | _=>False end) :
  weighted prefix_calls (TemplatePartial.p_quot_step declarations Γ
    (Ast.tConst name instance) cb instance arguments matched) (Some retained) work ->
  dispatch_prefix Γ (Ast.tConst name instance) arguments retained work.
Proof.
  intro original.
  assert (route : forall args, TemplatePartial.p_application_step declarations universes Γ
    (Ast.tConst name instance) args = TemplatePartial.p_quot_step declarations Γ
      (Ast.tConst name instance) cb instance args matched).
  { intro args. unfold TemplatePartial.p_application_step. rewrite registered,found,tagged.
    destruct kind;cbn in selected_kind;try contradiction;subst matched;reflexivity. }
  unfold dispatch_prefix. rewrite route.
  assert (terminal : terminal_at Γ (TemplatePartial.p_quot_step declarations Γ
      (Ast.tConst name instance) cb instance arguments matched) ->
    exists actual, orec_returns machine (TemplatePartial.p_quot_step declarations Γ
      (Ast.tConst name instance) cb instance arguments matched) (Some actual) /\
      @answer_prefix declarations universes retained actual /\
      dispatch_replay Γ (Ast.tConst name instance) actual retained work).
  { intro shape. destruct (terminal_weak_prefix declarations universes backend Γ _ retained work shape original)
      as [actual [computed [related replayed]]].
    exists actual. repeat split;try assumption.
    destruct replayed as [same|replayed];[now left|right;now left]. }
  destruct (nth_error arguments matched) as [argument|] eqn:selected.
  2: { apply terminal. unfold TemplatePartial.p_quot_step. rewrite selected. terminal_tree. }
  destruct (TemplatePartial.template_quot_relevance cb instance matched) as [relevance|] eqn:relevant.
  2: { apply terminal. unfold TemplatePartial.p_quot_step. rewrite selected,relevant. terminal_tree. }
  destruct relevance.
  2: { apply terminal. unfold TemplatePartial.p_quot_step. rewrite selected,relevant. terminal_tree. }
  unfold TemplatePartial.p_quot_step in original |- *. rewrite selected,relevant in original |- *.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind]
    in original |- *.
  depelim original. destruct value as [middle|];[|now depelim original].
  cbn in original. destruct H as [argument_work [actual [remaining [computed [related [replay bounded]]]]]].
  destruct related as [same|stopped].
  - subst actual. match type of original with weighted _ ?tree _ _ =>
      destruct (terminal_weak_prefix declarations universes backend Γ tree retained continued
        ltac:(terminal_tree) original) as [actual [continued_opaque [related replayed]]]
    end.
    exists actual. split;[econstructor;[exact computed|exact continued_opaque]|].
    split;[exact related|].
    apply (dispatch_replay_mono Γ (Ast.tConst name instance) actual retained continued
      (S (called+continued))); [lia|].
    destruct replayed as [same|replayed];[now left|right;now left].
  - exists (Ast.mkApps (Ast.tConst name instance)
      (firstn matched arguments ++ actual :: skipn (S matched) arguments)). split.
    + econstructor;[exact computed|]. cbn [orec_bind].
      rewrite (blocked_not_quotient_constructor declarations universes opaque actual stopped).
      cbn [TemplatePartial.lift_option]. constructor.
    + split.
      * right. eapply blocked_quotient;try eassumption.
        now apply selected_argument_replace with (original:=argument).
      * right;right. exists (firstn matched arguments ++ actual :: skipn (S matched) arguments),
          (S (remaining+continued)). split;[reflexivity|]. split;[|lia]. rewrite route.
        unfold TemplatePartial.p_quot_step.
        rewrite (selected_argument_replace arguments matched argument actual selected),relevant.
        assert (different : 3 <> matched).
        { destruct kind;cbn in selected_kind;try contradiction;lia. }
        rewrite (replaced_argument_other arguments matched argument actual 3 selected different).
        cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
        econstructor;[exact replay|]. cbn [orec_bind].
        rewrite (replace_updated_argument arguments matched argument actual middle selected),
          (skipn_updated_argument arguments matched argument actual selected).
        exact (TemplateDeltaFreePrefixWork.prefix_forget declarations universes backend _ _ _ original).
Qed.

Lemma application_dispatch_prefix (opaque : quotient_bodies_opaque declarations)
  Γ head arguments retained work :
  constant_endpoint declarations head ->
  weighted prefix_calls (TemplatePartial.p_application_step declarations universes Γ head arguments)
    (Some retained) work -> dispatch_prefix Γ head arguments retained work.
Proof.
  intros endpoint original.
  destruct head as [index|name|ev evargs|universe|term type|binder domain body|
    binder domain body|binder value type body|function prefix|name instance|ind instance|
    ind ctor instance|info predicate subject branches|projection subject|
    definitions index|definitions index|primitive|hint|code left right|code left right|native_ind native_value| ].
  all: try solve [eapply terminal_dispatch; [unfold TemplatePartial.p_application_step;terminal_tree|exact original]].
  - cbn [constant_endpoint] in endpoint. destruct endpoint as [cb [found body_opaque]].
    destruct (template_quot_registered universes name) eqn:registered.
    2: { eapply terminal_dispatch;[unfold TemplatePartial.p_application_step;rewrite registered;terminal_tree|exact original]. }
    destruct cb.(Ast.Env.cst_quot) as [kind|] eqn:tagged.
    2: { eapply terminal_dispatch;[unfold TemplatePartial.p_application_step;rewrite registered,found,tagged;terminal_tree|exact original]. }
    destruct kind.
    + eapply terminal_dispatch;[unfold TemplatePartial.p_application_step;rewrite registered,found,tagged;terminal_tree|exact original].
    + eapply terminal_dispatch;[unfold TemplatePartial.p_application_step;rewrite registered,found,tagged;terminal_tree|exact original].
    + eapply (quotient_dispatch_prefix opaque Γ name instance cb QuotLift arguments 5 retained work);
        try eassumption;[reflexivity|].
      unfold TemplatePartial.p_application_step in original. now rewrite registered,found,tagged in original.
    + eapply (quotient_dispatch_prefix opaque Γ name instance cb QuotInd arguments 4 retained work);
        try eassumption;[reflexivity|].
      unfold TemplatePartial.p_application_step in original. now rewrite registered,found,tagged in original.
  - exact (fix_dispatch_prefix Γ definitions index arguments retained work original).
Qed.

Lemma reference_application Γ function middle head prefix arguments retained first continued :
  head_work Γ function middle first -> AstUtils.decompose_app middle=(head,prefix) ->
  weighted (TemplateHeadStable.base_calls declarations universes backend)
    (TemplatePartial.p_application_step declarations universes Γ head (prefix++arguments))
    (Some retained) continued ->
  head_work Γ (Ast.tApp function arguments) retained (S (first+continued)).
Proof.
  intros called spine continuation.
  apply TemplateHeadStable.base_weighted_head.
  cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
  econstructor;[exact called|]. cbn [orec_bind]. now rewrite spine.
Qed.

Lemma application_prefix (opaque : quotient_bodies_opaque declarations)
  Γ function arguments retained work :
  weighted prefix_calls
    (TemplatePartial.whnf_step declarations universes Γ (Ast.tApp function arguments))
    (Some retained) work -> prefix_work Γ (Ast.tApp function arguments) retained work.
Proof.
  intro root_execution.
  pose proof (TemplateDeltaFreePrefixWork.prefix_head_original declarations universes backend
    Γ (Ast.tApp function arguments) retained work root_execution) as whole.
  pose proof root_execution as original.
  cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in original.
  depelim original. destruct value as [middle|];[|now depelim original]. cbn in original.
  destruct H as [function_work [actual [remaining [computed [related [replay bounded]]]]]].
  destruct (AstUtils.decompose_app middle) as [head prefix] eqn:spine.
  destruct related as [same|stopped].
  - subst actual.
    pose proof (TemplateHeadStableComplete.retained_head_normal declarations universes backend
      Γ function middle called function_work) as normalized.
    pose proof (normal_constant _ _ _ normalized) as endpoint.
    pose proof (constant_endpoint_decompose declarations middle head prefix endpoint spine) as head_endpoint.
    destruct (application_dispatch_prefix opaque Γ head (prefix++arguments) retained continued
      head_endpoint original) as [actual [continued_opaque [related replayed]]].
    assert (actual_computed : head_graph Γ (Ast.tApp function arguments) actual).
    { apply opaque_application_graph with (reduced:=middle);[exact computed|]. rewrite spine.
      rewrite (opaque_dispatch Γ head (prefix++arguments) head_endpoint). exact continued_opaque. }
    destruct replayed as [same|[[fresh [fresh_replay fresh_bound]]|[updated [fresh [same [fresh_replay fresh_bound]]]]]].
    + subst actual. exact (TemplateDeltaFreePrefixWork.prefix_same declarations universes backend
        Γ (Ast.tApp function arguments) retained (S (called+continued)) whole actual_computed).
    + exists actual,fresh. repeat split;try assumption;lia.
    + pose proof (normal_canonical _ _ _ normalized) as canonical.
      destruct (normal_atom _ _ _ normalized) as [atom_work [atom_fixed atom_bound]].
      rewrite spine in canonical,atom_fixed. cbn in canonical,atom_fixed.
      assert (source_work : head_work Γ (Ast.tApp head updated) retained (S (atom_work+fresh))).
      { eapply reference_application;[exact atom_fixed|exact (atomic_decompose head canonical)|].
        cbn [List.app]. exact fresh_replay. }
      destruct (TemplateHeadStableComplete.retained_application_flatten declarations universes backend
        Γ head updated retained (S (atom_work+fresh)) source_work) as [last [last_work last_bound]].
      subst actual. exists (Ast.mkApps head updated),last. repeat split;try assumption;lia.
  - assert (actual_computed : head_graph Γ (Ast.tApp function arguments) (Ast.mkApps actual arguments)).
    { exact (opaque_blocked_application declarations universes backend opaque Γ function arguments actual computed stopped). }
    assert (source_work : head_work Γ (Ast.tApp actual arguments) retained (S (remaining+continued))).
    { eapply reference_application;[exact replay|exact spine|].
      exact (TemplateDeltaFreePrefixWork.prefix_forget declarations universes backend _ _ _ original). }
    destruct (TemplateHeadStableComplete.retained_application_flatten declarations universes backend
      Γ actual arguments retained (S (remaining+continued)) source_work) as [last [last_work last_bound]].
    exists (Ast.mkApps actual arguments),last. repeat split;try assumption.
    + right. now apply blocked_append.
    + lia.
Qed.

End Application.
End TemplateDeltaFreePrefixWorkApplications.
