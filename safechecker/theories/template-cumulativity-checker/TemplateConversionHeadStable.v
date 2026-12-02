(* Distributed under the terms of the MIT license. *)
(** Quantitative repeatability of retained weak-head results. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.Common Require Import BasicAst Environment.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution
  TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeProgress.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeWork.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.

Module TemplateHeadStable.
Import TemplateDeltaFreeTotality TemplateDeltaFreeProgress.

Section Stability.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison)
  (backend : TemplateDeltaFreeWork.head_backend declarations universes).
Local Abbreviation reference := (@TemplateDeltaFreeWork.head_backend_step declarations universes backend).
Local Abbreviation head_work := (@TemplateDeltaFreeProgress.head_work declarations universes backend).

Definition constructor_head (subject : Ast.term) :=
  match subject with Ast.tConstruct _ _ _ => true | _ => false end.

Lemma constructor_head_match {X : Type} (subject : Ast.term) (yes no : X) :
  (match subject with Ast.tConstruct _ _ _ => yes | _ => no end) =
  (if constructor_head subject then yes else no).
Proof. destruct subject; reflexivity. Qed.

Definition not_application (subject : Ast.term) :=
  match subject with Ast.tApp _ _ => False | _ => True end.

Record normal Γ (subject : Ast.term) budget : Prop := {
  normal_constant : constant_endpoint declarations subject;
  normal_canonical : not_application (AstUtils.decompose_app subject).1;
  normal_reconstruct : Ast.mkApps (AstUtils.decompose_app subject).1
    (AstUtils.decompose_app subject).2 = subject;
  normal_self : exists work, head_work Γ subject subject work /\ work <= budget;
  normal_atom : exists work,
    head_work Γ (AstUtils.decompose_app subject).1 (AstUtils.decompose_app subject).1 work /\
    work <= budget
}.

Lemma normal_mono Γ subject first last :
  first <= last -> normal Γ subject first -> normal Γ subject last.
Proof.
  intros bound [opaque canonical reconstruct [whole [self whole_bound]] [atom [fixed atom_bound]]].
  constructor; try assumption.
  - exists whole. split; [exact self|lia].
  - exists atom. split; [exact fixed|lia].
Qed.

Lemma normal_atomic_self Γ subject work :
  not_application subject -> head_work Γ subject subject work -> normal Γ subject work.
Proof.
  intros canonical execution.
  assert (opaque : constant_endpoint declarations subject).
  { exact (retained_endpoint_constant_opaque declarations universes backend _ _
      (execution_work_graph reference _ _ _ _ execution)). }
  destruct subject; cbn [not_application] in canonical; try contradiction;
    constructor; cbn [AstUtils.decompose_app]; try assumption; try reflexivity;
    exists work; now split.
Qed.

Definition stable_split (query : template_split_request)
  (answer : template_split_response query) work : Prop :=
  execution_work reference (reference query) answer work /\
  match query as q return template_split_response q -> Prop with
  | split_local (request_whnf Γ subject) => fun value =>
      match value with Some result => normal Γ result work | None => True end
  | _ => fun _ => True
  end answer.

Definition stable_calls (query : template_request) : template_response query -> nat -> Prop :=
  match query as q return template_response q -> nat -> Prop with
  | request_compare Γ A s t u => stable_split (split_compare Γ A s Γ A s t u)
  | request_neutral Γ t u => stable_split (split_neutral Γ Γ t u)
  | request_whnf Γ t => stable_split (split_local (request_whnf Γ t))
  | request_infer Γ t => stable_split (split_local (request_infer Γ t))
  | request_sort Γ t => stable_split (split_local (request_sort Γ t))
  end.

Inductive terminal Γ budget result : orec template_request template_response (option Ast.term) -> Prop :=
| terminal_return value : (value = Some result -> normal Γ result budget) ->
    terminal Γ budget result (o_ret value)
| terminal_guard (condition : hProp) next :
    (forall ready : condition, terminal Γ budget result (next ready)) ->
    terminal Γ budget result (o_grd condition next)
| terminal_request query next :
    (forall value, terminal Γ budget result (next value)) ->
    terminal Γ budget result (o_rec query next)
| terminal_head subject : terminal Γ budget result (TemplatePartial.call_whnf Γ subject).

Lemma terminal_sound Γ budget result tree work :
  terminal Γ budget result tree ->
  weighted stable_calls tree (Some result) work -> work <= budget -> normal Γ result budget.
Proof.
  intro shape. induction shape as [value returned|condition next shapes ih|query next shapes ih|subject] in work |- *;
    intros execution bound.
  - depelim execution. now apply returned.
  - depelim execution. eapply ih; [exact execution|lia].
  - depelim execution. eapply ih; [exact execution|lia].
  - destruct (weighted_request stable_calls (request_whnf Γ subject) (Some result) work execution)
      as [called [[original normalized] cost]].
    eapply (normal_mono Γ result called budget); [lia|exact normalized].
Qed.

Definition base_split query answer work := execution_work reference (reference query) answer work.
Definition base_calls (query : template_request) : template_response query -> nat -> Prop :=
  match query as q return template_response q -> nat -> Prop with
  | request_compare Γ A s t u => base_split (split_compare Γ A s Γ A s t u)
  | request_neutral Γ t u => base_split (split_neutral Γ Γ t u)
  | q => base_split (split_local q)
  end.

Lemma forget_stable {X} (tree : orec template_request template_response X) result work :
  weighted stable_calls tree result work -> weighted base_calls tree result work.
Proof.
  intro execution. induction execution.
  - constructor.
  - econstructor; exact IHexecution.
  - econstructor; [destruct query; exact (proj1 H)|exact IHexecution].
Qed.

Lemma base_weighted_execution q
  (tree : orec template_split_request template_split_response (template_split_response q)) result work :
  weighted base_split tree result work -> execution_work reference tree result work.
Proof. intro execution. induction execution; econstructor; eassumption. Qed.

Lemma base_import_weighted {X} (tree : orec template_request template_response X) result work :
  weighted base_calls tree result work -> weighted base_split (template_split_import tree) result work.
Proof.
  intro execution. induction execution; cbn [template_split_import].
  - constructor.
  - econstructor; exact IHexecution.
  - destruct query; econstructor; eassumption.
Qed.

Lemma base_weighted_head Γ source result work :
  weighted base_calls (TemplatePartial.whnf_step declarations universes Γ source) (Some result) work ->
  head_work Γ source result work.
Proof.
  intro execution. unfold TemplateDeltaFreeProgress.head_work.
  rewrite TemplateDeltaFreeWork.head_backend_whnf.
  apply base_weighted_execution. now apply base_import_weighted.
Qed.

Inductive stopping Γ (default : Ast.term) :
  orec template_request template_response (option Ast.term) -> Prop :=
| stopping_return value : (value = None \/ value = Some default) -> stopping Γ default (o_ret value)
| stopping_guard (condition : hProp) next :
    (forall ready : condition, stopping Γ default (next ready)) -> stopping Γ default (o_grd condition next)
| stopping_request query next :
    (forall value, stopping Γ default (next value)) -> stopping Γ default (o_rec query next)
| stopping_head subject : stopping Γ default (TemplatePartial.call_whnf Γ subject).

Lemma stopping_sound Γ default tree result work :
  stopping Γ default tree -> weighted stable_calls tree (Some result) work ->
  result = default \/ normal Γ result work.
Proof.
  intro shape. induction shape as [value returned|condition next shapes ih|query next shapes ih|subject]
    in work |- *; intro execution.
  - depelim execution. destruct returned as [impossible|same]; [discriminate|].
    left. now injection same.
  - depelim execution. destruct (ih ready _ execution) as [same|normalized]; [now left|right].
    eapply normal_mono; [|exact normalized]. lia.
  - depelim execution. destruct (ih value _ execution) as [same|normalized]; [now left|right].
    eapply normal_mono; [|exact normalized]. lia.
  - destruct (weighted_request stable_calls (request_whnf Γ subject) (Some result) work execution)
      as [called [[original normalized] cost]]. right.
    eapply normal_mono; [|exact normalized]. lia.
Qed.

Definition dispatch_result Γ head result work : Prop :=
  normal Γ result work \/ exists arguments repeat_work,
    result = Ast.mkApps head arguments /\
    weighted base_calls (TemplatePartial.p_application_step declarations universes Γ head arguments)
      (Some result) repeat_work /\ repeat_work <= work.

Lemma stopping_dispatch Γ head arguments result work :
  stopping Γ (Ast.mkApps head arguments)
    (TemplatePartial.p_application_step declarations universes Γ head arguments) ->
  weighted stable_calls (TemplatePartial.p_application_step declarations universes Γ head arguments)
    (Some result) work -> dispatch_result Γ head result work.
Proof.
  intros shape execution. destruct (stopping_sound Γ _ _ result work shape execution) as [same|normalized].
  - right. exists arguments,work. repeat split; try assumption; [now apply forget_stable|lia].
  - now left.
Qed.

Lemma fix_dispatch_relevant Γ definitions index arguments matched body argument result work :
  template_unfold false definitions index = Some (matched,body) ->
  nth_error arguments matched = Some argument ->
  template_fix_relevance definitions index = Some Relevant ->
  weighted stable_calls
    (TemplatePartial.p_application_step declarations universes Γ (Ast.tFix definitions index) arguments)
    (Some result) work -> dispatch_result Γ (Ast.tFix definitions index) result work.
Proof.
  intros unfolded selected relevant execution.
  unfold TemplatePartial.p_application_step in execution.
  rewrite unfolded in execution. cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  rewrite selected, relevant in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [reduced|]; [|now depelim execution].
  cbn in execution. destruct H as [argument_execution normalized].
  destruct (AstUtils.decompose_app reduced) as [head prefix] eqn:spine.
  rewrite (constructor_head_match head _ _) in execution.
  change (weighted stable_calls
    (if constructor_head head then TemplatePartial.call_whnf Γ
       (Ast.mkApps body (firstn matched arguments ++ reduced :: skipn (S matched) arguments))
     else o_ret (Some (Ast.mkApps (Ast.tFix definitions index)
       (firstn matched arguments ++ reduced :: skipn (S matched) arguments))))
    (Some result) continued) in execution.
  destruct (constructor_head head) eqn:discriminator.
  - destruct (weighted_request stable_calls
      (request_whnf Γ (Ast.mkApps body
        (firstn matched arguments ++ reduced :: skipn (S matched) arguments)))
      (Some result) continued execution)
      as [called_body [[body_execution body_normal] body_cost]].
    left. eapply normal_mono; [|exact body_normal]. lia.
  - depelim execution.
    destruct (normal_self _ _ _ normalized) as [repeated [self bounded]].
    right. exists (firstn matched arguments ++ reduced :: skipn (S matched) arguments),
      (S (repeated + 1)). split; [reflexivity|]. split; [|lia].
    unfold TemplatePartial.p_application_step. rewrite unfolded.
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
    rewrite (selected_argument_replace arguments matched argument reduced selected), relevant.
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
    econstructor; [exact self|]. cbn [orec_bind]. rewrite spine.
    rewrite (constructor_head_match head _ _), discriminator.
    rewrite (replace_selected_argument _ matched reduced
      (selected_argument_replace arguments matched argument reduced selected)).
    cbn [TemplatePartial.lift_option]. constructor.
Qed.

Lemma replaced_argument_other {X} (arguments : list X) matched argument replacement index :
  nth_error arguments matched = Some argument -> index <> matched ->
  nth_error (firstn matched arguments ++ replacement :: skipn (S matched) arguments) index =
  nth_error arguments index.
Proof.
  induction matched in arguments,index |- *; destruct arguments,index; cbn;
    intros selected different; try reflexivity; try discriminate; try congruence.
  apply IHmatched; [exact selected|lia].
Qed.

Lemma quotient_dispatch_relevant Γ name instance cb kind arguments matched argument result work :
  template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
  cb.(Ast.Env.cst_quot) = Some kind -> template_quot_registered universes name = true ->
  ((kind = QuotLift /\ matched = 5) \/ (kind = QuotInd /\ matched = 4)) ->
  nth_error arguments matched = Some argument ->
  TemplatePartial.template_quot_relevance cb instance matched = Some Relevant ->
  weighted stable_calls
    (TemplatePartial.p_quot_step declarations Γ (Ast.tConst name instance) cb instance arguments matched)
    (Some result) work -> dispatch_result Γ (Ast.tConst name instance) result work.
Proof.
  intros found tagged registered selected_kind selected relevant execution.
  unfold TemplatePartial.p_quot_step in execution. rewrite selected, relevant in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [reduced|]; [|now depelim execution].
  cbn in execution. destruct H as [argument_execution normalized].
  change (weighted stable_calls
    (match TemplatePartial.p_quot_mk_spine declarations reduced, nth_error arguments 3 with
     | Some nodes, Some function => TemplatePartial.call_whnf Γ
       (Ast.mkApps function (nodes :: skipn (S matched) arguments))
     | _,_ => TemplatePartial.lift_option (Some (Ast.mkApps (Ast.tConst name instance)
       (firstn matched arguments ++ reduced :: skipn (S matched) arguments))) end)
    (Some result) continued) in execution.
  destruct (TemplatePartial.p_quot_mk_spine declarations reduced) as [nodes|] eqn:mk.
  all: destruct (nth_error arguments 3) as [function|] eqn:handler.
  all: try solve [destruct (weighted_request stable_calls
      (request_whnf Γ (Ast.mkApps function (nodes :: skipn (S matched) arguments)))
      (Some result) continued execution)
      as [called_body [[body_execution body_normal] body_cost]];
    left; eapply normal_mono; [|exact body_normal]; lia].
  all: depelim execution.
  all: destruct (normal_self _ _ _ normalized) as [repeated [self bounded]].
  all: right; exists (firstn matched arguments ++ reduced :: skipn (S matched) arguments),
      (S (repeated + 1)); split; [reflexivity|]; split; [|lia].
  all: unfold TemplatePartial.p_application_step; rewrite registered,found,tagged.
  all: destruct selected_kind as [[kind_same matched_same]|[kind_same matched_same]];
    subst kind matched.
  all: unfold TemplatePartial.p_quot_step;
    rewrite (selected_argument_replace arguments _ argument reduced selected),relevant;
    rewrite (replaced_argument_other arguments _ argument reduced 3 selected ltac:(lia)), handler;
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
  all: econstructor; [exact self|].
  all: cbn [orec_bind]; rewrite mk;
    rewrite (replace_selected_argument _ _ reduced
      (selected_argument_replace arguments _ argument reduced selected)); constructor.
Qed.

Ltac stopping_tree :=
  repeat first [ progress cbn [TemplatePartial.action_bind TemplatePartial.lift_option
                  TemplatePartial.call_whnf orec_bind]
    | apply stopping_head
    | apply stopping_return; solve [left;reflexivity|right;reflexivity]
    | apply stopping_guard; intro
    | apply stopping_request; intro
    | match goal with |- stopping _ _ (match ?value with _ => _ end) => destruct value end ].

Lemma quotient_dispatch Γ name instance cb kind arguments matched result work :
  template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
  cb.(Ast.Env.cst_quot) = Some kind ->
  template_quot_registered universes name = true ->
  ((kind = QuotLift /\ matched = 5) \/ (kind = QuotInd /\ matched = 4)) ->
  weighted stable_calls
    (TemplatePartial.p_quot_step declarations Γ (Ast.tConst name instance) cb instance arguments matched)
    (Some result) work -> dispatch_result Γ (Ast.tConst name instance) result work.
Proof.
  intros found tagged registered selected_kind original.
  assert (stalled : stopping Γ (Ast.mkApps (Ast.tConst name instance) arguments)
      (TemplatePartial.p_quot_step declarations Γ (Ast.tConst name instance) cb instance arguments matched) ->
      dispatch_result Γ (Ast.tConst name instance) result work).
  { intro shape. destruct (stopping_sound Γ _ _ result work shape original) as [same|forwarded].
    - right. exists arguments,work. repeat split; try assumption; [|lia].
      unfold TemplatePartial.p_application_step. rewrite registered,found,tagged.
      destruct selected_kind as [[-> ->]|[-> ->]]; now apply forget_stable.
    - now left. }
  destruct (nth_error arguments matched) as [argument|] eqn:selected.
  2: { apply stalled. unfold TemplatePartial.p_quot_step. rewrite selected. stopping_tree. }
  destruct (TemplatePartial.template_quot_relevance cb instance matched) as [relevance|] eqn:relevant.
  2: { apply stalled. unfold TemplatePartial.p_quot_step. rewrite selected,relevant. stopping_tree. }
  destruct relevance.
  - exact (quotient_dispatch_relevant Γ name instance cb kind arguments matched argument result work
      found tagged registered selected_kind selected relevant original).
  - apply stalled. unfold TemplatePartial.p_quot_step. rewrite selected,relevant. stopping_tree.
Qed.

Lemma application_dispatch Γ head arguments result work :
  weighted stable_calls (TemplatePartial.p_application_step declarations universes Γ head arguments)
    (Some result) work -> dispatch_result Γ head result work.
Proof.
  intro original.
  destruct head as [index|name|ev evargs|universe|term type|binder domain body|
    binder domain body|binder value type body|function prefix|name instance|ind instance|
    ind ctor instance|info predicate subject branches|projection subject|
    definitions index|definitions index|primitive|hint|code left right|code left right|native_ind native_value| ].
  all: try solve [eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;stopping_tree|exact original]].
  - unfold TemplatePartial.p_application_step in original.
    destruct (template_quot_registered universes name) eqn:registered.
    2: { eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;rewrite registered;stopping_tree|].
      unfold TemplatePartial.p_application_step. now rewrite registered. }
    destruct (template_lookup declarations name) as [declaration|] eqn:found.
    2: { eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;rewrite registered,found;stopping_tree|].
      unfold TemplatePartial.p_application_step. now rewrite registered,found. }
    destruct declaration as [cb|md].
    2: { eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;rewrite registered,found;stopping_tree|].
      unfold TemplatePartial.p_application_step. now rewrite registered,found. }
    destruct cb.(Ast.Env.cst_quot) as [kind|] eqn:tagged.
    2: { eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;rewrite registered,found,tagged;stopping_tree|].
      unfold TemplatePartial.p_application_step. now rewrite registered,found,tagged. }
    destruct kind.
    + eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;rewrite registered,found,tagged;stopping_tree|].
      unfold TemplatePartial.p_application_step. now rewrite registered,found,tagged.
    + eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;rewrite registered,found,tagged;stopping_tree|].
      unfold TemplatePartial.p_application_step. now rewrite registered,found,tagged.
    + eapply (quotient_dispatch Γ name instance cb QuotLift arguments 5 result work);
        try eassumption; now left.
    + eapply (quotient_dispatch Γ name instance cb QuotInd arguments 4 result work);
        try eassumption; now right.
  - destruct (template_unfold false definitions index) as [[matched body]|] eqn:unfolded.
    2: { eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;rewrite unfolded;stopping_tree|exact original]. }
    destruct (nth_error arguments matched) as [argument|] eqn:selected.
    2: { eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;rewrite unfolded;
      cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];rewrite selected;stopping_tree|exact original]. }
    destruct (template_fix_relevance definitions index) as [relevance|] eqn:relevant.
    2: { eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;rewrite unfolded;
      cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];rewrite selected,relevant;stopping_tree|exact original]. }
    destruct relevance.
    + exact (fix_dispatch_relevant Γ definitions index arguments matched body argument result work
        unfolded selected relevant original).
    + eapply stopping_dispatch; [unfold TemplatePartial.p_application_step;rewrite unfolded;
      cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];rewrite selected,relevant;stopping_tree|exact original].
Qed.

Lemma atomic_decompose subject : not_application subject ->
  AstUtils.decompose_app subject = (subject,[]).
Proof. destruct subject; cbn [not_application AstUtils.decompose_app]; tauto. Qed.

Lemma normal_dispatch Γ head result work atomic_work :
  not_application head -> head_work Γ head head atomic_work ->
  dispatch_result Γ head result work -> normal Γ result (S (atomic_work + work)).
Proof.
  intros canonical fixed [forwarded|[arguments [repeat_work [same [repeat bounded]]]]].
  - eapply normal_mono; [|exact forwarded]. lia.
  - subst result. destruct arguments as [|first arguments].
    + cbn [Ast.mkApps]. eapply normal_mono.
      2: exact (normal_atomic_self Γ head atomic_work canonical fixed). lia.
    + assert (opaque : constant_endpoint declarations head).
      { exact (normal_constant _ _ _ (normal_atomic_self Γ head atomic_work canonical fixed)). }
      assert (spine_term : Ast.mkApps head (first :: arguments) = Ast.tApp head (first :: arguments)).
      { destruct head; cbn [not_application] in canonical; cbn [Ast.mkApps]; tauto. }
      rewrite spine_term in repeat |- *.
      constructor.
      * cbn [constant_endpoint]. exact opaque.
      * exact canonical.
      * exact spine_term.
      * exists (S (atomic_work + repeat_work)). split; [|lia].
        apply base_weighted_head.
        cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
        econstructor; [exact fixed|]. cbn [orec_bind].
        rewrite (atomic_decompose head canonical). cbn [List.app]. exact repeat.
      * exists atomic_work. split; [exact fixed|lia].
Qed.

Lemma terminal_atomic Γ source result work :
  not_application source ->
  stopping Γ source (TemplatePartial.whnf_step declarations universes Γ source) ->
  weighted stable_calls (TemplatePartial.whnf_step declarations universes Γ source)
    (Some result) work -> normal Γ result work.
Proof.
  intros canonical shape original.
  destruct (stopping_sound Γ _ _ result work shape original) as [same|normalized]; [|exact normalized].
  subst result. apply normal_atomic_self; [exact canonical|].
  apply base_weighted_head. now apply forget_stable.
Qed.

Lemma application_normal Γ function arguments result work :
  weighted stable_calls
    (TemplatePartial.whnf_step declarations universes Γ (Ast.tApp function arguments))
    (Some result) work -> normal Γ result work.
Proof.
  intro execution. cbn [TemplatePartial.whnf_step TemplatePartial.action_bind
    TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [middle|]; [|now depelim execution].
  cbn in execution. destruct H as [function_work normalized].
  destruct (AstUtils.decompose_app middle) as [head prefix] eqn:spine.
  pose proof (normal_canonical _ _ _ normalized) as canonical.
  rewrite spine in canonical. cbn in canonical.
  destruct (normal_atom _ _ _ normalized) as [atomic_work [fixed bounded]].
  rewrite spine in fixed. cbn in fixed.
  eapply (normal_mono Γ result (S (atomic_work + continued)) (S (called + continued))); [lia|].
  apply (normal_dispatch Γ head result continued atomic_work); [exact canonical|exact fixed|].
  exact (application_dispatch Γ head (prefix ++ arguments) result continued execution).
Qed.

End Stability.
End TemplateHeadStable.
