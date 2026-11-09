(* Distributed under the terms of the MIT license. *)
(** Structural argument comparison, including lambda bodies. Recursion follows
    the original syntax, so a discarded argument need not occur in the whole
    application's normalization certificate. Reduction is delegated to an
    independent comparator at leaves and after unsuccessful probes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion
  TemplateConversionLazyDelta TemplateConversionLazyDeltaBackend
  TemplateConversionLazyDeltaCorrectness.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Module TemplateStructuralArguments.
Section Comparison.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison)
  (reference : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)).

Fixpoint compare (left : Ast.term) (Γ : Ast.Env.context) (right : Ast.term)
    {struct left} : partial (option bool) :=
  match left, right with
  | Ast.tLambda na A b, Ast.tLambda _ _ b' =>
    TemplateLazyDelta.positive_or_else
      (compare b (Ast.Env.vass na A :: Γ) b')
      (fun _ => reference Γ left right)
  | Ast.tApp f (x :: xs), Ast.tApp g (y :: ys) =>
    if TemplateLazyDeltaBackend.same_constant universes f g then
      TemplateLazyDelta.positive_or_else
        (p_bind (TemplateLazyDeltaBackend.head_state declarations Γ f g)
          (fun initial =>
            match initial with
            | None => p_ret None
            | Some current => TemplateLazyDelta.arguments
                TemplateLazyDeltaBackend.argument_state compare
                (x :: xs) (y :: ys) current
            end))
        (fun _ => reference Γ left right)
    else reference Γ left right
  | _, _ => reference Γ left right
  end.

Definition run Γ t u := compare t Γ u.

Section Soundness.
Context (accepted : Ast.Env.context -> Ast.term -> Ast.term -> Prop)
  (spine_accepted : Ast.Env.context -> list Ast.term -> list Ast.term -> Prop).
Hypothesis reference_sound : forall Γ t u,
  reference Γ t u ↦ Some true -> accepted Γ t u.
Hypothesis lambda_accept : forall Γ na A b nb A' b',
  accepted (Ast.Env.vass na A :: Γ) b b' ->
  accepted Γ (Ast.tLambda na A b) (Ast.tLambda nb A' b').
Hypothesis nil_sound : forall Γ, spine_accepted Γ [] [].
Hypothesis cons_sound : forall Γ a b xs ys,
  accepted Γ a b -> spine_accepted Γ xs ys ->
  spine_accepted Γ (a :: xs) (b :: ys).
Hypothesis application_accept : forall Γ f g x xs y ys current,
  TemplateLazyDeltaBackend.same_constant universes f g = true ->
  TemplateLazyDeltaBackend.head_state declarations Γ f g ↦ Some current ->
  spine_accepted current (x :: xs) (y :: ys) ->
  accepted Γ (Ast.tApp f (x :: xs)) (Ast.tApp g (y :: ys)).

Lemma arguments_sound xs
    (earlier : All (fun a => forall Γ right,
      compare a Γ right ↦ Some true -> accepted Γ a right) xs) :
  forall ys Γ, TemplateLazyDelta.arguments
    TemplateLazyDeltaBackend.argument_state compare xs ys Γ ↦ Some true ->
    spine_accepted Γ xs ys.
Proof.
  eapply TemplateLazyDeltaCorrectness.arguments_sound;
    [exact nil_sound| |exact earlier].
  intros current local next a b tail tail' prepared pair rest.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in prepared.
  injection prepared as <- <-. now apply cons_sound.
Qed.

Lemma application_sound f xs
    (earlier : All (fun a => forall Γ right,
      compare a Γ right ↦ Some true -> accepted Γ a right) xs) :
  forall Γ right, compare (Ast.tApp f xs) Γ right ↦ Some true ->
    accepted Γ (Ast.tApp f xs) right.
Proof.
  intros Γ right computed. destruct xs as [|x xs].
  { now apply reference_sound. }
  destruct right; try now apply reference_sound.
  match goal with |- accepted _ _ (Ast.tApp _ ?ys) => destruct ys as [|y ys] end.
  { now apply reference_sound. }
  cbn [compare] in computed.
  match type of computed with context [TemplateLazyDeltaBackend.same_constant universes f ?g] =>
    destruct (TemplateLazyDeltaBackend.same_constant universes f g) eqn:same end;
    [|now apply reference_sound].
  apply TemplateLazyDeltaCorrectness.positive_or_else_accept_inv in computed
    as [probe|fallback]; [|now apply reference_sound].
  apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in probe as [initial [headed tail]].
  destruct initial as [current|];
    [|discriminate (TemplateLazyDeltaCorrectness.hasdef_ret_inv _ _ tail)].
  eapply application_accept; [exact same|exact headed|].
  exact (arguments_sound _ earlier _ _ tail).
Qed.

Theorem compare_sound left : forall Γ right,
  compare left Γ right ↦ Some true -> accepted Γ left right.
Proof.
  induction left using term_forall_list_rect; intros Γ right computed;
    try now apply reference_sound.
  - destruct right; try now apply reference_sound.
    cbn [compare] in computed.
    apply TemplateLazyDeltaCorrectness.positive_or_else_accept_inv in computed
      as [probe|fallback]; [|now apply reference_sound].
    apply lambda_accept. now apply IHleft2.
  - eapply application_sound; eassumption.
Qed.

Section Definedness.
Context (domain : Ast.Env.context -> Ast.term -> Ast.term -> Prop)
  (spine_domain : Ast.Env.context -> list Ast.term -> list Ast.term -> Prop).
Hypothesis reference_ready : forall Γ t u, domain Γ t u ->
  exists answer : bool, reference Γ t u ↦ Some answer.
Hypothesis lambda_ready : forall Γ na A b nb A' b',
  domain Γ (Ast.tLambda na A b) (Ast.tLambda nb A' b') ->
  domain (Ast.Env.vass na A :: Γ) b b'.
Hypothesis heads_ready : forall Γ f g x xs y ys,
  domain Γ (Ast.tApp f (x :: xs)) (Ast.tApp g (y :: ys)) ->
  TemplateLazyDeltaBackend.same_constant universes f g = true ->
  exists initial,
    TemplateLazyDeltaBackend.head_state declarations Γ f g ↦ initial /\
    (forall current, initial = Some current ->
      spine_domain current (x :: xs) (y :: ys)).
Hypothesis argument_ready : forall Γ a xs b ys,
  spine_domain Γ (a :: xs) (b :: ys) ->
  domain Γ a b /\
  (accepted Γ a b -> spine_domain Γ xs ys).

Lemma positive_defined Γ t u probe answer (computed : probe ↦ answer)
    (ready : domain Γ t u) :
  exists result : bool, TemplateLazyDelta.positive_or_else probe
    (fun _ => reference Γ t u) ↦ Some result.
Proof.
  destruct answer as [[|]|].
  - exists true. now apply TemplateLazyDelta.positive_or_else_accept.
  - destruct (reference_ready _ _ _ ready) as [result fallback]. exists result.
    eapply TemplateLazyDelta.positive_or_else_reject with (answer := Some false);
      [discriminate|exact computed|exact fallback].
  - destruct (reference_ready _ _ _ ready) as [result fallback]. exists result.
    eapply TemplateLazyDelta.positive_or_else_reject with (answer := None);
      [discriminate|exact computed|exact fallback].
Qed.

Lemma arguments_defined xs
    (earlier : All (fun a => forall Γ right, domain Γ a right ->
      exists answer : bool, compare a Γ right ↦ Some answer) xs) :
  forall ys Γ, spine_domain Γ xs ys ->
  exists answer, TemplateLazyDelta.arguments
    TemplateLazyDeltaBackend.argument_state compare xs ys Γ ↦ answer.
Proof.
  induction earlier as [|a xs first rest ih]; intros ys Γ ready;
    destruct ys as [|b ys].
  - exists (Some true). apply hasdef_ret.
  - exists (Some false). apply hasdef_ret.
  - exists (Some false). apply hasdef_ret.
  - destruct (argument_ready _ _ _ _ _ ready) as [child tail].
    destruct (first _ _ child) as [answer computed].
    destruct answer.
    + destruct (ih _ _ (tail (compare_sound _ _ _ computed))) as [answer remaining].
      exists answer. cbn [TemplateLazyDelta.arguments TemplateLazyDeltaBackend.argument_state].
      eapply hasdef_bind; [apply hasdef_ret|].
      eapply hasdef_bind; [exact computed|exact remaining].
    + exists (Some false). cbn [TemplateLazyDelta.arguments TemplateLazyDeltaBackend.argument_state].
      eapply hasdef_bind; [apply hasdef_ret|].
      eapply hasdef_bind; [exact computed|apply hasdef_ret].
Qed.

Lemma application_defined f xs
    (earlier : All (fun a => forall Γ right, domain Γ a right ->
      exists answer : bool, compare a Γ right ↦ Some answer) xs) :
  forall Γ right, domain Γ (Ast.tApp f xs) right ->
    exists answer : bool, compare (Ast.tApp f xs) Γ right ↦ Some answer.
Proof.
  intros Γ right ready. destruct xs as [|x xs].
  { now apply reference_ready. }
  destruct right; try now apply reference_ready.
  match type of ready with domain _ _ (Ast.tApp _ ?ys) => destruct ys as [|y ys] end.
  { now apply reference_ready. }
  cbn [compare].
  match goal with |- context [TemplateLazyDeltaBackend.same_constant universes f ?g] =>
    destruct (TemplateLazyDeltaBackend.same_constant universes f g) eqn:same end;
    [|now apply reference_ready].
  destruct (heads_ready _ _ _ _ _ _ _ ready same) as [initial [headed suitable]].
  destruct initial as [current|].
  - destruct (arguments_defined _ earlier _ _ (suitable _ eq_refl)) as [answer computed].
    eapply positive_defined; [|exact ready].
    eapply hasdef_bind; [exact headed|exact computed].
  - eapply positive_defined; [|exact ready].
    eapply hasdef_bind; [exact headed|apply hasdef_ret].
Qed.

Theorem compare_defined left : forall Γ right, domain Γ left right ->
  exists answer : bool, compare left Γ right ↦ Some answer.
Proof.
  induction left using term_forall_list_rect; intros Γ right ready;
    try now apply reference_ready.
  - destruct right; try now apply reference_ready.
    destruct (IHleft2 _ _ (lambda_ready _ _ _ _ _ _ _ ready)) as [answer computed].
    eapply positive_defined; [exact computed|exact ready].
  - eapply application_defined; eassumption.
Qed.
End Definedness.
End Soundness.
End Comparison.
End TemplateStructuralArguments.
