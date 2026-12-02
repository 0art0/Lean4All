(* Distributed under the terms of the MIT license. *)
(** Bounded root reduction and positive comparison. Soundness composes
    annotated witnesses from the root rules. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICConversionChain.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICNormalCertificate.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNContexts
  TemplateLNReduction TemplateLNAlpha TemplateConversionVerdicts TemplateConversionSplitNeutrals.

Module TemplateLNHeadComparison.
Module L := TemplateLN.
Module C := TemplateLNContexts.

(** The result is a residual term when no supported root step applies.
    Running out of fuel during reduction declines the attempt. *)
Fixpoint reduce (step : L.term -> option L.term) (fuel : nat)
  (raw : L.term) : option L.term :=
  match fuel with
  | 0 => None
  | S fuel =>
      match step raw with
      | None => Some raw
      | Some next => reduce step fuel next
      end
  end.

Definition compare (step : L.term -> option L.term) fuel delta left right : option bool :=
  let close := L.close (C.assignment delta) in
  if TemplateLNAlpha.equal (close left) (close right) then Some true
  else match reduce step fuel left, reduce step fuel right with
  | Some left', Some right' =>
      if TemplateLNAlpha.equal (close left') (close right')
      then Some true else None
  | _, _ => None
  end.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma).
Context (delta : C.context) (Gamma : context) (carrier : term).
Context (step : L.term -> option L.term).

Import TemplateLNReduction.

Hypothesis step_correct : forall raw next source,
  step raw = Some next ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) raw ->
  ∥ annotated_step (Sigma := Sigma) delta Gamma raw next source carrier ∥.

Lemma reduce_sound fuel raw result source :
  reduce step fuel raw = Some result ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) raw ->
  ∥ annotated_step (Sigma := Sigma) delta Gamma raw result source carrier ∥.
Proof.
  revert raw result source.
  induction fuel as [|fuel IH]; intros raw result source reduced typed erased;
    cbn [reduce] in reduced; [discriminate|].
  destruct (step raw) as [next|] eqn:stepped.
  - destruct (step_correct _ _ _ stepped typed erased)
      as [[middle typed_source typed_middle first erased_source erased_middle]].
    destruct (IH next result middle reduced typed_middle erased_middle)
      as [[result_source _ typed_result rest _ erased_result]].
    constructor.
    refine {| destination := result_source; source_typed := typed_source;
      destination_typed := typed_result; source_erasure := erased_source;
      destination_erasure := erased_result |}.
    eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfSigma) typed)|exact first|exact rest].
  - inversion reduced; subst. constructor.
    exact {| destination := source; source_typed := typed; destination_typed := typed;
      step_converted := conv_Refl _ _ _ _ _ typed;
      source_erasure := erased; destination_erasure := erased |}.
Qed.

Context (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma)
  (hComparison : DeclarativeComparisonInjectivity Sigma).

Lemma closed_comparison_sound left right source_left source_right :
  TemplateLNAlpha.equal (L.close (C.assignment delta) left)
    (L.close (C.assignment delta) right) = true ->
  Sigma ⨾ Gamma ⊢ source_left : carrier ->
  Sigma ⨾ Gamma ⊢ source_right : carrier ->
  trans source_left = L.close (C.assignment delta) left ->
  trans source_right = L.close (C.assignment delta) right ->
  ∥ Sigma ⨾ Gamma ⊢ source_left ≡ source_right : carrier ∥.
Proof.
  intros same typed_left typed_right erased_left erased_right.
  apply TemplateLNAlpha.equal_shortcut in same.
  rewrite <- erased_left, <- erased_right in same.
  exact (TemplateConversionErasureCoherence.template_erased_join_conversion
    wfSigma hInj hHeads hNorm hComparison
    (TemplateConversionPartialSoundness.template_partial_shortcut_sound
      wfSigma hInj hNorm _ _ _ _ same) typed_left typed_right
    (chain_nil Sigma Gamma carrier)).
Qed.

Lemma compare_sound fuel left right source_left source_right :
  compare step fuel delta left right = Some true ->
  Sigma ⨾ Gamma ⊢ source_left : carrier ->
  Sigma ⨾ Gamma ⊢ source_right : carrier ->
  trans source_left = L.close (C.assignment delta) left ->
  trans source_right = L.close (C.assignment delta) right ->
  ∥ Sigma ⨾ Gamma ⊢ source_left ≡ source_right : carrier ∥.
Proof.
  unfold compare.
  destruct (TemplateLNAlpha.equal (L.close (C.assignment delta) left)
    (L.close (C.assignment delta) right)) eqn:initial.
  { intros _. now apply (closed_comparison_sound left right). }
  destruct (reduce step fuel left) as [left'|] eqn:reduced_left; [|discriminate].
  destruct (reduce step fuel right) as [right'|] eqn:reduced_right; [|discriminate].
  destruct (TemplateLNAlpha.equal (L.close (C.assignment delta) left')
    (L.close (C.assignment delta) right')) eqn:same; [|discriminate].
  intros _ typed_left typed_right erased_left erased_right.
  destruct (reduce_sound fuel left left' source_left reduced_left typed_left erased_left)
    as [[t _ typed_t converted_t _ erased_t]].
  destruct (reduce_sound fuel right right' source_right reduced_right typed_right erased_right)
    as [[u _ typed_u converted_u _ erased_u]].
  destruct (closed_comparison_sound left' right' t u same typed_t typed_u erased_t erased_u)
    as [converted].
  pose proof (typing_closed_context (wfΣ := wfSigma) typed_left) as closed.
  constructor.
  eapply conv_Trans; [exact closed|exact converted_t|].
  eapply conv_Trans; [exact closed|exact converted|].
  now apply conv_Sym.
Qed.

End Soundness.
End TemplateLNHeadComparison.
