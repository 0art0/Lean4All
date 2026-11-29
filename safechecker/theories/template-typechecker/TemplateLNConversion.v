(* Distributed under the terms of the MIT license. *)
(** A positive LN comparison for the boundary after reference inference. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateLNReadback TemplateLNTyping
  TemplateLNBinderStep TemplateLNHeadComparison TemplateLNRootSoundness
  TemplateConversion TemplateConversionTwoContexts TemplateConversionSplitTotality.
From Partial Require Import Partial.

Module TemplateLNConversion.
Module R := TemplateLNReadback.
Module T := TemplateLNTyping.
Module B := TemplateLNBinderStep.
Module H := TemplateLNHeadComparison.

Definition probe (env : Ast.Env.global_declarations) (unfolds : kername -> bool) (fuel : nat)
  (context : Ast.Env.context) (s : sort) (left right : Ast.term) : option bool :=
  if Sort.is_sprop s then None else
    match R.read_context context with
    | None => None
    | Some delta =>
      match R.read delta left, R.read delta right with
      | Some left', Some right' =>
        H.compare (B.comparison_root env unfolds delta Relevant) fuel delta left' right'
      | _, _ => None
      end
    end.

(** Retain the caller's comparison whenever the LN probe declines. *)
Definition with_fallback env unfolds fuel context s left right
  (fallback : partial (option bool)) : partial (option bool) :=
  match probe env unfolds fuel context s left right with
  | Some true => p_ret (Some true)
  | _ => fallback
  end.

(** The reference split comparison supplies the fallback at this entry.
    Its runtime arguments are the ordinary erased checker inputs. *)
Definition compare_with_reference env universes unfolds fuel context carrier s left right :=
  with_fallback env unfolds fuel context s left right
    (isconv_template_split env universes context carrier s left right).

Lemma probe_sprop env unfolds fuel context s left right :
  Sort.is_sprop s = true -> probe env unfolds fuel context s left right = None.
Proof. unfold probe. now intros ->. Qed.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma).
Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations).
Context (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma)
  (hComparison : DeclarativeComparisonInjectivity Sigma).

Lemma probe_sound unfolds fuel Gamma carrier s left right :
  wf_local Sigma Gamma ->
  Sigma ⨾ Gamma ⊢ carrier : tSort s ->
  Sigma ⨾ Gamma ⊢ left : carrier ->
  Sigma ⨾ Gamma ⊢ right : carrier ->
  probe declarations unfolds fuel (trans_local Gamma) s (trans left) (trans right) = Some true ->
  ∥ Sigma ⨾ Gamma ⊢ left ≡ right : carrier ∥.
Proof.
  intros local sorted typed_left typed_right.
  unfold probe.
  destruct (Sort.is_sprop s) eqn:relevant; [discriminate|].
  destruct (R.read_context (trans_local Gamma)) as [delta|] eqn:read_Gamma; [|discriminate].
  destruct (R.read delta (trans left)) as [l|] eqn:read_l; [|discriminate].
  destruct (R.read delta (trans right)) as [r|] eqn:read_r; [|discriminate].
  destruct (R.read_context_sound _ _ read_Gamma) as [ordered closed_Gamma].
  destruct (R.read_sound _ _ _ read_l) as [_ closed_l].
  destruct (R.read_sound _ _ _ read_r) as [_ closed_r].
  assert (realized : T.realizes Sigma delta Gamma) by (constructor; auto).
  intro accepted.
  eapply (TemplateLNRootSoundness.compare_root_sound wfSigma translated hInj hHeads hNorm
    delta Gamma realized unfolds carrier s sorted relevant hComparison fuel l r);
    [exact accepted|exact typed_left|exact typed_right|symmetry; exact closed_l|symmetry; exact closed_r].
Qed.

(** Under a typed reference agreement, the fallback adapter has the same
    observed answer. This is the contract needed at a checked call site. *)
Lemma with_fallback_agrees unfolds fuel Gamma carrier s left right fallback answer :
  wf_local Sigma Gamma ->
  Sigma ⨾ Gamma ⊢ carrier : tSort s ->
  Sigma ⨾ Gamma ⊢ left : carrier ->
  Sigma ⨾ Gamma ⊢ right : carrier ->
  fallback ↦ Some answer ->
  (answer = true <-> ∥ Sigma ⨾ Gamma ⊢ left ≡ right : carrier ∥) ->
  with_fallback declarations unfolds fuel (trans_local Gamma) s
    (trans left) (trans right) fallback ↦ Some answer.
Proof.
  intros local sorted typed_left typed_right reference agrees.
  unfold with_fallback.
  destruct (probe declarations unfolds fuel (trans_local Gamma) s (trans left) (trans right))
    as [[|]|] eqn:attempt; try exact reference.
  assert (answer = true) by
    (apply agrees; eapply probe_sound; eassumption).
  subst answer. apply hasdef_ret.
Qed.

Theorem compare_with_reference_correct unfolds fuel Gamma carrier s left right :
  wf_local Sigma Gamma ->
  Sigma ⨾ Gamma ⊢ carrier : tSort s ->
  Sigma ⨾ Gamma ⊢ left : carrier ->
  Sigma ⨾ Gamma ⊢ right : carrier ->
  exists answer,
    compare_with_reference declarations (template_universes Sigma) unfolds fuel
      (trans_local Gamma) (trans carrier) s (trans left) (trans right) ↦ Some answer /\
    (answer = true <-> ∥ Sigma ⨾ Gamma ⊢ left ≡ right : carrier ∥).
Proof.
  intros local sorted typed_left typed_right.
  destruct (TemplateConversionTwoContextsTotal.isconv_template_split_total
    wfSigma hInj hHeads hNorm hComparison translated
    (sq typed_left) (sq typed_right) (sq sorted))
    as [answer [reference agrees]].
  exists answer. split; [|exact agrees].
  unfold compare_with_reference.
  eapply with_fallback_agrees; eassumption.
Qed.

End Soundness.
End TemplateLNConversion.
