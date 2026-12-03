(* Distributed under the terms of the MIT license. *)
(** A total, fuelled comparison of two terms for the shortcut layer of the
    locally nameless kernel conversion.  Two terms are judged convertible when
    they are syntactically related by the partial shortcut, when the untyped
    neutral step on them succeeds with its conversion requests answered by this
    comparison one level down, or when a sound weak head evaluator brings them
    to such terms.  The comparison only ever answers [true]; its soundness is
    that of the untyped neutral step and of the evaluator. *)
From Stdlib Require Import List Bool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require PCUICChainCollapse.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionSplitNeutrals.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedConversionStepSoundness UntypedNeutralSoundness
  UntypedCaseAssembly UntypedSource OracleWhnfStatement OracleWhnfEvaluator.
From MetaRocq.Template Require Ast.
From Partial Require Import Partial Util PFix.

Module TemplateLNSameHeadShortcut.

(** An untyped step tree run with its conversion and neutral requests answered
    by two Boolean judgements: [true] stands for the answer [Some true]; any
    other request, a guard, or a judgement [false], gives no result. *)
Fixpoint answer_tree (conv neutral : Ast.Env.context -> Ast.term -> Ast.term -> bool) {C}
    (tree : orec untyped_request untyped_response C) : option C :=
  match tree with
  | o_ret x => Some x
  | o_grd _ _ => None
  | o_rec q k =>
      match q as q' return (untyped_response q' -> orec untyped_request untyped_response C) -> option C with
      | untyped_conv Γ t u => fun k =>
          if conv Γ t u then answer_tree conv neutral (k (Some true)) else None
      | untyped_neutral Γ t u => fun k =>
          if neutral Γ t u then answer_tree conv neutral (k (Some true)) else None
      | _ => fun _ => None
      end k
  end.

Definition answered_true (r : option (option bool)) : bool :=
  match r with Some (Some true) => true | _ => false end.

Section Comparison.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  (eval : Ast.Env.context -> Ast.term -> option Ast.term).

(** The neutral step on [t] and [u], with conversions answered by [conv] and
    the neutral requests on the heads by the neutral step answered by [conv]. *)
Definition neutral_with (conv : Ast.Env.context -> Ast.term -> Ast.term -> bool) Γ t u : bool :=
  answered_true (answer_tree conv
    (fun Γ x y => answered_true (answer_tree conv (fun _ _ _ => false)
       (Untyped.neutral_step declarations universes Γ x y)))
    (Untyped.neutral_step declarations universes Γ t u)).

(** Arguments are compared syntactically or, when both are closed, after
    evaluation, structurally up to [fuel] nested applications.  Open
    arguments are left to the kernel: their evaluation may unfold
    arbitrarily far before it is stuck on a variable.  Each level evaluates its pair once, so the cost is
    linear in the size of the compared prefix. *)
Fixpoint argument_compare (fuel : nat) Γ t u : bool :=
  template_partial_shortcut t u ||
  match fuel with
  | 0 => false
  | S fuel =>
      if Ast.closedn 0 t && Ast.closedn 0 u then
      match eval Γ t, eval Γ u with
      | Some w, Some w' => template_partial_shortcut w w' || neutral_with (argument_compare fuel) Γ w w'
      | _, _ => false
      end
      else false
  end.

(** Two applications are compared by their heads and evaluated arguments,
    before either is unfolded. *)
Definition same_head_compare (fuel : nat) Γ t u : bool :=
  template_partial_shortcut t u || neutral_with (argument_compare fuel) Γ t u.
End Comparison.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation completed := (template_completed_backend declarations universes).
Local Abbreviation P := (sound_request (Σ := Σ) (declarations := declarations) (backend := completed)).

Lemma answer_tree_sound (conv neutral : Ast.Env.context -> Ast.term -> Ast.term -> bool)
  (conv_ok : forall Γ t u, conv Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
  (neutral_ok : forall Γ t u, neutral Γ t u = true -> neutral_sound (Σ := Σ) Γ t u (Some true))
  {C} (tree : orec untyped_request untyped_response C) r :
  answer_tree conv neutral tree = Some r -> returns_under declarations universes P tree r.
Proof.
  induction tree as [x|Q k IH|q k IH]; cbn [answer_tree]; intro run.
  - injection run as <-. constructor.
  - discriminate run.
  - destruct q as [q|q|Γ t u|Γ t u]; try discriminate run.
    + destruct (conv Γ t u) eqn:judged; [|discriminate run].
      eapply under_call; [exact (conv_ok _ _ _ judged)|exact (IH _ run)].
    + destruct (neutral Γ t u) eqn:judged; [|discriminate run].
      eapply under_call; [exact (neutral_ok _ _ _ judged)|exact (IH _ run)].
Qed.

Lemma neutral_tree_sound conv neutral
  (conv_ok : forall Γ t u, conv Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
  (neutral_ok : forall Γ t u, neutral Γ t u = true -> neutral_sound (Σ := Σ) Γ t u (Some true)) Γ t u :
  answered_true (answer_tree conv neutral (Untyped.neutral_step declarations universes Γ t u)) = true ->
  neutral_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro answered.
  destruct (answer_tree conv neutral _) as [[[|]|]|] eqn:run; try discriminate answered.
  apply (neutral_step_sound wfΣ hInj hHeads hNorm hComparison (declarations := declarations)
    (backend := completed)).
  - apply (untyped_case_sound wfΣ hInj hHeads hNorm hComparison).
    exact (completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated).
  - exact (answer_tree_sound conv neutral conv_ok neutral_ok _ _ run).
Qed.

Lemma neutral_with_sound conv
  (conv_ok : forall Γ t u, conv Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true)) Γ t u :
  neutral_with declarations universes conv Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro answered. intros _ Γ0 t0 u0 eΓ et eu.
  refine (neutral_convertible_sound wfΣ hInj hHeads hNorm hComparison _ eq_refl Γ0 t0 u0 eΓ et eu).
  apply (neutral_tree_sound conv (fun Γ x y => answered_true (answer_tree conv (fun _ _ _ => false)
    (Untyped.neutral_step declarations universes Γ x y))) conv_ok); [|exact answered].
  intros Γ1 x y inner.
  apply (neutral_tree_sound conv (fun _ _ _ => false) conv_ok); [|exact inner].
  intros; discriminate.
Qed.

(** Two terms whose weak head forms are related are related. *)
Lemma reducts_sound Γ' t' u' w w' :
  whnf_sound (Σ := Σ) Γ' t' (Some w) -> whnf_sound (Σ := Σ) Γ' u' (Some w') ->
  comparison_sound (Σ := Σ) Γ' w w' (Some true) ->
  comparison_sound (Σ := Σ) Γ' t' u' (Some true).
Proof.
  intros headT headU reducts _ Γ t u -> -> -> A B left right comparable.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sortedA].
  destruct (Sort.is_sprop s) eqn:sprop.
  { exact (irrelevance_sound wfΣ hInj hNorm hComparison Γ t u A B A s left right comparable left sortedA sprop). }
  assert (sortedB : ∑ sB, typing Σ Γ B (tSort sB) × Sort.is_sprop sB = false).
  { destruct comparable as [[ch|(sa & sb & -> & ->)]
      |(na1 & sA1 & sB1 & D & Cd & na2 & sA' & sB' & D2 & Cd' & l & l' & [[[[eA eCd] eB] eCd'] dom])].
    - destruct (annotated_typing_boundary (wfΣ := wfΣ) right) as [sB sortedB].
      exists sB. split; [exact sortedB|].
      pose proof (rel := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj ch sortedA sortedB).
      destruct s, sB; cbn in rel, sprop |- *; try reflexivity; discriminate.
    - exists (Sort.super sb). split; [exact (type_Sort Σ Γ sb (typing_wf_local left) (typing_wf_sort wfΣ right))|destruct sb; reflexivity].
    - destruct (annotated_typing_boundary (wfΣ := wfΣ) right) as [sB sortedB].
      exists sB. exact (sortedB, arity_sort_relevant wfΣ hInj hNorm hComparison sortedB eB eCd'). }
  destruct sortedB as [sB [sortedB spropB]].
  destruct (headT Γ t A s eq_refl eq_refl left sortedA sprop w eq_refl) as [[t0 [ew redT]]].
  destruct (headU Γ u B sB eq_refl eq_refl right sortedB spropB w' eq_refl) as [[u0 [ew' redU]]].
  destruct (conv_typing wfΣ _ _ _ _ redT) as [_ leftW].
  destruct (conv_typing wfΣ _ _ _ _ redU) as [_ rightW].
  apply (comparable_join_conversions wfΣ hInj hNorm comparable left right redT redU).
  exact (reducts eq_refl Γ t0 u0 eq_refl (eq_sym ew) (eq_sym ew') A B leftW rightW comparable).
Qed.

Context (eval : Ast.Env.context -> Ast.term -> option Ast.term)
  (eval_ok : eval_sound (Σ := Σ) eval).

Lemma argument_compare_sound fuel Γ t u :
  argument_compare declarations universes eval fuel Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  induction fuel as [|fuel IH] in Γ, t, u |- *; cbn [argument_compare]; intro answered.
  all: destruct (template_partial_shortcut t u) eqn:shortcut;
    [exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ shortcut)|cbn [orb] in answered].
  - discriminate answered.
  - destruct (Ast.closedn 0 t && Ast.closedn 0 u); [|discriminate answered].
    destruct (eval Γ t) as [w|] eqn:left; [|discriminate answered].
    destruct (eval Γ u) as [w'|] eqn:right; [|discriminate answered].
    apply (reducts_sound Γ t u w w').
    + rewrite <- left. exact (proj1 (eval_ok Γ t)).
    + rewrite <- right. exact (proj1 (eval_ok Γ u)).
    + apply orb_true_iff in answered as [same|neutral].
      * exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ same).
      * exact (neutral_with_sound _ IH Γ w w' neutral).
Qed.

Theorem same_head_compare_sound fuel Γ t u :
  same_head_compare declarations universes eval fuel Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold same_head_compare. intro answered.
  destruct (template_partial_shortcut t u) eqn:shortcut;
    [exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ shortcut)|cbn [orb] in answered].
  exact (neutral_with_sound _ (argument_compare_sound fuel) Γ t u answered).
Qed.
End Soundness.

End TemplateLNSameHeadShortcut.
