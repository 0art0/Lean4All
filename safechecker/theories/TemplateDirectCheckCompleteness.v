(* Distributed under the terms of the MIT license. *)
(** * Typed-erasure completeness of direct Template inference *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICCases
  PCUICEquality PCUICConversionBoundary PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversion TemplateConversionFoundations
  TemplateConversionAgreements TemplateBidirectional TemplateRecursiveTyping TemplateAnnotationSearch
  TemplateDirectCheck TemplateDirectCheckAcceptance TemplateDirectCheckAcceptanceHelpers
  TemplateDirectCheckSpines TemplateDirectCheckHeads TemplateDirectCheckRecursive
  TemplateDirectCheckCasts TemplateDirectCheckCase TemplateDirectCheckCaseAcceptance
  TemplateRecoverySkeleton TemplateTypingCompleteness TemplateGlobalApplicationCompleteness.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts.
From MetaRocq.PCUIC Require Import PCUICConversionChain PCUICAnnotatedTypingUnique PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICArityRaise.
From MetaRocq.SafeChecker Require Import PCUICRaiseInterpolation PCUICSyntacticRaise TemplateDirectSpineCompleteness.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible PCUICWeakeningTyp.
From MetaRocq.SafeChecker Require Import TemplateElaborationCompleteness TemplateTypingCompleteness TemplateRecoverySkeleton.
From MetaRocq.PCUIC.Conversion Require Import PCUICRaiseJoin PCUICErasureNormalDeterminism PCUICChainCollapse PCUICNormalSound.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record direct_complete_settings {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) := {
  direct_complete_model : direct_check_model Σ;
  direct_complete_sort : sort -> bool;
  direct_complete_instance : universes_decl -> Instance.t -> bool;
  direct_complete_sorts : forall s, direct_complete_sort s = true <-> wf_sort Σ s;
  direct_complete_instances : forall u inst, direct_complete_instance u inst = true <-> consistent_instance_ext Σ u inst;
  direct_complete_guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool;
  direct_complete_guard_sound : direct_recursive_guard_spec (Σ := Σ) direct_complete_guard;
  direct_complete_guard_total : direct_recursive_guard_complete (Σ := Σ) direct_complete_guard
}.

(** View completeness settings as their shared model. These aliases retain
    the existing accessor notation for the inherited capabilities. *)
Arguments direct_complete_model {cf gc pc pst Σ} _.
Coercion direct_complete_model : direct_complete_settings >-> direct_check_model.
Abbreviation direct_complete_environment := direct_model_environment.
Abbreviation direct_complete_injectivity := direct_model_injectivity.
Abbreviation direct_complete_heads := direct_model_heads.
Abbreviation direct_complete_retro := direct_model_retro.
Abbreviation direct_complete_normalization := direct_model_normalization.
Abbreviation direct_complete_comparison := direct_model_comparison.
Abbreviation direct_complete_declarations := direct_model_declarations.
Abbreviation direct_complete_signatures := direct_model_signatures.
Abbreviation direct_complete_backend := direct_model_backend.
Abbreviation direct_complete_translation := direct_model_translation.
Abbreviation direct_complete_conversion := direct_model_conversion.

Arguments direct_complete_sort {cf gc pc pst Σ} _.
Arguments direct_complete_instance {cf gc pc pst Σ} _.
Arguments direct_complete_sorts {cf gc pc pst Σ} _.
Arguments direct_complete_instances {cf gc pc pst Σ} _.
Arguments direct_complete_guard {cf gc pc pst Σ} _.
Arguments direct_complete_guard_sound {cf gc pc pst Σ} _.
Arguments direct_complete_guard_total {cf gc pc pst Σ} _.

Definition direct_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ} (settings : direct_complete_settings Σ) Γ t : Type :=
  (@direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance) (trans t) = trans t) *
  direct_inference_accepts Σ Γ t
    (@template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
      settings.(direct_complete_signatures) settings.(direct_complete_backend)
      settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
      (trans t) (trans_local Γ)).


Definition direct_rigid (raw : Ast.term) : bool :=
  match raw with
  | Ast.tLambda _ _ _ | Ast.tLetIn _ _ _ _ => false
  | Ast.tApp f (_ :: _) => negb (direct_redex_head f)
  | _ => true
  end.

Lemma direct_check_with_rigid declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes} valid_instance infer raw Γ A :
  direct_rigid raw = true ->
  direct_check_with declarations universes valid_instance infer raw Γ A =
  direct_check declarations universes Γ (infer raw Γ) A.
Proof.
  destruct raw; cbn; try discriminate; try reflexivity.
  destruct (direct_redex_head raw), args; cbn; first [reflexivity|discriminate].
Qed.

Section Ready.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Definition direct_infer_with (settings : direct_complete_settings Σ) :=
  @template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
    settings.(direct_complete_signatures) settings.(direct_complete_backend)
    settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard).

Definition direct_check_term (settings : direct_complete_settings Σ) :=
  @direct_check_with settings.(direct_complete_declarations) (template_universes Σ)
    settings.(direct_complete_signatures) settings.(direct_complete_backend)
    settings.(direct_complete_instance) (direct_infer_with settings).

(** The readiness of a typed term at its type [A] (note 67): inference returns
    a sorted [B] raising syntactically to [A], chained to [A] when the term is
    rigid unless [A] is a sort, and checking accepts every sorted [P] between
    [B] and [A], or raised from [B] into a sort. *)
Definition direct_ready_spec (settings : direct_complete_settings Σ) Γ t A : Prop :=
  exists B sB,
    ∥ typing Σ Γ B (tSort sB) * (SynRaise Σ Γ B A *
      (direct_rigid (trans t) = true -> Chain Σ Γ B A + {a & Chain Σ Γ A (tSort a)})) ∥ /\
    direct_infer_with settings (trans t) (trans_local Γ) ↦ Some (trans B) /\
    forall P sP, typing Σ Γ P (tSort sP) -> Raise Σ Γ B P ->
      Raise Σ Γ P A + {p & Chain Σ Γ P (tSort p)} ->
      direct_check_term settings (trans t) (trans_local Γ) (trans P) ↦ Some tt.

Definition direct_ready_at (settings : direct_complete_settings Σ) Γ t A : Type :=
  typing Σ Γ t A *
  (@direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures)
    settings.(direct_complete_instance) (trans t) = trans t) *
  direct_ready_spec settings Γ t A.

Lemma direct_ready_at_ready settings Γ t A :
  direct_ready_at settings Γ t A -> direct_ready settings Γ t.
Proof.
  intros [[typed view] spec].
  split; [exact view|]. destruct spec as [B [sB [[[hB [syn _]]] [run _]]]]. exists A, B, sB. split; [|exact run].
  constructor. split; [split; [exact typed|exact hB]|]. exact (syn_raise_raise syn).
Qed.

Lemma direct_ready_at_accepted settings Γ t A :
  direct_ready_at settings Γ t A ->
  direct_check_accepted Σ Γ t (direct_check_term settings (trans t) (trans_local Γ)).
Proof.
  pose proof (wfΣ := settings.(direct_complete_environment)).
  intros [[typed _] [B [sB [[[hB [syn _]]] [_ check]]]]] A' s typed' sorted.
  pose proof (c := typing_unique wfΣ _ _ _ _ typed typed').
  apply (check A' s sorted).
  - exact (raise_chain_right Σ (syn_raise_raise syn) c).
  - left. exact (raise_chain _ _ _ _ (chain_sym c)).
Qed.

Lemma direct_ready_rigid settings Γ t A B sB (typed : typing Σ Γ t A)
    (rigid : direct_rigid (trans t) = true) (hB : typing Σ Γ B (tSort sB))
    (run : direct_infer_with settings (trans t) (trans_local Γ) ↦ Some (trans B))
    (raised : Raise Σ Γ B A) (shape : Chain Σ Γ B A + {a & Chain Σ Γ A (tSort a)}) :
  direct_ready_spec settings Γ t A.
Proof.
  pose proof (wfΣ := settings.(direct_complete_environment)).
  pose proof (hInj := settings.(direct_complete_injectivity)).
  pose proof (hNorm := settings.(direct_complete_normalization)).
  pose proof (hComparison := settings.(direct_complete_comparison)).
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (translated := settings.(direct_complete_translation)).
  pose proof (conversion := settings.(direct_complete_conversion)).
  pose proof (wΓ := typing_wf_local typed).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sA hA].
  assert (sortwf : forall a, Chain Σ Γ A (tSort a) -> wf_sort Σ a).
  { intros a cA. destruct (chain_target_sorted_any wfΣ cA sA hA) as [sa ha].
    exact (typing_sort_wf wfΣ ha). }
  exists B, sB. split; [|split; [exact run|]].
  - constructor. split; [exact hB|]. split; [|intros _; exact shape].
    destruct shape as [c|[a cA]]; [exact (syn_chain _ _ _ _ c)|].
    destruct (raise_to_sort wfΣ hNorm hInj wΓ (sortwf a cA) (raise_chain_right Σ raised cA)) as [b [cB lb]].
    exact (syn_sort _ _ _ _ _ _ cB (chain_sym cA) (sortwf a cA) lb).
  - intros P sP hP rBP shapeP.
    unfold direct_check_term. rw direct_check_with_rigid; [exact rigid|].
    eapply (direct_check_raise_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
      Γ B P sB sP _ hB hP rBP); [|exact run].
    destruct shapeP as [rPA|[p cP]]; [|right; exists p; exact (sq cP)].
    destruct shape as [cBA|[a cA]].
    + left. constructor. exact (interpolate_chain wfΣ hNorm hInj hComparison hB hP rBP rPA cBA).
    + right. destruct (raise_to_sort wfΣ hNorm hInj wΓ (sortwf a cA) (raise_chain_right Σ rPA cA)) as [p [cP _]].
      exists p. exact (sq cP).
Qed.

Lemma direct_ready_exact settings Γ t A (typed : typing Σ Γ t A)
    (rigid : direct_rigid (trans t) = true)
    (run : direct_infer_with settings (trans t) (trans_local Γ) ↦ Some (trans A)) :
  direct_ready_spec settings Γ t A.
Proof.
  pose proof (wfΣ := settings.(direct_complete_environment)).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sA hA].
  exact (direct_ready_rigid settings Γ t A A sA typed rigid hA run (raise_refl _ _ _) (inl (chain_nil _ _ _))).
Qed.

Lemma direct_ready_sorted settings Γ t A a (typed : typing Σ Γ t A)
    (rigid : direct_rigid (trans t) = true) (cA : Chain Σ Γ A (tSort a))
    (accepted : direct_inference_accepts Σ Γ t (direct_infer_with settings (trans t) (trans_local Γ))) :
  direct_ready_spec settings Γ t A.
Proof.
  pose proof (wfΣ := settings.(direct_complete_environment)).
  destruct accepted as [A' [B [sB [[[[typed' hB] r]] run]]]].
  exact (direct_ready_rigid settings Γ t A B sB typed rigid hB run
    (raise_chain_right Σ r (typing_unique wfΣ _ _ _ _ typed' typed)) (inr (a; cA))).
Qed.

End Ready.

Definition direct_erasure_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} Σ Γ t (A : term) : Type :=
  forall settings : direct_complete_settings Σ, direct_ready_at settings Γ t A.

Definition direct_complete_judgment {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} Σ Γ (j : judgment) : Type :=
  {s : sort & typing Σ Γ j.(j_typ) (tSort s) * direct_erasure_complete Σ Γ j.(j_typ) (tSort s)} *
  option_default (fun t => direct_erasure_complete Σ Γ t j.(j_typ)) j.(j_term) unit.

Lemma direct_complete_judgment_intro {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ j} :
  lift_typing_conj (typing Σ) (direct_erasure_complete Σ) Γ j -> direct_complete_judgment Σ Γ j.
Proof.
  destruct j as [[t|] A s rel]; intros [term_info [u [type_info conditions]]];
    split; [exists u; exact type_info|exact term_info.2|exists u; exact type_info|exact tt].
Qed.

Section Helpers.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Definition direct_view_with (settings : direct_complete_settings Σ) :=
  @direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance).

Definition direct_check_inputs (settings : direct_complete_settings Σ) Γ (args : list Ast.term) :=
  map (fun a => (direct_view_with settings a, direct_check_term settings a (trans_local Γ))) args.

Lemma direct_arguments_ready {Γ args Δ}
    (typed : ctx_inst (fun Γ t A => typing Σ Γ t A * direct_erasure_complete Σ Γ t A) Γ args Δ)
    (settings : direct_complete_settings Σ) : All (fun a => {A & direct_ready_at settings Γ a A}) args.
Proof.
  induction typed as [|na s A a args Δ [ha ready] tail ih|na s b A args Δ tail ih].
  - constructor.
  - constructor; [exact (A; ready settings)|exact ih].
  - exact ih.
Qed.

Lemma direct_ready_views {Γ args} (settings : direct_complete_settings Σ)
    (ready : All (fun a => {A & direct_ready_at settings Γ a A}) args) :
  map (direct_view_with settings) (map trans args) = map trans args.
Proof. induction ready as [|a args [A [[_ view] _]] _ IH]; cbn; [reflexivity|]. unfold direct_view_with in *. now rw view IH. Qed.

Lemma direct_ready_arguments {Γ args} (settings : direct_complete_settings Σ)
    (ready : All (fun a => {A & direct_ready_at settings Γ a A}) args) :
  All2 (fun a input => trans a = input.1 /\ direct_check_accepted Σ Γ a input.2) args
    (direct_check_inputs settings Γ (map trans args)).
Proof.
  induction ready as [|a args [A ready] _ IH]; cbn; [constructor|].
  constructor; [|exact IH]. split; [symmetry; exact ready.1.2|].
  exact (direct_ready_at_accepted settings Γ a A ready).
Qed.

End Helpers.


(** A redex application checked against [P]: the head is checked against the
    product [S] the last argument's interpolation produces. *)
Lemma direct_redex_check_snoc declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes} valid_sort valid_instance guard raw a Γ P S X
    (shape : application_shape raw) (redex : direct_redex_head (application_head raw) = true)
    (infer_raw : template_direct_infer_terms declarations universes valid_sort valid_instance guard raw Γ ↦ Some X)
    (step : direct_spine_interpolant declarations universes Γ X
      [(direct_cast_view declarations valid_instance a,
        direct_check_with declarations universes valid_instance
          (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ)] P ↦ Some S)
    (base : direct_spine_interpolant declarations universes Γ X [] S ↦ Some S)
    (checked : direct_check_with declarations universes valid_instance
      (template_direct_infer_terms declarations universes valid_sort valid_instance guard) raw Γ S ↦ Some tt) :
  direct_check_with declarations universes valid_instance
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard) (Ast.mkApps raw [a]) Γ P ↦ Some tt.
Proof.
  destruct raw; cbn [application_head direct_redex_head] in redex; try discriminate redex.
  - cbn [Ast.mkApps direct_check_with direct_redex_head]. unfold direct_check_spine.
    eapply direct_bind_some; [exact infer_raw|]. eapply direct_bind_some; [exact step|exact checked].
  - cbn [Ast.mkApps direct_check_with direct_redex_head]. unfold direct_check_spine.
    eapply direct_bind_some; [exact infer_raw|]. eapply direct_bind_some; [exact step|exact checked].
  - destruct shape as [notapp nonempty].
    destruct args as [|a0 args]; [cbn in nonempty; lia|].
    assert (redex' : direct_redex_head raw = true)
      by (destruct raw; cbn in notapp, redex |- *; first [discriminate|exact redex]).
    clear redex. rename redex' into redex.
    cbn [Ast.mkApps direct_check_with] in checked |- *. rw redex in checked |- *.
    destruct (direct_bind_inv _ _ _ checked) as [X0 [inferX0 rest]].
    destruct (direct_bind_inv _ _ _ rest) as [R [interp checkR]].
    assert (headless : direct_saturated declarations raw #|a0 :: args| = false).
    { destruct raw; cbn in redex; try discriminate; reflexivity. }
    cbn [template_direct_infer_terms] in infer_raw. rw notapp headless in infer_raw.
    destruct (direct_spine_reaches _ _ _ _ infer_raw) as [X1 [inferX1 reach]].
    pose proof (direct_hasdef_unique _ _ _ inferX0 inferX1) as e. injection e as <-.
    unfold direct_check_spine.
    eapply direct_bind_some; [exact inferX0|].
    eapply direct_bind_some; [|exact checkR].
    rw map_app.
    refine (direct_spine_interpolant_snoc _ _ _ _ _ _ _ _ _ interp).
    intros Y reachY. rw (direct_reaches_unique _ _ _ _ _ reachY reach). split; [exact step|exact base].
Qed.


Lemma direct_rigid_application raw x (shape : application_shape raw) :
  direct_rigid (Ast.mkApps raw [x]) = negb (direct_redex_head (application_head raw)).
Proof.
  destruct raw; try reflexivity.
  destruct shape as [notapp nonempty]. destruct args as [|y args]; [cbn in nonempty; lia|].
  destruct raw; cbn in notapp |- *; first [discriminate|reflexivity].
Qed.

Lemma direct_rigid_head raw (shape : application_shape raw) :
  direct_redex_head (application_head raw) = false -> direct_rigid raw = true.
Proof.
  intros h. destruct raw; cbn in h |- *; try discriminate; try reflexivity.
  destruct shape as [notapp nonempty]. destruct args as [|y args]; [cbn in nonempty; lia|].
  destruct raw; cbn in notapp, h |- *; first [discriminate|reflexivity].
Qed.

Section ReadyCases.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Ltac ready_fields settings :=
  pose proof (wfΣ := settings.(direct_complete_environment));
  pose proof (hInj := settings.(direct_complete_injectivity));
  pose proof (hNorm := settings.(direct_complete_normalization));
  pose proof (hComparison := settings.(direct_complete_comparison));
  pose proof (hHeads := comparison_neutral_injectivity hComparison);
  pose proof (translated := settings.(direct_complete_translation));
  pose proof (conversion := settings.(direct_complete_conversion)).

Lemma direct_ready_chain (settings : direct_complete_settings Σ) Γ t A B (typed : typing Σ Γ t B) (c : Chain Σ Γ A B) :
  direct_ready_at settings Γ t A -> direct_ready_at settings Γ t B.
Proof.
  intros [[_ view] spec]. split; [split; [exact typed|exact view]|].
  destruct spec as [X [sX [[[hX [syn rig]]] [run check]]]].
  exists X, sX. split; [|split; [exact run|]].
  - constructor. split; [exact hX|]. split; [exact (syn_chain_right syn c)|].
    intros rigid. destruct (rig rigid) as [cXA|[a cA]].
    + left. exact (chain_trans cXA c).
    + right. exists a. exact (chain_trans (chain_sym c) cA).
  - intros P sP hP rXP shape. apply (check P sP hP rXP).
    destruct shape as [rPB|sorted]; [left; exact (raise_chain_right Σ rPB (chain_sym c))|right; exact sorted].
Qed.

Lemma direct_ready_up (settings : direct_complete_settings Σ) Γ A s s' (ws' : wf_sort Σ s') (l : leq_sort (global_ext_constraints Σ) s s')
    (typedUp : typing Σ Γ (tUp s s' A) (tSort s')) :
  direct_ready_at settings Γ A (tSort s) -> direct_ready_at settings Γ (tUp s s' A) (tSort s').
Proof.
  ready_fields settings.
  intros [[typed view] spec].
  pose proof (wΓ := typing_wf_local typed).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [ss hs].
  pose proof (ws := typing_sort_wf wfΣ hs).
  split; [split; [exact typedUp|exact view]|].
  destruct spec as [X [sX [[[hX [syn rig]]] [run check]]]].
  exists X, sX. split; [|split; [exact run|]].
  - constructor. split; [exact hX|]. split; [exact (syn_up wfΣ hNorm hInj wΓ ws ws' l syn)|].
    intros _. right. exists s'. exact (chain_nil _ _ _).
  - intros P sP hP rXP shape. apply (check P sP hP rXP). right.
    destruct shape as [rP|sorted]; [|exact sorted].
    destruct (raise_to_sort wfΣ hNorm hInj wΓ ws' rP) as [p [cP _]]. exists p. exact cP.
Qed.

Lemma direct_ready_typed (settings : direct_complete_settings Σ) Γ t A (typed : typing Σ Γ t A) (rigid : direct_rigid (trans t) = true)
    (view : direct_view_with settings (trans t) = trans t)
    (inferred : exists B, ∥ typing Σ Γ t B ∥ /\
      direct_infer_with settings (trans t) (trans_local Γ) ↦ Some (trans B)) :
  direct_ready_at settings Γ t A.
Proof.
  pose proof (wfΣ := settings.(direct_complete_environment)).
  split; [split; [exact typed|exact view]|].
  destruct inferred as [B [[typedB] run]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedB) as [sB hB].
  pose proof (c := typing_unique wfΣ _ _ _ _ typedB typed).
  exact (direct_ready_rigid settings Γ t A B sB typed rigid hB run (raise_chain _ _ _ _ c) (inl c)).
Qed.

Lemma direct_ready_sorted_at (settings : direct_complete_settings Σ) Γ t A a (typed : typing Σ Γ t A)
    (rigid : direct_rigid (trans t) = true)
    (view : direct_view_with settings (trans t) = trans t) (cA : Chain Σ Γ A (tSort a))
    (accepted : direct_inference_accepts Σ Γ t (direct_infer_with settings (trans t) (trans_local Γ))) :
  direct_ready_at settings Γ t A.
Proof.
  split; [split; [exact typed|exact view]|].
  exact (direct_ready_sorted settings Γ t A a typed rigid cA accepted).
Qed.

Lemma direct_ready_lambda (settings : direct_complete_settings Σ) Γ na A b B sa sb
    (typed : typing Σ Γ (tLambda na sa sb A B b) (tProd na sa sb A B))
    (typedA : typing Σ Γ A (tSort sa)) (sortedB : typing Σ (Γ ,, vass na sa A) B (tSort sb))
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (readyA : direct_ready_at settings Γ A (tSort sa))
    (readyb : direct_ready_at settings (Γ ,, vass na sa A) b B) :
  direct_ready_at settings Γ (tLambda na sa sb A B b) (tProd na sa sb A B).
Proof.
  ready_fields settings.
  pose proof (wΓ := typing_wf_local typedA).
  assert (lt : lift_typing typing Σ Γ (j_vass_s na A sa)).
  { split; [exact tt|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel]. }
  assert (wΓA : wf_local Σ (Γ ,, vass na sa A)) by (constructor; [exact wΓ|exact lt]).
  pose proof (acceptedA := (direct_ready_at_ready settings _ _ _ readyA).2).
  pose proof (viewA := readyA.1.2).
  destruct readyb as [[typedb viewb] specb].
  split; [split; [exact typed|]|].
  { cbn [trans]. unfold direct_view_with in *. cbn [direct_cast_view]. now rw viewA viewb. }
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [la wa]]].
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw (leq_relevance_eq la) rel eqb_refl. }
  destruct specb as [Bb [sBb [[[hBb [synb _]]] [runb checkb]]]].
  exists (tProd na sa sBb A Bb), (Sort.sort_of_product sa sBb).
  split; [|split].
  - constructor. split; [apply type_Prod; [exact lt|exact hBb]|]. split.
    + exact (syn_prod _ _ _ na sa sBb A Bb na sa sb A B (chain_nil _ _ _) (chain_nil _ _ _) synb).
    + cbn. discriminate.
  - unfold direct_infer_with in *. cbn [trans template_direct_infer_terms]. unfold direct_view_with in viewA. rw viewA.
    unfold direct_lambda. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact runb|apply hasdef_ret].
  - intros P sP hP rIP shape.
    assert (hI : typing Σ Γ (tProd na sa sBb A Bb) (tSort (Sort.sort_of_product sa sBb)))
      by (apply type_Prod; [exact lt|exact hBb]).
    destruct shape as [rPA|[p cP]]; cycle 1.
    { exfalso.
      destruct (chain_target_sorted_any wfΣ cP sP hP) as [sp hp].
      pose proof (wp := typing_sort_wf wfΣ hp).
      destruct (raise_to_sort wfΣ hNorm hInj wΓ wp (raise_chain_right Σ rIP cP)) as [a [cIa _]].
      destruct (chain_target_sorted_any wfΣ cIa _ hI) as [sa0 ha0].
      exact (chain_prod_sort_absurd wfΣ hNorm hInj wΓ (typing_sort_wf wfΣ ha0) cIa). }
    destruct (direct_head_whnf wfΣ hInj hHeads hNorm hComparison translated conversion Γ P sP hP)
      as [H [runH [[hH [cPH whH]]]]].
    pose proof (rHA := raise_chain_left Σ (chain_sym cPH) rPA).
    destruct (raise_prod_target wfΣ hNorm hInj hH whH rHA) as [na' [sa1 [sb1 [A' [B' ->]]]]].
    pose proof (rIH := raise_chain_right Σ rIP cPH).
    destruct (inversion_tProd hH) as [ltA' hB'].
    destruct (raise_prod_codomain wfΣ hNorm hInj hH (type_Prod _ _ _ _ _ _ _ lt sortedB) ltac:(constructor; [exact wΓ|exact ltA']) rHA) as [cAA' rB'B].
    destruct (raise_prod_codomain wfΣ hNorm hInj hI hH wΓA rIH) as [_ rBbB'].
    pose proof (tr := normal_ctx_transport_vass_chain wfΣ (na' := na') (s' := sa1) wΓA cAA').
    pose proof (hB'A := transport_typing tr hB').
    pose proof (rB'B' := raise_move_vass wfΣ wΓA cAA' rB'B).
    destruct ltA' as [_ [sA' [hA' _]]].
    destruct (@direct_model_types_total cf gc pc pst Σ _ _ conversion Γ A A' _ _ typedA hA') as [answer [runC iff]].
    pose proof (same := proj2 iff (sq cAA')). subst answer.
    unfold direct_check_term. cbn [trans direct_check_with]. unfold direct_view_with in viewA. rw viewA.
    unfold direct_check_lambda. eapply direct_bind_some; [exact runH|]. cbn [trans].
    eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact runC|].
    exact (checkb B' _ hB'A rBbB' (inl rB'B')).
Qed.
Lemma direct_ready_let (settings : direct_complete_settings Σ) Γ na b A t B sa sb
    (typed : typing Σ Γ (tLetIn na sa b A t B) (B {0 := b}))
    (typedA : typing Σ Γ A (tSort sa)) (sortedB : typing Σ (Γ ,, vdef na sa b A) B (tSort sb))
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (readyA : direct_ready_at settings Γ A (tSort sa))
    (readyb : direct_ready_at settings Γ b A)
    (readyt : direct_ready_at settings (Γ ,, vdef na sa b A) t B) :
  direct_ready_at settings Γ (tLetIn na sa b A t B) (B {0 := b}).
Proof.
  ready_fields settings.
  pose proof (wΓ := typing_wf_local typedA).
  pose proof (typedb := readyb.1.1).
  assert (lt : lift_typing typing Σ Γ (Judge (Some b) A (Some sa) (Some na.(binder_relevance)))).
  { split; [exact typedb|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel]. }
  assert (wΓd : wf_local Σ (Γ ,, vdef na sa b A)) by (constructor; [exact wΓ|exact lt]).
  pose proof (acceptedA := (direct_ready_at_ready settings _ _ _ readyA).2).
  pose proof (acceptedb := direct_ready_at_accepted settings _ _ _ readyb).
  pose proof (viewA := readyA.1.2). pose proof (viewb := readyb.1.2).
  destruct readyt as [[typedt viewt] spect].
  split; [split; [exact typed|]|].
  { cbn [trans]. unfold direct_view_with in *. cbn [direct_cast_view]. now rw viewA viewb viewt. }
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [la wa]]].
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw (leq_relevance_eq la) rel eqb_refl. }
  destruct spect as [Bt [sBt [[[hBt [synt _]]] [runt checkt]]]].
  exists (Bt {0 := b}), sBt.
  split; [|split].
  - constructor. split; [exact (PCUICSubstitution.substitution_let hBt)|]. split.
    + exact (syn_substitution wfΣ (Γ' := [vdef na sa b A]) (Δ := []) (PCUICSubslet.subslet_def_tip typedb) synt).
    + cbn. discriminate.
  - unfold direct_infer_with in *. cbn [trans template_direct_infer_terms]. unfold direct_view_with in viewA, viewb.
    rw viewA viewb.
    unfold direct_let. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact (acceptedb _ _ typedb typedA)|].
    eapply direct_bind_some; [exact runt|]. cbn [trans]. rw trans_subst. apply hasdef_ret.
  - intros P sP hP rIP shape.
    pose proof (hP' := PCUICWeakeningTyp.weakening _ Γ [vdef na sa b A] P (tSort sP) wfΣ wΓd hP).
    pose proof (cBt := zeta_chain wfΣ hBt).
    pose proof (cB := zeta_chain wfΣ sortedB).
    pose proof (rW := raise_weakening wfΣ (Γ' := []) (Γ'' := [vdef na sa b A]) wΓd rIP).
    pose proof (rBtP := raise_chain_left Σ cBt rW).
    unfold direct_check_term. cbn [trans direct_check_with]. unfold direct_view_with in viewA, viewb.
    rw viewA viewb.
    unfold direct_check_let. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact (acceptedb _ _ typedb typedA)|].
    rw -trans_lift.
    apply (checkt (lift0 1 P) sP hP' rBtP).
    destruct shape as [rPB|[p cP]].
    + left. pose proof (rPBW := raise_weakening wfΣ (Γ' := []) (Γ'' := [vdef na sa b A]) wΓd rPB).
      exact (raise_chain_right Σ rPBW (chain_sym cB)).
    + right. exists p. exact (chain_weakening_0 wfΣ (Γ' := [vdef na sa b A]) wΓd cP).
Qed.
Lemma direct_ready_app (settings : direct_complete_settings Σ) Γ f na A B sA sB a
    (typed : typing Σ Γ (tApp na sA sB A B f a) (B {0 := a}))
    (hf : typing Σ Γ f (tProd na sA sB A B)) (ha : typing Σ Γ a A)
    (readyf : direct_ready_at settings Γ f (tProd na sA sB A B))
    (readya : direct_ready_at settings Γ a A) :
  direct_ready_at settings Γ (tApp na sA sB A B f a) (B {0 := a}).
Proof.
  ready_fields settings.
  pose proof (wΓ := typing_wf_local ha).
  pose proof (ordinary := typed_function_ordinary_head wfΣ hInj hHeads hNorm hf na sA sB A B hf).
  pose proof (shape := erased_application_shape f).
  pose proof (accepteda := direct_ready_at_accepted settings _ _ _ readya).
  pose proof (viewa := readya.1.2).
  destruct readyf as [[_ viewf] specf].
  assert (eapp : trans (tApp na sA sB A B f a) = Ast.mkApps (trans f) [trans a]) by reflexivity.
  split; [split; [exact typed|]|].
  { rw eapp. unfold direct_view_with in *.
    rw (direct_view_application _ _ _ _ shape ordinary) viewf viewa. reflexivity. }
  destruct specf as [Bf [sBf [[[hBf [synf rigf]]] [runf checkf]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [sP hP].
  destruct (direct_view_syn wfΣ hInj hHeads hNorm hComparison translated conversion Γ Bf sBf na sA sB A B sP hBf hP synf)
    as [nE [sE [sC [E [C [view [[sH [hH [cBf [cAE synC]]]]]]]]]]].
  destruct (inversion_tProd hH) as [ltE hC].
  destruct ltE as [_ [sE' [hE _]]].
  pose proof (haE := chain_retype wfΣ cAE ha).
  pose proof (hc := accepteda E _ haE hE).
  pose proof (hBres := subst_sorted wfΣ (Γ' := [vass nE sE E]) (Δ := []) (PCUICSubslet.subslet_ass_tip haE) hC).
  pose proof (synres := syn_substitution0 wfΣ haE synC).
  assert (runres : direct_infer_with settings (trans (tApp na sA sB A B f a)) (trans_local Γ) ↦ Some (trans (C {0 := a}))).
  { rw eapp. unfold direct_infer_with in *. unfold direct_view_with in viewa.
    rw (direct_infer_application _ _ _ _ _ _ _ _ shape ordinary) viewa.
    unfold direct_apply, direct_application.
    eapply direct_bind_some; [|rw trans_subst; apply hasdef_ret].
    eapply direct_bind_some; [exact runf|].
    eapply direct_bind_some; [exact view|].
    eapply direct_bind_some; [exact hc|apply hasdef_ret]. }
  destruct (direct_redex_head (application_head (trans f))) eqn:redex.
  - exists (C {0 := a}), sC.
    split; [|split; [exact runres|]].
    + constructor. split; [exact hBres|]. split; [exact synres|].
      rw eapp (direct_rigid_application _ _ shape) redex. discriminate.
    + intros Pt sPt hPt rIP shapeP.
      destruct (direct_spine_step wfΣ hInj hHeads hNorm hComparison translated conversion Γ Bf sBf na sA sB A B sP a
        (direct_check_term settings (trans a) (trans_local Γ)) Pt sPt nE sE sC E C sH hBf hP ha hPt view hH cBf cAE synC hc
        rIP shapeP) as [sPb [Pb [step [[sR [hS [rBfS rSP]]]]]]].
      pose proof (base := direct_base_product wfΣ hInj hHeads hNorm hComparison translated conversion Γ Bf sBf nE sE sPb E Pb sR hBf hS).
      pose proof (checked := checkf _ sR hS rBfS (inl rSP)).
      set ca := direct_check_term settings (trans a) (trans_local Γ) in step.
      rw eapp. unfold direct_check_term, direct_infer_with in *. unfold direct_view_with in viewa.
      rw -viewa in step.
      exact (direct_redex_check_snoc _ _ _ _ _ _ _ _ _ _ _ shape redex runf step base checked).
  - pose proof (rigidf := direct_rigid_head _ shape redex).
    assert (rigid : direct_rigid (trans (tApp na sA sB A B f a)) = true).
    { rw eapp (direct_rigid_application _ _ shape) redex. reflexivity. }
    destruct (rigf rigidf) as [cfP|[s0 cs]].
    + pose proof (cod := PCUICSafeConversionElChains.chain_products_codomains wfΣ hNorm hInj hH (chain_trans (chain_sym cBf) cfP)).
      pose proof (ch := chain_substitution wfΣ (Γ' := [vass nE sE E]) (Δ := []) (PCUICSubslet.subslet_ass_tip haE) cod).
      exact (direct_ready_rigid settings Γ _ _ _ _ typed rigid hBres runres (raise_chain _ _ _ _ ch) (inl ch)).
    + exfalso.
      destruct (chain_target_sorted_any wfΣ cs _ hP) as [s1 hs1].
      exact (chain_prod_sort_absurd wfΣ hNorm hInj wΓ (typing_sort_wf wfΣ hs1) cs).
Qed.
End ReadyCases.

Definition direct_complete_branch_condition {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} Σ Γ ci p ps md id ptm i cd br : Type :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (unit * ((typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 * direct_erasure_complete Σ (Γ ,,, cbty.1) br.(bbody) cbty.2) *
    (typing Σ (Γ ,,, cbty.1) cbty.2 (tSort ps) * direct_erasure_complete Σ (Γ ,,, cbty.1) cbty.2 (tSort ps)))).

Lemma direct_branches_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ ci p md id k cds brs}
    (typed : All2i (direct_complete_branch_condition Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs)
    (settings : direct_complete_settings Σ) :
  All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs *
  All (fun br => {A & direct_ready_at settings (Γ ,,, inst_case_branch_context p br) br.(bbody) A}) brs.
Proof.
  induction typed as [k|k cd br cds brs [cache [unused [[hb body] [hT ty]]]] tail [typed ready]].
  - split; constructor.
  - split.
    + constructor; [|exact typed]. split; [exact cache|]. split; [exact (typing_wf_local hb)|split; assumption].
    + constructor; [|exact ready]. pose proof (one := body settings).
      rw case_branch_type_fst (case_branch_context_eq (p := p) cache) in one. exact (_; one).
Qed.

Lemma direct_recursive_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ Ξ ds}
    (types : All (on_def_type (direct_complete_judgment Σ) Γ) ds)
    (bodies : All (on_def_body (direct_complete_judgment Σ) Ξ Γ) ds)
    (settings : direct_complete_settings Σ) :
  All (fun d => {A & direct_ready_at settings Γ d.(dtype) A}) ds *
  All (fun d => {A & direct_ready_at settings (Γ ,,, Ξ) d.(dbody) A}) ds.
Proof.
  split.
  - eapply All_impl; [exact types|]. intros d [[u [hu ready]] unused]. exact (_; ready settings).
  - eapply All_impl; [exact bodies|]. intros d [unused ready]. exact (_; ready settings).
Qed.

Definition direct_complete_recursive_inputs {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ}
    (settings : direct_complete_settings Σ) Γ (ds : list (TemplateBasicAst.def Ast.term)) : list direct_recursive_input :=
  map (fun d => (TemplateBasicAst.map_def (direct_view_with settings) (direct_view_with settings) d,
    ((fun _ : unit => direct_infer_with settings d.(TemplateBasicAst.dtype) (trans_local Γ)),
     (fun Ξ => direct_check_term settings d.(TemplateBasicAst.dbody) Ξ)))) ds.

Lemma direct_recursive_inputs_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ Ξ ds}
    (settings : direct_complete_settings Σ)
    (types : All (fun d => {A & direct_ready_at settings Γ d.(dtype) A}) ds)
    (bodies : All (fun d => {A & direct_ready_at settings (Γ ,,, Ξ) d.(dbody) A}) ds) :
  let inputs := direct_complete_recursive_inputs settings Γ (map template_erased_definition ds) in
  (direct_recursive_definitions inputs = map template_erased_definition ds) *
  (All2 (fun i d => direct_inference_accepts Σ Γ d.(dtype) (i.2.1 tt)) inputs ds *
   All2 (fun i d => direct_check_accepted Σ (Γ ,,, Ξ) d.(dbody)
     (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs ds).
Proof.
  induction ds as [|d ds ih] in types, bodies |- *.
  - split; [reflexivity|]. split; constructor.
  - depelim types. depelim bodies. destruct (ih types bodies) as [erased [type_ready body_ready]].
    destruct s as [T readyT]. destruct s0 as [U readyU].
    split.
    + cbn [direct_complete_recursive_inputs direct_recursive_definitions map fst].
      unfold direct_recursive_definitions, direct_complete_recursive_inputs in erased.
      rw erased. f_equal.
      unfold TemplateBasicAst.map_def, template_erased_definition. cbn [TemplateBasicAst.dtype TemplateBasicAst.dbody
        TemplateBasicAst.dname TemplateBasicAst.rarg]. unfold direct_view_with. now rw readyT.1.2 readyU.1.2.
    + split; constructor; try assumption.
      * exact (direct_ready_at_ready settings _ _ _ readyT).2.
      * exact (direct_ready_at_accepted settings _ _ _ readyU).
Qed.

Lemma direct_ready_retype {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ}
    (settings : direct_complete_settings Σ) Γ t A B (hA : typing Σ Γ t A) (hB : typing Σ Γ t B) :
  direct_ready_at settings Γ t A -> direct_ready_at settings Γ t B.
Proof.
  exact (direct_ready_chain settings Γ t A B hB
    (typing_unique settings.(direct_complete_environment) Γ t A B hA hB)).
Qed.

Ltac direct_settings :=
  intros settings; pose (config := settings);
  destruct settings as [[wfΣ' hInj retro hNorm hComparison declarations signature_backend backend translated conversion] valid_sort valid_instance sorts instances guard sound complete];
  cbv beta iota zeta delta [direct_complete_model
    direct_model_declarations direct_model_signatures direct_model_backend
    direct_complete_declarations direct_complete_signatures direct_complete_backend
    direct_complete_sort direct_complete_instance direct_complete_guard];
  pose proof (hHeads := comparison_neutral_injectivity hComparison).

Ltac ready_unfold := unfold direct_view_with, direct_infer_with, direct_check_term.

Ltac old_ready h := exact (direct_ready_at_ready _ _ _ _ h).

Lemma direct_erasure_complete_env {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} :
  env_prop direct_erasure_complete direct_complete_judgment (fun _ _ => unit).
Proof.
  apply typing_ind_env.
  - intros Σ wfΣ Γ j hj. exact (direct_complete_judgment_intro hj).
  - intros. exact tt.
  - intros Σ wfΣ Γ hw n decl lookup ready.
    assert (typed : typing Σ Γ (tRel n) (lift0 (S n) decl.(decl_type))) by now apply type_Rel.
    direct_settings.
    apply (direct_ready_typed config Γ _ _ typed eq_refl eq_refl).
    exists (lift0 (S n) decl.(decl_type)). split; [exact (sq typed)|]. ready_unfold.
    cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
    rw nth_error_map lookup. cbn [option_map trans_decl TemplateBasicAst.decl_type].
    rw trans_lift. apply hasdef_ret.
  - intros Σ wfΣ Γ hw s ready valid.
    assert (typed : typing Σ Γ (tSort s) (tSort (Sort.super s))) by now apply type_Sort.
    direct_settings.
    apply (direct_ready_typed config Γ _ _ typed eq_refl eq_refl).
    exists (tSort (Sort.super s)). split; [exact (sq typed)|]. ready_unfold.
    cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer]. cbn [direct_complete_sort]. rw (proj2 (sorts s) valid). apply hasdef_ret.
  - intros Σ wfΣ Γ hw na A B sa sb ready hdecl [[u [hu domain]] unused] hB codomain.
    pose proof hdecl as declaration. destruct hdecl as [unused' [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    pose proof (typed := type_Prod Σ Γ na A B sa sb declaration hB).
    direct_settings.
    destruct (direct_ready_at_ready config _ _ _ (domain config)) as [viewA acceptA].
    destruct (direct_ready_at_ready config _ _ _ (codomain config)) as [viewB acceptB].
    refine (direct_ready_sorted_at config Γ _ _ _ typed eq_refl _ (chain_nil _ _ _) _).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans direct_cast_view]. now rw viewA viewB.
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms]. rw viewA.
      eapply (direct_product_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion Γ na A B sa sb _ _); eassumption.
  - intros Σ wfΣ Γ hw na A b B sa sb ready hdecl [[u [hu domain]] unused] hB codomain hb bodies settings.
    pose proof hdecl as declaration. destruct hdecl as [unused' [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    exact (direct_ready_lambda settings Γ na A b B sa sb (type_Lambda Σ Γ na A b B sa sb declaration hB hb) hA hB rel
      (direct_ready_retype settings Γ A _ _ hu hA (domain settings)) (bodies settings)).
  - intros Σ wfΣ Γ hw na b A t B sa sb ready hdecl [[u [hu domain]] values] hB codomain hb bodies settings.
    pose proof hdecl as declaration. destruct hdecl as [hvalue [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    exact (direct_ready_let settings Γ na b A t B sa sb (type_LetIn Σ Γ na b A t B sa sb declaration hB hb) hA hB rel
      (direct_ready_retype settings Γ A _ _ hu hA (domain settings)) (values settings) (bodies settings)).
  - intros Σ wfΣ Γ hw f na A B sa sb a ready hdecl domain hB codomain hf heads ha arguments settings.
    exact (direct_ready_app settings Γ f na A B sa sb a (type_App Σ Γ f na A B sa sb a hdecl hB hf ha) hf ha
      (heads settings) (arguments settings)).
  - intros Σ wfΣ Γ hw kn u decl global ready declared instance.
    assert (typed : typing Σ Γ (tConst kn u) (decl.(cst_type)@[u])) by (eapply type_Const; eassumption).
    direct_settings.
    apply (direct_ready_typed config Γ _ _ typed eq_refl eq_refl).
    exists (decl.(cst_type)@[u]). split; [exact (sq typed)|]. ready_unfold.
    cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
    exact (direct_constant_complete translated valid_instance instances kn u decl declared instance).
  - intros Σ wfΣ Γ hw ind u args md id declared global ready instance typed. direct_settings.
    pose proof (readyargs := direct_arguments_ready typed config).
    assert (typedargs : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u))).
    { eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1. }
    pose proof (saturated := direct_inductive_saturated wfΣ' translated _ _ _ _ _ _ declared typedargs).
    pose proof (views := direct_ready_views config readyargs).
    pose proof (accepted := direct_inductive_application_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion
      valid_instance instances _ _ _ _ _ _ _ hw declared instance typedargs (direct_ready_arguments config readyargs)).
    pose proof (typedI := type_Ind Σ Γ ind u args md id hw declared instance typedargs).
    apply (direct_ready_typed config Γ _ _ typedI ltac:(destruct args; reflexivity)).
    + ready_unfold. destruct args; cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans map length Ast.mkApps direct_cast_view Ast.isApp direct_global_checked_view];
        cbn [map length] in saturated; unfold direct_global_checked_view; rw saturated; [reflexivity|].
      f_equal. exact views.
    + eexists. split; [exact (sq typedI)|]. ready_unfold.
      destruct args; cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans map length Ast.mkApps template_direct_infer_terms Ast.isApp direct_global_infer];
        cbn [map length] in saturated; try unfold direct_global_infer; rw saturated; exact accepted.
  - intros Σ wfΣ Γ hw ind k u args md id cd declared global ready instance typed. direct_settings.
    pose proof (readyargs := direct_arguments_ready typed config).
    assert (typedargs : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u))).
    { eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1. }
    pose proof (saturated := direct_constructor_saturated wfΣ' translated _ _ _ _ _ _ _ _ declared instance typedargs).
    pose proof (views := direct_ready_views config readyargs).
    pose proof (accepted := direct_constructor_application_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion
      valid_instance instances _ _ _ _ _ _ _ _ _ hw declared instance typedargs (direct_ready_arguments config readyargs)).
    pose proof (typedC := type_Construct Σ Γ ind k u args md id cd hw declared instance typedargs).
    apply (direct_ready_typed config Γ _ _ typedC ltac:(destruct args; reflexivity)).
    + ready_unfold. destruct args; cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans map length Ast.mkApps direct_cast_view Ast.isApp direct_global_checked_view];
        cbn [map length] in saturated; unfold direct_global_checked_view; rw saturated; [reflexivity|].
      f_equal. exact views.
    + eexists. split; [exact (sq typedC)|]. ready_unfold.
      destruct args; cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans map length Ast.mkApps template_direct_infer_terms Ast.isApp direct_global_infer];
        cbn [map length] in saturated; try unfold direct_global_infer; rw saturated; exact accepted.
  - intros Σ wfΣ Γ hw ci p c brs indices ps md id declared global ready npars names predctx
      predicate instance hwPred hret returns pred_ready elimination relevance typed_args hc scrutinees
      finite ptm wfBrs typed_brs eta index_equal sort_equal hresult results.
    subst indices ps. direct_settings.
    assert (typedargs : ctx_inst (typing Σ) Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))).
    { eapply ctx_inst_impl; [exact typed_args|]. intros t A pair. exact pair.1. }
    assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p)).
    { constructor; assumption || reflexivity. }
    destruct (direct_branches_ready typed_brs config) as [typedBranches readyBranches].
    assert (branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs).
    { constructor; assumption. }
    pose proof (allargs := direct_arguments_ready typed_args config).
    destruct (All_app allargs) as [readyparams readyindices].
    pose proof (viewparams := direct_ready_views config readyparams).
    pose proof (viewindices := direct_ready_views config readyindices).
    destruct (direct_ready_at_ready config _ _ _ (returns config)) as [viewreturn acceptreturn].
    destruct (direct_ready_at_ready config _ _ _ (scrutinees config)) as [viewc acceptc].
    assert (viewbranches : map (Ast.map_branch (direct_cast_view declarations valid_instance))
      (map template_erased_branch brs) = map template_erased_branch brs).
    { clear -readyBranches. induction readyBranches; [reflexivity|]. cbn [map]. unfold Ast.map_branch, template_erased_branch. cbn [Ast.bbody Ast.bcontext].
      pose proof (projT2 p0).1.2 as viewx. unfold direct_view_with in viewx.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance] in viewx.
      rw viewx. f_equal. exact IHreadyBranches. }
    assert (source : typing Σ Γ (tCase ci p c brs)
      (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
    { eapply type_Case; eassumption. }
    apply (direct_ready_typed config Γ _ _ source eq_refl).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view
        Ast.map_predicate Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst].
      unfold Ast.map_predicate. cbn [Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst option_map].
      rw viewparams viewindices viewreturn viewc.
      change (Ast.tCase ci (template_erased_predicate p) (trans c)
        (map (Ast.map_branch (direct_cast_view declarations valid_instance)) (map template_erased_branch brs)) = trans (tCase ci p c brs)).
      now rw viewbranches.
    + eexists. split; [exact (sq source)|]. ready_unfold.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard
        trans template_direct_infer_terms Ast.map_predicate Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst].
      unfold Ast.map_predicate. cbn [Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst option_map].
      rw viewparams viewindices viewreturn viewc.
      eapply (direct_case_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion valid_instance instances
        Γ ci p c brs md id); try eassumption.
      * pose proof (arguments := direct_ready_arguments config allargs).
        unfold direct_check_inputs, direct_view_with, direct_check_term in arguments. try rw !map_app. try rw !map_app in arguments. exact arguments.
      * clear -readyBranches. induction readyBranches; [constructor|]. cbn [map]. constructor; [|exact IHreadyBranches].
        split; [|exact (direct_ready_at_accepted _ _ _ _ (projT2 p0))]. cbn [fst]. unfold Ast.map_branch, template_erased_branch. cbn [Ast.bbody Ast.bcontext].
        pose proof (projT2 p0).1.2 as viewx. unfold direct_view_with in viewx. now rw viewx.
  - intros Σ wfΣ Γ hw p c u md id cd pd declared args s global ready instance hc scrutinees
      count typed_args hT types sorts_equal. direct_settings.
    destruct (direct_ready_at_ready config _ _ _ (scrutinees config)) as [viewc acceptc].
    pose proof (typedP := type_Proj Σ Γ p c u md id cd pd args s declared instance hc count
      ltac:(eapply ctx_inst_impl; [exact typed_args|]; intros t A pair; exact pair.1) hT sorts_equal).
    apply (direct_ready_typed config Γ _ _ typedP eq_refl).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view]. now rw viewc.
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard
        trans template_direct_infer_terms]. rw viewc.
      eapply (direct_projection_exact wfΣ' hInj hHeads hNorm hComparison translated conversion Γ p u args s c md id cd pd); eassumption.
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked
      obligations obligations_ready.
    direct_settings.
    destruct (direct_recursive_ready type_ready body_ready config) as [readyTypes readyBodies].
    destruct (direct_recursive_inputs_ready config readyTypes readyBodies) as [erased [acceptedTypes acceptedBodies]].
    pose proof (typedF := type_Fix Σ Γ ds n decl hw guarded lookup types bodies checked obligations).
    apply (direct_ready_typed config Γ _ _ typedF eq_refl).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view].
      f_equal. unfold direct_recursive_definitions, direct_complete_recursive_inputs, direct_view_with in erased.
      rw map_map in erased. exact erased.
    + exists decl.(dtype). split; [exact (sq typedF)|].
      change (direct_recursive declarations (template_universes Σ) guard (trans_local Γ) false
        (direct_complete_recursive_inputs config Γ (map template_erased_definition ds)) n ↦ Some (trans decl.(dtype))).
      eapply (direct_recursive_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion guard complete Γ false _ ds n decl);
        try eassumption.
      split; assumption.
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked.
    direct_settings.
    destruct (direct_recursive_ready type_ready body_ready config) as [readyTypes readyBodies].
    destruct (direct_recursive_inputs_ready config readyTypes readyBodies) as [erased [acceptedTypes acceptedBodies]].
    pose proof (typedF := type_CoFix Σ Γ ds n decl hw guarded lookup types bodies checked).
    apply (direct_ready_typed config Γ _ _ typedF eq_refl).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view].
      f_equal. unfold direct_recursive_definitions, direct_complete_recursive_inputs, direct_view_with in erased.
      rw map_map in erased. exact erased.
    + exists decl.(dtype). split; [exact (sq typedF)|].
      change (direct_recursive declarations (template_universes Σ) guard (trans_local Γ) true
        (direct_complete_recursive_inputs config Γ (map template_erased_definition ds)) n ↦ Some (trans decl.(dtype))).
      eapply (direct_recursive_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion guard complete Γ true _ ds n decl);
        try eassumption.
      split; assumption.
  - intros Σ wfΣ Γ wfΓ p c cd _ hc hd hinv hyps hypsP. direct_settings.
    pose proof (hc' := hc). unfold primitive_constant in hc'.
    pose proof (typedP := type_Prim Σ Γ p c cd wfΓ hc hd hinv hyps).
    destruct p as [tag m]; destruct m as [i|fl|st|a]; cbn in hc'.
    1: { apply (direct_ready_typed config Γ _ _ typedP eq_refl eq_refl).
      exists (prim_type (primInt; primIntModel i) c). split; [exact (sq typedP)|]. ready_unfold.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      try change (trans (tPrim (primInt; primIntModel i))) with (Ast.tInt i). try change (trans_prim trans (primInt; primIntModel i)) with (Ast.tInt i).
      cbn [template_direct_infer_terms template_direct_infer]. unfold direct_scalar_literal.
      try rw template_universes_retroknowledge. rw hc'. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd). rw prim_type_equation_1. apply hasdef_ret. }
    1: { apply (direct_ready_typed config Γ _ _ typedP eq_refl eq_refl).
      exists (prim_type (primFloat; primFloatModel fl) c). split; [exact (sq typedP)|]. ready_unfold.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      try change (trans (tPrim (primFloat; primFloatModel fl))) with (Ast.tFloat fl). try change (trans_prim trans (primFloat; primFloatModel fl)) with (Ast.tFloat fl).
      cbn [template_direct_infer_terms template_direct_infer]. unfold direct_scalar_literal.
      try rw template_universes_retroknowledge. rw hc'. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd). rw prim_type_equation_2. apply hasdef_ret. }
    1: { apply (direct_ready_typed config Γ _ _ typedP eq_refl eq_refl).
      exists (prim_type (primString; primStringModel st) c). split; [exact (sq typedP)|]. ready_unfold.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      try change (trans (tPrim (primString; primStringModel st))) with (Ast.tString st). try change (trans_prim trans (primString; primStringModel st)) with (Ast.tString st).
      cbn [template_direct_infer_terms template_direct_infer]. unfold direct_scalar_literal.
      try rw template_universes_retroknowledge. rw hc'. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd). rw prim_type_equation_3. apply hasdef_ret. }
    depelim hypsP.
    pose proof (viewA := (direct_ready_at_ready config _ _ _ (hty config)).1).
    pose proof (acceptA := direct_ready_at_accepted config _ _ _ (hty config)).
    pose proof (acceptd := direct_ready_at_accepted config _ _ _ (hdef config)).
    pose proof (viewd := (hdef config).1.2).
    unfold direct_view_with in viewd.
    cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard] in viewA, viewd, acceptA, acceptd.
    match type of viewA with ?view _ = _ => assert (viewxs : map view (map trans a.(array_value)) = map trans a.(array_value)) end.
    { induction hvalue as [|x xs px pxs IH]; cbn [map]; [reflexivity|].
      pose proof (e := (px config).1.2). unfold direct_view_with in e. cbn [config direct_complete_model direct_model_declarations direct_complete_declarations direct_complete_instance] in e. rw e IH. reflexivity. }
    apply (direct_ready_typed config Γ _ _ typedP eq_refl).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans].
      change (trans_prim trans (primArray; primArrayModel a)) with (Ast.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type))).
      cbn [direct_cast_view]. rw viewA viewd viewxs. reflexivity.
    + exists (prim_type (primArray; primArrayModel a) c). split; [exact (sq typedP)|]. ready_unfold.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans].
      change (trans_prim trans (primArray; primArrayModel a)) with (Ast.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type))).
      cbn [template_direct_infer_terms]. rw viewA.
      refine (direct_array_literal_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion valid_sort sorts Γ a c cd _ _ _ hc hd hyps acceptA acceptd _).
      clear viewxs. induction hvalue as [|x0 xs0 px0 pxs0 IHw]; cbn [map]; [constructor|]. constructor; [|exact IHw].
      exact (direct_ready_at_accepted config _ _ _ (px0 config)).
  - intros Σ wfΣ Γ hw t A B s ready ht accepted hB types conv settings.
    exact (direct_ready_chain settings Γ t A B (type_Conv Σ Γ t A B s ht hB conv)
      (chain_cons (s; conv) (chain_nil _ _ _)) (accepted settings)).
  - intros Σ wfΣ Γ hw A s s' ready hA readyA ws' l settings.
    exact (direct_ready_up settings Γ A s s' ws' l (type_Up Σ Γ A s s' hA ws' l) (readyA settings)).
  - intros Σ wfΣ Γ hw t A s s' ready ht readyt hA readyA ws' l settings.
    exact (direct_ready_chain settings Γ t A (tUp s s' A) (type_Raise Σ Γ t A s s' ht hA ws' l)
      (chain_raise hA ws' l (chain_nil _ _ _)) (readyt settings)).
  - intros Σ wfΣ Γ hw t A s s' ready ht readyt hA readyA ws' l settings.
    exact (direct_ready_chain settings Γ t (tUp s s' A) A (type_Lower Σ Γ t A s s' ht hA ws' l)
      (chain_lower hA ws' l (chain_nil _ _ _)) (readyt settings)).
Qed.

Theorem template_direct_infer_terms_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  direct_ready settings Γ t.
Proof.
  exact (direct_ready_at_ready settings _ _ _ (env_prop_typing direct_erasure_complete_env Σ
    settings.(direct_complete_environment) Γ t A typed settings)).
Qed.

(** The full readiness: inference returns a sorted type syntactically raising
    to [A], and checking accepts every sorted type between them. *)
Theorem template_direct_terms_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  direct_ready_at settings Γ t A.
Proof.
  exact (env_prop_typing direct_erasure_complete_env Σ settings.(direct_complete_environment)
    Γ t A typed settings).
Qed.


Corollary direct_cast_view_typed_erasure {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  @direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance) (trans t) = trans t.
Proof. exact (template_direct_infer_terms_complete settings typed).1. Qed.

(** The inferred type need not reproduce the source's annotations: it is a
    sorted type that raises to the assigned type (TO_REVIEW 64). *)
Corollary template_direct_infer_terms_complete_conversion {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  exists T s,
    @template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
      settings.(direct_complete_signatures) settings.(direct_complete_backend)
      settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
      (trans t) (trans_local Γ) ↦ Some (trans T) /\
    ∥ typing Σ Γ T (tSort s) ∥ /\ ∥ Raise Σ Γ T A ∥.
Proof.
  destruct (template_direct_terms_ready settings typed) as [_ [T [s [[[sorted [syn _]]] [computed _]]]]].
  exists T, s. split; [exact computed|]. split; [exact (sq sorted)|].
  exact (sq (syn_raise_raise syn)).
Qed.

Section PublicCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard).

Local Definition public_direct_settings : direct_complete_settings Σ := {|
  direct_complete_model := completed_direct_check_model wfΣ hInj hHeads hNorm hComparison declarations translated;
  direct_complete_sort := valid_sort;
  direct_complete_instance := direct_instanceb (global_ext_levels Σ) Σ;
  direct_complete_sorts := sorts;
  direct_complete_instances := direct_instanceb_spec _ _;
  direct_complete_guard := guard;
  direct_complete_guard_sound := sound_guard;
  direct_complete_guard_total := complete_guard
|}.

Theorem infer_template_direct_guarded_complete Γ t A
    (typed : typing Σ Γ t A)
    (certificate : direct_guarded_certificate declarations (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard (trans_local Γ)) :
  exists T s,
    infer_template_direct_guarded declarations (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
      (trans t) (trans_local Γ) certificate = Some (trans T) /\
    ∥ typing Σ Γ T (tSort s) ∥ /\ ∥ Raise Σ Γ T A ∥.
Proof.
  destruct (template_direct_infer_terms_complete_conversion public_direct_settings typed)
    as [T [s [computed spec]]].
  exists T, s. split; [|exact spec].
  unfold infer_template_direct_guarded. match goal with |- value _ ?d = _ => generalize d end. rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). intro h.
  exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
End PublicCompleteness.
