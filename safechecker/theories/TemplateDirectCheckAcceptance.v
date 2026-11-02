(* Distributed under the terms of the MIT license. *)
(** * Acceptance of typed inference results

    These compositional lemmas justify the extra premise checks added to a
    reader. Their inference hypotheses are explicit; they do not assert global
    completeness of the structural checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst PCUICConversionBoundary
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete
  PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionTwoContexts TemplateConversionSplitTotality TemplateConversionAgreements
  TemplateDirectCheck TemplateDirectCheckArguments TemplateDirectCheckHeads TemplateDirectCheckSpines TemplateAnnotationSearch.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateStagedEnvironment.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_inference_accepts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} Σ Γ t
    (inferred : partial (option Ast.term)) : Prop :=
  exists T, ∥ typing Σ Γ t T ∥ /\ inferred ↦ Some (trans T).

Section Acceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

(** Faithfulness follows from certified self-comparison; recovery and guard
    invariance are not needed for this proof. *)
Lemma direct_erasure_typing Γ t u A B
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (erased : trans t = trans u) : ∥ typing Σ Γ u A ∥.
Proof using All.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sorted].
  pose proof (self := proj2 (direct_model_conversion_iff conversion (sq left) (sq left) (sq sorted))
    (sq (cumul_Refl typing Σ Γ Conv t A left))).
  pose proof (equivalent := direct_model_conversion_iff conversion (sq left) (sq right) (sq sorted)).
  rw -erased in equivalent.
  destruct (proj1 equivalent self) as [converted].
  exact (sq (cumul_typing wfΣ _ Conv _ _ _ converted).2).
Qed.

Lemma direct_erased_inference_accepts Γ t inferred
    (typed : exists A, ∥ typing Σ Γ t A ∥)
    (successful : exists T, inferred ↦ Some T /\ direct_inference_spec (Σ := Σ) Γ (trans t) (Some T)) :
  direct_inference_accepts Σ Γ t inferred.
Proof using All.
  destruct typed as [A [typed]], successful as [rawT [computed [[u [T [[typedU erased] erasedT]]]]]].
  destruct (direct_erasure_typing _ _ _ _ _ typedU typed erased) as [typedT].
  exists T. split; [exact (sq typedT)|now rw erasedT].
Qed.

Lemma direct_check_accepts Γ t A s inferred
    (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
    (accepted : direct_inference_accepts Σ Γ t inferred) :
  direct_check declarations universes (trans_local Γ) inferred (trans A) ↦ Some tt.
Proof using All.
  destruct accepted as [B [[inferred_type] executed]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred_type) as [r sortedB].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) sortedB) as [sr sortedr].
  pose proof (converted := ComputationalSoundness.typing_types_comparison wfΣ inferred_type typed sortedB).
  pose proof (comparison := proj2 (direct_model_conversion_iff conversion (sq sortedB) (sq sorted) (sq sortedr)) (sq converted)).
  unfold direct_check. eapply direct_bind_some; [exact executed|].
  eapply direct_bind_some; [exact comparison|apply hasdef_ret].
Qed.

Lemma direct_sort_accepts Γ t s inferred
    (typed : typing Σ Γ t (tSort s))
    (accepted : direct_inference_accepts Σ Γ t inferred) :
  exists r, direct_sort declarations universes (trans_local Γ) inferred ↦ Some r /\
    ∥ typing Σ Γ t (tSort r) ∥ /\ compare_sort Σ Conv s r.
Proof using All.
  destruct accepted as [B [[inferred_type] executed]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred_type) as [sb sortedB].
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ B sb sortedB)
    as [H [exposed [[[_ converted] normal]]]].
  pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred_type
    (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
  pose proof (at_sb := conv_retarget (wfΣ := wfΣ) (cumul_Sym typing Σ Γ Conv _ _ _ types) sortedB).
  assert (sort_to_H : cumulSpec0 typing Σ Γ Conv (tSort s) H (tSort sb)).
  { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|now apply cumul_Sym|exact converted]. }
  destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj normal sort_to_H) as [r [shape same]]. subst H.
  exists r. split.
  - unfold direct_sort, direct_head. eapply direct_bind_some; [exact executed|].
    eapply direct_bind_some; [exact exposed|apply hasdef_ret].
  - split; [|exact same].
    apply sq. eapply type_Cumul; [exact inferred_type|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

Lemma direct_arguments_accepts Γ Δ subs args inputs
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ)))
    (typed : ctx_inst (typing Σ) Γ args (subst_telescope subs 0 Δ))
    (accepted : All2 (fun arg input => trans arg = input.1 /\
      direct_inference_accepts Σ Γ arg (input.2 tt)) args inputs) :
  direct_arguments declarations universes (trans_local Γ) (trans_local Δ) (map trans subs) inputs ↦ Some tt.
Proof using All.
  induction Δ as [|[na [b|] A sd] Δ ih] in subs, args, inputs, wfΔ, typed, accepted |- *.
  - cbn [subst_telescope] in typed. depelim typed. depelim accepted. apply hasdef_ret.
  - rw subst_telescope_cons in typed, wfΔ. cbn [map_decl] in typed, wfΔ. depelim typed.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    cbn [trans_local map trans_decl direct_arguments TemplateBasicAst.decl_body TemplateBasicAst.decl_type decl_body decl_type option_map].
    rw -trans_subst.
    pose proof (tail := ih (subst0 subs b :: subs) args inputs wfRest
      ltac:(now rw -subst_app_telescope in typed) accepted).
    exact tail.
  - rw subst_telescope_cons in typed, wfΔ. cbn [map_decl] in typed, wfΔ. depelim typed. depelim accepted.
    destruct a as [erased accepted_head].
    pose proof (sorted := unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2).
    pose proof (wfRest := telescope_argument_context wfΣ wfΔ t0).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [i] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    cbn [trans_local map trans_decl direct_arguments TemplateBasicAst.decl_body TemplateBasicAst.decl_type decl_body decl_type option_map].
    destruct y as [raw infer]. cbn [fst snd] in erased, accepted_head.
    rw -trans_subst. eapply direct_bind_some.
    + exact (direct_check_accepts _ _ _ _ _ t0 sorted accepted_head).
    + pose proof (tail := ih (i :: subs) inst l' wfRest ltac:(now rw -subst_app_telescope in typed) accepted).
      cbn [map] in tail. now rw erased in tail.
Qed.
Context (valid_instance : universes_decl -> Instance.t -> bool)
  (valid_instance_spec : forall univs inst,
    valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst).

Lemma direct_inductive_application_accepts Γ ind inst md id args inputs
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst)))
    (accepted : All2 (fun arg input => trans arg = input.1 /\
      direct_inference_accepts Σ Γ arg (input.2 tt)) args inputs) :
  direct_global_application declarations universes valid_instance (trans_local Γ)
    (Ast.tInd ind inst) inputs ↦ Some (trans (tSort id.(ind_sort)@[inst])).
Proof using All.
  pose proof (lookup := @direct_signature_forward cf Σ declarations signature_backend translated
    ind md id declared).
  cbn [direct_global_application]. rw lookup.
  assert (valid : valid_instance md.(ind_universes) inst = true).
  { now apply valid_instance_spec. }
  rw valid. eapply direct_bind_some.
  - rw direct_signature_telescope_trans.
    pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).1).
    pose proof (checked := direct_arguments_accepts Γ (List.rev (ind_telescope md id inst)) [] args inputs
      ltac:(now rw subst_telescope_empty List.rev_involutive)
      ltac:(now rw subst_telescope_empty) accepted).
    exact checked.
  - apply hasdef_ret.
Qed.

Lemma direct_constructor_application_accepts Γ ind k inst md id cd args inputs
    (wfΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd inst)))
    (accepted : All2 (fun arg input => trans arg = input.1 /\
      direct_inference_accepts Σ Γ arg (input.2 tt)) args inputs) :
  direct_global_application declarations universes valid_instance (trans_local Γ)
    (Ast.tConstruct ind k inst) inputs ↦ Some (trans (cstr_node_type ind md cd inst args)).
Proof using All.
  destruct (direct_declared_constructor translated _ _ _ _ _ declared) as [rmd [block lookup]].
  cbn [direct_global_application]. rw lookup.
  assert (valid : valid_instance rmd.(Ast.Env.ind_universes) inst = true).
  { rw (direct_translated_universes _ _ _ block). now apply valid_instance_spec. }
  rw valid. eapply direct_bind_some.
  - rw (template_constructor_telescope_trans ind md cd rmd inst block consistent).
    pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
    pose proof (checked := direct_arguments_accepts Γ (List.rev (cstr_telescope ind md cd inst)) [] args inputs
      ltac:(now rw subst_telescope_empty List.rev_involutive)
      ltac:(now rw subst_telescope_empty) accepted).
    exact checked.
  - assert (erased : map trans args = map fst inputs).
    { clear -accepted. induction accepted; [reflexivity|]. cbn [map]. now rw (proj1 r) IHaccepted. }
    rw (template_constructor_telescope_trans ind md cd rmd inst block consistent).
    rw direct_telescope_trans -erased.
    rw (direct_constructor_result_trans ind inst md rmd cd args block consistent).
    apply hasdef_ret.
Qed.
End Acceptance.
