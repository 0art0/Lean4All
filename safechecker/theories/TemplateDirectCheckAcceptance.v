(* Distributed under the terms of the MIT license. *)
(** * Acceptance of typed inference results

    These compositional lemmas justify the extra premise checks added to a
    reader. Their inference hypotheses are explicit; they do not assert global
    completeness of the structural checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst PCUICConversionBoundary
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete
  PCUICComputationalNormalSound PCUICChainCollapse PCUICRaiseJoin PCUICArityRaise PCUICErasureNormalDeterminism.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionTwoContexts TemplateConversionSplitTotality TemplateConversionAgreements
  TemplateDirectCheck TemplateDirectCheckArguments TemplateDirectCheckHeads TemplateDirectCheckSpines TemplateAnnotationSearch TemplateConversionSimulations.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateStagedEnvironment.
From MetaRocq.SafeChecker Require TemplateConversionSplitInferred.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.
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

Lemma direct_check_accepts Γ t A s inferred
    (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
    (accepted : direct_inference_accepts Σ Γ t inferred) :
  direct_check declarations universes (trans_local Γ) inferred (trans A) ↦ Some tt.
Proof using All.
  destruct accepted as [B [[inferred_type] executed]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred_type) as [r sortedB].
  destruct (direct_head_total wfΣ hInj hNorm hComparison translated conversion _ _ _ sortedB)
    as [HB [exposedB [[typedHB convB]]]].
  destruct (direct_head_total wfΣ hInj hNorm hComparison translated conversion _ _ _ sorted)
    as [HA [exposedA [[typedHA convA]]]].
  pose proof (chBA := typing_unique wfΣ _ _ _ _ inferred_type typed).
  unfold direct_check. eapply direct_bind_some; [exact executed|].
  eapply direct_bind_some; [exact exposedB|].
  eapply direct_bind_some; [exact exposedA|].
  assert (generic : direct_bind (infer_template_backend_conversion declarations universes
      (trans_local Γ) (trans B) (trans A)) (fun answer => p_ret (if answer then Some tt else None)) ↦ Some tt).
  { destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
      sortedB sorted) as [answer [compared agrees]].
    rewrite (proj2 agrees (sq chBA)) in compared.
    eapply direct_bind_some; [exact compared|apply hasdef_ret]. }
  destruct (trans HB) eqn:eb; try exact generic.
  destruct (trans HA) eqn:ea; try exact generic.
  apply template_trans_sort_inv in eb, ea.
  pose proof (cB := chain_trans (chain_cons (r; convB) (chain_nil Σ Γ HB))
    (direct_chain_surface_core Γ HB r typedHB)).
  pose proof (cA := chain_trans (chain_cons (s; convA) (chain_nil Σ Γ HA))
    (direct_chain_surface_core Γ HA s typedHA)).
  rewrite eb in cB. rewrite ea in cA.
  pose proof (cs := chain_trans (chain_trans (chain_sym cB) chBA) cA).
  destruct (source_surface_core_typing_sort typedHB) as [sb hb]. rewrite eb in hb.
  pose proof (e := PCUICArityRaise.chain_sorts wfΣ hNorm hInj (typing_wf_local hb)
    (typing_sort_wf wfΣ hb) cs).
  rewrite (TemplateConversionSplitInferred.TemplateConversionTwoContextsInferredTotal.template_sort_leq_complete _ _ (eq_leq_sort _ _ e)).
  apply hasdef_ret.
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
    as [H [exposed [[[typedH converted] normal]]]].
  pose proof (ch := PCUICConversionChain.chain_trans
    (typing_unique wfΣ _ _ _ _ typed inferred_type)
    (PCUICConversionChain.chain_cons (sb; converted) (PCUICConversionChain.chain_nil Σ Γ H))).
  pose proof (chc := PCUICConversionChain.chain_trans ch (PCUICRaiseJoin.lift_core_chain typedH)).
  destruct (PCUICRaiseJoin.lift_core_typing typedH) as [s1 h1].
  destruct (PCUICErasureNormalDeterminism.whnf_lift_core normal) as [wh1 nu1].
  pose proof (cls := PCUICRaiseJoin.chain_to_sort_head wfΣ hNorm hInj h1 wh1 nu1
    (PCUICConversionChain.chain_sym chc)).
  destruct (PCUICChainCollapse.lift_core H) eqn:core; try discriminate cls.
  match type of core with _ = tSort ?x => rename x into s0 end.
  assert (shape : trans H = Ast.tSort s0).
  { transitivity (trans (PCUICChainCollapse.lift_core H)); [now destruct H|now rewrite core]. }
  assert (typedR : typing Σ Γ t (tSort s0)).
  { rewrite -(template_trans_sort_inv _ _ shape).
    eapply typing_source_surface_core; [|exact typedH].
    eapply type_Conv; [exact inferred_type|exact typedH|exact converted]. }
  exists s0. split.
  - unfold direct_sort, direct_head. eapply direct_bind_some; [exact executed|].
    eapply direct_bind_some; [exact exposed|rewrite shape; apply hasdef_ret].
  - split; [exact (sq typedR)|].
    eapply PCUICArityRaise.chain_sorts; [exact wfΣ|exact hNorm|exact hInj|exact (typing_wf_local typed)
      |exact (typing_wf_sort wfΣ typed)|].
    exact (typing_unique wfΣ _ _ _ _ typed typedR).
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
