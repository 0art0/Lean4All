(* Distributed under the terms of the MIT license. *)
(** Check a case using the original eliminator metadata. The motive and each
    branch are checked in an extension of the same LN context. *)

From Stdlib Require Import List Lia BinPos.
From MetaRocq.Utils Require Import utils.
From Partial Require Import Partial.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateLNContexts TemplateLNReadback
  TemplateLNTyping TemplateLNReconstruction TemplateLNBinderInference.
Import ListNotations.

Module TemplateLNCaseInference.
Module C := TemplateLNContexts.
Module R := TemplateLNReadback.

(** The eliminator checker passes the extended context. The extra declarations
    are its newest-first prefix. Under [read_branch_context_sound] the older
    suffix is the context that was supplied to the eliminator. *)
Definition read_branch_context next (delta : C.context) (context : Ast.Env.context) :=
  R.read_extension next delta (firstn (length context - length delta) context).

Section Algorithm.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison)
  {backend : template_split_driver declarations universes}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (fuel : nat).

Definition infer_here next delta raw :=
  p_ret (TemplateLNBinderInference.infer_in_context declarations valid_sort
    valid_instance fuel next delta raw).

Definition infer_branch
    (check : Ast.term -> Ast.Env.context -> positive -> C.context -> partial (option Ast.term))
    next delta raw context :=
  match read_branch_context next delta context with
  | Some (last, extension) => check raw context last extension
  | None => p_ret None
  end.

Definition argument context next delta raw : direct_argument :=
  (raw, direct_check declarations universes context (infer_here next delta raw)).

Definition branch check next delta (br : Ast.branch Ast.term) : direct_case_branch :=
  (br, fun context => direct_check declarations universes context
    (infer_branch check next delta br.(Ast.bbody) context)).

Definition infer_case check context next delta ci (p : Ast.predicate Ast.term)
    scrutinee branches : partial (option Ast.term) :=
  match ci.(ci_relevance) with
  | Relevant =>
      direct_case declarations universes valid_instance context ci p scrutinee
        (map (argument context next delta) p.(Ast.pparams))
        (map (argument context next delta)
          (match p.(Ast.pinvert) with Some indices => indices | None => [] end))
        (infer_branch check next delta p.(Ast.preturn))
        (check scrutinee context next delta)
        (map (branch check next delta) branches)
  | Irrelevant => p_ret None
  end.

(** Recognise a relevant case at the end of a leading binder prefix. *)
Fixpoint case_body (raw : Ast.term) : bool :=
  match raw with
  | Ast.tCase ci _ _ _ =>
      match ci.(ci_relevance) with Relevant => true | Irrelevant => false end
  | Ast.tLambda _ _ body | Ast.tLetIn _ _ _ body => case_body body
  | _ => false
  end.

Definition infer_child check raw (context : Ast.Env.context) next delta :=
  if case_body raw then check raw context next delta
  else
    match TemplateLNBinderInference.infer_in_context declarations valid_sort
      valid_instance fuel next delta raw with
    | Some inferred => p_ret (Some inferred)
    | None => check raw context next delta
    end.

Definition inferred_argument infer context raw : direct_argument :=
  (raw, direct_check declarations universes context (infer raw)).

Definition infer_checked_spine infer context head args :=
  match args with
  | [] => p_ret None
  | _ :: _ =>
      if Ast.isApp head then p_ret None
      else direct_spine declarations universes context
        (map (inferred_argument infer context) args) (infer head)
  end.

Definition infer_application check context next delta head args :=
  infer_checked_spine (fun raw => infer_child check raw context next delta)
    context head args.

Definition recursive_callbacks check next delta (d : TemplateBasicAst.def Ast.term) :
    direct_recursive_input :=
  (d, ((fun _ : unit => infer_here next delta d.(TemplateBasicAst.dtype)),
    (fun extended => direct_check declarations universes extended
      (infer_branch (infer_child check) next delta d.(TemplateBasicAst.dbody) extended)))).

Definition infer_block guard check context next delta kind defs index :=
  direct_recursive declarations universes guard context kind
    (map (recursive_callbacks check next delta) defs) index.

Definition infer_open_step guard recurse (raw : Ast.term) context next delta :
    partial (option Ast.term) :=
  match raw with
  | Ast.tProd na A B =>
      direct_product declarations universes context na A (infer_child recurse A context next delta)
        (fun _ => infer_branch (infer_child recurse) next delta B
          (Ast.Env.vass na A :: context))
  | Ast.tLambda na A body =>
      direct_lambda declarations universes context na A (infer_here next delta A)
        (fun _ => infer_branch (infer_child recurse) next delta body
          (Ast.Env.vass na A :: context))
  | Ast.tLetIn na value A body =>
      direct_let declarations universes context na value A (infer_here next delta A)
        (snd (argument context next delta value)) (fun _ =>
          infer_branch (infer_child recurse) next delta body (Ast.Env.vdef na value A :: context))
  | Ast.tApp head args => infer_application recurse context next delta head args
  | Ast.tCase ci p scrutinee branches =>
      infer_case (infer_child recurse) context next delta ci p scrutinee branches
  | Ast.tProj projection receiver =>
      direct_projection declarations universes context projection receiver
        (infer_child recurse receiver context next delta)
  | Ast.tFix defs index =>
      match guard with
      | Some guard => infer_block guard recurse context next delta false defs index
      | None => p_ret None
      end
  | Ast.tCoFix defs index =>
      match guard with
      | Some guard => infer_block guard recurse context next delta true defs index
      | None => p_ret None
      end
  | _ => p_ret None
  end.

(** The budget bounds descent through nested cases and binder prefixes.
    Each sibling is checked against its original reference context. *)
Fixpoint infer_open guard (budget : nat) (raw : Ast.term) context next delta :
    partial (option Ast.term) :=
  match budget with
  | 0 => p_ret None
  | S remaining => infer_open_step guard (infer_open guard remaining) raw context next delta
  end.

Lemma infer_open_zero guard raw context next delta :
  infer_open guard 0 raw context next delta = p_ret None.
Proof. reflexivity. Qed.

Lemma infer_open_next guard remaining raw context next delta :
  infer_open guard (S remaining) raw context next delta =
    infer_open_step guard (infer_open guard remaining) raw context next delta.
Proof. reflexivity. Qed.

Definition infer_relative context index : partial (option Ast.term) :=
  p_ret (option_map (fun decl =>
    TemplateSyntaxSharing.shared_lift0 (S index) decl.(TemplateBasicAst.decl_type))
    (nth_error context index)).

(** Check local application spines when a declaration in the original
    context cannot be represented in the locally nameless syntax. *)
Fixpoint infer_local_spine budget context (raw : Ast.term) : partial (option Ast.term) :=
  match raw with
  | Ast.tRel index => infer_relative context index
  | Ast.tApp head args =>
      match budget with
      | 0 => p_ret None
      | S remaining => infer_checked_spine (infer_local_spine remaining context)
          context head args
      end
  | _ => p_ret None
  end.

Definition infer_open_in_context guard context raw : partial (option Ast.term) :=
  match R.read_context_from context with
  | Some (next, delta) => infer_open guard fuel raw context next delta
  | None => infer_local_spine fuel context raw
  end.

(** The original checker receives the declaration when optional inference declines. *)
Definition infer_with_guard guard context (raw : Ast.term) : partial (option Ast.term) :=
  if case_body raw then infer_open_in_context guard context raw else p_ret None.

Definition infer := infer_with_guard None.

Definition infer_with_retry guard context raw : partial (option Ast.term) :=
  match R.read_context_from context with
  | Some (next, delta) =>
      match TemplateLNBinderInference.infer_in_context declarations valid_sort valid_instance
        fuel next delta raw with
      | Some inferred => p_ret (Some inferred)
      | None =>
          match raw with
          | Ast.tRel index => infer_relative context index
          | _ => infer_open guard fuel raw context next delta
          end
      end
  | None => infer_local_spine fuel context raw
  end.

Lemma infer_with_retry_spec guard context raw :
  infer_with_retry guard context raw =
    match TemplateLNBinderInference.infer_template declarations valid_sort valid_instance
      fuel context raw with
    | Some inferred => p_ret (Some inferred)
    | None =>
        match raw with
        | Ast.tRel index => infer_relative context index
        | _ => infer_open_in_context guard context raw
        end
    end.
Proof.
  unfold infer_with_retry, TemplateLNBinderInference.infer_template, infer_open_in_context.
  destruct (R.read_context_from context) as [[next delta]|]; cbn [R.then_read].
  - destruct (TemplateLNBinderInference.infer_in_context declarations valid_sort valid_instance
      fuel next delta raw); [reflexivity|now destruct raw].
  - now destruct raw, fuel.
Qed.

Definition check_sorted guard context expected
    (check : Ast.term -> partial (option unit)) : partial (option sort) :=
  direct_bind
    (direct_sort declarations universes context (infer_with_retry guard context expected))
    (fun s => if Sort.is_sprop s then p_ret None else direct_bind
      (check expected) (fun _ => p_ret (Some s))).

Definition check_inferred guard context expected
    (inferred : partial (option Ast.term)) : partial (option sort) :=
  check_sorted guard context expected (direct_check declarations universes context inferred).

Definition check_by_inference guard context raw :=
  direct_check declarations universes context (infer_with_retry guard context raw).

Fixpoint check_binders budget guard context raw expected : partial (option unit) :=
  match budget with
  | 0 => check_by_inference guard context raw expected
  | S remaining =>
      match raw with
      | Ast.tLambda name domain body =>
          direct_check_lambda declarations universes context name domain
            (infer_with_retry guard context domain)
            (fun extended codomain => check_binders remaining guard extended body codomain)
            (check_by_inference guard context raw) expected
      | Ast.tLetIn name value domain body =>
          direct_check_let declarations universes context name value domain
            (infer_with_retry guard context domain)
            (check_by_inference guard context value)
            (fun extended lifted => check_binders remaining guard extended body lifted) expected
      | _ => check_by_inference guard context raw expected
      end
  end.

Definition check_lambda guard context name domain body expected :=
  check_sorted guard context expected (check_binders (S fuel) guard context (Ast.tLambda name domain body)).

Definition check_let guard context name value domain body expected :=
  check_sorted guard context expected
    (check_binders (S fuel) guard context (Ast.tLetIn name value domain body)).

Definition check_with_guard guard context raw expected :=
  check_inferred guard context expected (infer_with_guard guard context raw).

Definition check := check_with_guard None.

End Algorithm.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma)
  (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma)
  (hComparison : DeclarativeComparisonInjectivity Sigma).
Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sort_sound : forall s, valid_sort s = true -> wf_sort Sigma s)
  (instance_spec : forall u inst,
    valid_instance u inst = true <-> consistent_instance_ext Sigma u inst).
Context {signatures : direct_signature_backend declarations}
  {backend : template_split_backend declarations (template_universes Sigma)}
  (environment : direct_environment_contract Sigma declarations signatures)
  (conversion : direct_conversion_contract Sigma declarations backend).
Local Abbreviation universes := (template_universes Sigma).

Lemma read_branch_context_sound next delta Gamma Delta last extended :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  C.above next delta -> wf_local Sigma (Gamma ,,, Delta) ->
  read_branch_context next delta (trans_local (Gamma ,,, Delta)) =
    Some (last, extended) ->
  ∥ TemplateLNTyping.realizes Sigma extended (Gamma ,,, Delta) * C.above last extended ∥.
Proof.
  intros realized fresh local read.
  assert (prefix : firstn (length (trans_local (Gamma ,,, Delta)) - length delta)
      (trans_local (Gamma ,,, Delta)) = trans_local Delta).
  { unfold trans_local, app_context. rewrite map_app, length_app.
    pose proof (TemplateLNTyping.erased_context _ _ _ realized) as erased.
    change (map trans_decl Gamma = C.close_context delta) in erased.
    rewrite erased, C.close_context_length, Nat.add_sub.
    rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r. }
  unfold read_branch_context in read. rewrite prefix in read.
  constructor. split.
  - exact (TemplateLNReconstruction.realizes_read_extension Sigma delta Gamma Delta
      next last extended realized fresh local read).
  - destruct (R.read_extension_sound _ _ _ _ _
      (TemplateLNTyping.ordered_context _ _ _ realized) fresh read)
      as [_ [_ [_ [_ [above _]]]]].
    exact above.
Qed.

Lemma infer_here_correct fuel next delta Gamma raw :
  TemplateLNTyping.realizes Sigma delta Gamma -> C.above next delta ->
  direct_inference_correct (Σ := Sigma) Gamma raw
    (infer_here declarations valid_sort valid_instance fuel next delta raw).
Proof.
  intros realized fresh.
  unfold infer_here.
  destruct (TemplateLNBinderInference.infer_in_context declarations valid_sort valid_instance
    fuel next delta raw) as [result|] eqn:inferred.
  - exists (Some result). split; [apply hasdef_ret|].
    eapply TemplateLNBinderInference.infer_in_context_sound; eauto.
    intros u inst; apply instance_spec.
  - exists None. split; [apply hasdef_ret|exact I].
Qed.

Definition checked_in_context
    (check : Ast.term -> Ast.Env.context -> positive -> C.context -> partial (option Ast.term)) :=
  forall Gamma next delta raw,
    TemplateLNTyping.realizes Sigma delta Gamma -> C.above next delta ->
    direct_inference_correct (Σ := Sigma) Gamma raw (check raw (trans_local Gamma) next delta).

Lemma infer_child_correct fuel check :
  checked_in_context check ->
  checked_in_context (infer_child declarations valid_sort valid_instance fuel check).
Proof.
  intros correct Gamma next delta raw realized fresh. unfold infer_child.
  destruct (case_body raw); [now apply correct|].
  destruct (TemplateLNBinderInference.infer_in_context declarations valid_sort valid_instance
    fuel next delta raw) as [inferred|] eqn:selected; [|now apply correct].
  exists (Some inferred). split; [apply hasdef_ret|].
  eapply TemplateLNBinderInference.infer_in_context_sound; eauto.
  intros u inst. apply instance_spec.
Qed.

Lemma infer_branch_correct check next delta Gamma Delta raw :
  checked_in_context check ->
  TemplateLNTyping.realizes Sigma delta Gamma -> C.above next delta ->
  wf_local Sigma (Gamma ,,, Delta) ->
  direct_inference_correct (Σ := Sigma) (Gamma ,,, Delta) raw
    (infer_branch check next delta raw
      (trans_local (Gamma ,,, Delta))).
Proof.
  intros correct realized fresh local. unfold infer_branch.
  destruct (read_branch_context next delta (trans_local (Gamma ,,, Delta)))
    as [[last extended]|] eqn:read.
  - destruct (read_branch_context_sound _ _ _ _ _ _ realized fresh local read)
      as [[extended_realized extended_fresh]].
    now apply correct.
  - exists None. split; [apply hasdef_ret|exact I].
Qed.

Lemma infer_case_correct fuel check Gamma next delta ci p c brs :
  checked_in_context check ->
  TemplateLNTyping.realizes Sigma delta Gamma ->
  C.above next delta ->
  direct_inference_correct (Σ := Sigma) Gamma (Ast.tCase ci p c brs)
    (infer_case declarations universes valid_sort valid_instance fuel check
      (trans_local Gamma) next delta ci p c brs).
Proof.
  intros correct realized fresh.
  pose proof (TemplateLNTyping.wellformed_context _ _ _ realized) as local.
  unfold infer_case.
  destruct (ci_relevance ci); [|exists None; split; [apply hasdef_ret|exact I]].
  (* [direct_case_correct] describes its raw case by the branch callback list. *)
  assert (branch_terms : map fst
    (map (branch declarations universes check next delta) brs) = brs).
  { rewrite map_map. apply map_id. }
  rewrite <- branch_terms at 1.
  eapply (direct_case_correct wfSigma hInj hNorm hComparison environment
    conversion valid_instance instance_spec); [exact local| | | | | |].
  - rewrite map_map. apply map_id.
  - intros inversion inverted. rewrite inverted, map_map. apply map_id.
  - rewrite <- map_app. induction (Ast.pparams p ++
        match Ast.pinvert p with Some indices => indices | None => [] end).
    + constructor.
    + constructor; auto.
      apply (direct_check_contract_of wfSigma hInj hNorm hComparison environment conversion).
      now apply infer_here_correct.
  - intros Delta wfDelta. now apply infer_branch_correct.
  - now apply correct.
  - clear branch_terms. induction brs as [|br rest IH]; cbn; constructor; auto.
    intros Delta wfDelta.
    apply (direct_check_contract_of wfSigma hInj hNorm hComparison environment conversion).
    now apply infer_branch_correct.
Qed.
Lemma infer_checked_spine_correct infer Gamma head args :
  (forall raw, direct_inference_correct (Σ := Sigma) Gamma raw (infer raw)) ->
  direct_inference_correct (Σ := Sigma) Gamma (Ast.tApp head args)
    (infer_checked_spine declarations universes infer (trans_local Gamma) head args).
Proof.
  intro correct. unfold infer_checked_spine.
  destruct args as [|arg rest].
  { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (Ast.isApp head) eqn:canonical.
  { exists None. split; [apply hasdef_ret|exact I]. }
  assert (spine : Ast.mkApps head
    (map fst (map (inferred_argument declarations universes infer
      (trans_local Gamma)) (arg :: rest))) = Ast.tApp head (arg :: rest)).
  { rewrite map_map, map_id. destruct head; cbn [Ast.isApp] in canonical;
      try discriminate; reflexivity. }
  rewrite <- spine.
  apply (direct_spine_correct wfSigma hInj hNorm hComparison environment conversion).
  - apply correct.
  - clear spine. induction (arg :: rest) as [|value values IH]; cbn [map]; constructor; auto.
    apply (direct_check_contract_of wfSigma hInj hNorm hComparison environment conversion).
    apply correct.
Qed.

Lemma infer_application_correct fuel check Gamma next delta head args :
  checked_in_context check ->
  TemplateLNTyping.realizes Sigma delta Gamma ->
  C.above next delta ->
  direct_inference_correct (Σ := Sigma) Gamma (Ast.tApp head args)
    (infer_application declarations universes valid_sort valid_instance fuel
      check (trans_local Gamma) next delta head args).
Proof.
  intros correct realized fresh. unfold infer_application.
  apply infer_checked_spine_correct. intros raw. now apply infer_child_correct.
Qed.

Lemma infer_block_correct fuel check guard
    (guard_sound : direct_recursive_guard_spec (Σ := Sigma) guard) (kind : bool) Gamma next delta defs index :
  checked_in_context check ->
  TemplateLNTyping.realizes Sigma delta Gamma -> C.above next delta ->
  direct_inference_correct (Σ := Sigma) Gamma
    (if kind then Ast.tCoFix defs index else Ast.tFix defs index)
    (infer_block declarations universes valid_sort valid_instance fuel guard
      check (trans_local Gamma) next delta kind defs index).
Proof.
  intros correct realized fresh. unfold infer_block.
  pose proof (TemplateLNTyping.wellformed_context _ _ _ realized) as local.
  assert (same : direct_recursive_definitions
    (map (recursive_callbacks declarations universes valid_sort valid_instance fuel
      check next delta) defs) = defs).
  { unfold direct_recursive_definitions. rewrite map_map. apply map_id. }
  destruct kind; rewrite <- same at 1.
  all: apply (direct_recursive_correct wfSigma hInj hNorm hComparison environment conversion
    guard guard_sound); [exact local| |].
  all: clear same.
  all: try (induction defs as [|d defs IH]; cbn [map]; constructor; auto;
    eapply infer_here_correct; eassumption).
  all: intros extension extended.
  all: induction defs as [|d defs IH]; cbn [map]; constructor; auto.
  all: apply (direct_check_contract_of wfSigma hInj hNorm hComparison environment conversion).
  all: eapply infer_branch_correct; [|exact realized|exact fresh|exact extended].
  all: now apply infer_child_correct.
Qed.

Lemma infer_open_correct fuel guard budget :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  checked_in_context (infer_open declarations universes valid_sort valid_instance fuel guard budget).
Proof.
  intro guard_sound. induction budget as [|remaining IH].
  { intros Gamma next delta raw realized fresh. exists None. split; [apply hasdef_ret|exact I]. }
  intros Gamma next delta raw realized fresh.
  pose proof (TemplateLNTyping.wellformed_context _ _ _ realized) as local.
  destruct raw as [n|var|ev es|s|v cast A|na A B|na A b|na v A b|f args
    |kn u|ind u|ind k u|ci p c brs|p c|defs k|defs k|word|fl|str|u vs default A|ind value|names payload expansion];
    cbn [infer_open infer_open_step]; try (exists None; split; [apply hasdef_ret|exact I]).
  - eapply (direct_product_correct wfSigma hInj hNorm hComparison environment conversion).
    + now apply infer_child_correct.
    + intros sa carrier sorted erased relevant. subst A.
      assert (extended : wf_local Sigma (Gamma ,, vass na sa carrier)).
      { apply All_local_env_snoc; [exact local|].
        exact (tt, (sa; (sorted, box (conj eq_refl relevant)))). }
      apply (infer_branch_correct _ next delta Gamma [vass na sa carrier] B);
        try assumption; now apply infer_child_correct.
  - eapply (direct_lambda_correct wfSigma hInj hNorm hComparison environment conversion).
    + now apply infer_here_correct.
    + intros sa carrier sorted erased relevant. subst A.
      assert (extended : wf_local Sigma (Gamma ,, vass na sa carrier)).
      { apply All_local_env_snoc; [exact local|].
        exact (tt, (sa; (sorted, box (conj eq_refl relevant)))). }
      apply (infer_branch_correct _ next delta Gamma [vass na sa carrier] b);
        try assumption; now apply infer_child_correct.
  - eapply (direct_let_correct wfSigma hInj hNorm hComparison environment conversion).
    + now apply infer_here_correct.
    + apply (direct_check_contract_of wfSigma hInj hNorm hComparison environment conversion).
      now apply infer_here_correct.
    + intros sa value carrier sorted typed erased_A erased_value relevant. subst A v.
      assert (extended : wf_local Sigma (Gamma ,, vdef na sa value carrier)).
      { apply All_local_env_snoc; [exact local|].
        exact (typed, (sa; (sorted, box (conj eq_refl relevant)))). }
      apply (infer_branch_correct _ next delta Gamma [vdef na sa value carrier] b);
        try assumption; now apply infer_child_correct.
  - now apply infer_application_correct.
  - apply infer_case_correct; [now apply infer_child_correct|assumption|assumption].
  - eapply (direct_projection_correct wfSigma hInj hNorm hComparison environment conversion).
    now apply infer_child_correct.
  - destruct guard as [run_guard|]; [|exists None; split; [apply hasdef_ret|exact I]].
    exact (infer_block_correct fuel _ run_guard guard_sound false Gamma next delta defs k IH realized fresh).
  - destruct guard as [run_guard|]; [|exists None; split; [apply hasdef_ret|exact I]].
    exact (infer_block_correct fuel _ run_guard guard_sound true Gamma next delta defs k IH realized fresh).
Qed.

Lemma infer_relative_correct Gamma index :
  wf_local Sigma Gamma ->
  direct_inference_correct (Σ := Sigma) Gamma (Ast.tRel index)
    (infer_relative (trans_local Gamma) index).
Proof.
  intro local.
  unfold infer_relative, trans_local. rewrite nth_error_map.
  destruct (nth_error Gamma index) as [decl|] eqn:found.
  + exists (Some (Ast.lift0 (S index) (trans decl.(decl_type)))).
    split; [apply hasdef_ret|]. apply sq.
    exists (tRel index), (lift0 (S index) decl.(decl_type)).
    split; [split; [eapply type_Rel; eauto using wf_local_c_of_wf_local|reflexivity]|].
    apply TemplateConversionFoundations.TemplateConversionTranslation.trans_lift.
  + exists None. split; [apply hasdef_ret|exact I].
Qed.

Lemma infer_local_spine_correct budget Gamma raw :
  wf_local Sigma Gamma ->
  direct_inference_correct (Σ := Sigma) Gamma raw
    (infer_local_spine declarations universes budget (trans_local Gamma) raw).
Proof.
  intro local. induction budget as [|budget IH] in raw |- *;
    destruct raw; cbn [infer_local_spine];
    try solve [apply infer_relative_correct; exact local |
               exists None; split; [apply hasdef_ret|exact I]].
  now apply infer_checked_spine_correct.
Qed.

Lemma infer_open_in_context_correct fuel guard Gamma raw :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  wf_local Sigma Gamma ->
  direct_inference_correct (Σ := Sigma) Gamma raw
    (infer_open_in_context declarations universes valid_sort valid_instance fuel guard
      (trans_local Gamma) raw).
Proof.
  intros guard_sound local. unfold infer_open_in_context.
  destruct (R.read_context_from (trans_local Gamma)) as [[next delta]|] eqn:read.
  2: now apply infer_local_spine_correct.
  destruct (R.read_context_from_sound _ _ _ read) as [ordered [fresh erased]].
  apply infer_open_correct; [exact guard_sound| |exact fresh].
  constructor; [exact ordered|symmetry; exact erased|exact local].
Qed.

Theorem infer_with_guard_correct fuel guard Gamma raw :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  wf_local Sigma Gamma ->
  direct_inference_correct (Σ := Sigma) Gamma raw
    (infer_with_guard declarations universes valid_sort valid_instance fuel guard
      (trans_local Gamma) raw).
Proof.
  intros guard_sound local. unfold infer_with_guard.
  destruct (case_body raw); [now apply infer_open_in_context_correct|].
  exists None. split; [apply hasdef_ret|exact I].
Qed.

Theorem infer_correct fuel Gamma raw :
  wf_local Sigma Gamma ->
  direct_inference_correct (Σ := Sigma) Gamma raw
    (infer declarations universes valid_sort valid_instance fuel (trans_local Gamma) raw).
Proof.
  intro local. apply infer_with_guard_correct; [exact I|exact local].
Qed.

Lemma infer_with_retry_correct fuel guard Gamma raw :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  wf_local Sigma Gamma ->
  direct_inference_correct (Σ := Sigma) Gamma raw
    (infer_with_retry declarations universes valid_sort valid_instance fuel guard
      (trans_local Gamma) raw).
Proof.
  intros guard_sound local. rewrite infer_with_retry_spec.
  destruct (TemplateLNBinderInference.infer_template declarations valid_sort valid_instance
    fuel (trans_local Gamma) raw) as [A|] eqn:computed.
  - exists (Some A). split; [apply hasdef_ret|].
    eapply TemplateLNBinderInference.infer_template_sound; eauto.
    intros u inst. apply instance_spec.
  - destruct raw; try solve [now apply infer_open_in_context_correct].
    now apply infer_relative_correct.
Qed.

Theorem check_sorted_correct fuel guard Gamma raw expected check :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  wf_local Sigma Gamma ->
  direct_check_contract (Σ := Sigma) Gamma raw check ->
  exists result, check_sorted declarations universes valid_sort valid_instance fuel
    guard (trans_local Gamma) expected check ↦ result /\
    match result with
    | None => True
    | Some s => ∥ { subject : term & { carrier : term &
        (Sigma ⨾ Gamma ⊢ carrier : tSort s) *
        (Sigma ⨾ Gamma ⊢ subject : carrier) *
        (trans subject = raw) * (trans carrier = expected) }} ∥
    end.
Proof.
  intros guard_sound local check_correct.
  pose proof (infer_with_retry_correct fuel guard Gamma expected guard_sound local) as expected_correct.
  unfold check_sorted.
  destruct (direct_sort_correct wfSigma hInj hNorm hComparison environment conversion
    _ _ _ expected_correct) as [[s|] [sorted sorted_sound]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct (Sort.is_sprop s) eqn:proof_sort.
  { exists None. split; [|exact I].
    eapply direct_bind_some; [exact sorted|]. rewrite proof_sort. apply hasdef_ret. }
  destruct sorted_sound as [[carrier [typed_carrier erased_carrier]]].
  destruct (check_correct _ _ typed_carrier)
    as [[[]|] [checked checked_sound]].
  - exists (Some s). split.
    + eapply direct_bind_some; [exact sorted|]. rewrite proof_sort.
      eapply direct_bind_some; [now rewrite <- erased_carrier|apply hasdef_ret].
    + destruct checked_sound as [[subject [typed_subject erased_subject]]].
      constructor. exists subject, carrier. exact (((typed_carrier, typed_subject), erased_subject), erased_carrier).
  - exists None. split; [|exact I].
    eapply direct_bind_some; [exact sorted|].
    rewrite proof_sort. apply direct_bind_none. now rewrite <- erased_carrier.
Qed.
Theorem check_inferred_correct fuel guard Gamma raw expected inferred :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  wf_local Sigma Gamma ->
  direct_inference_correct (Σ := Sigma) Gamma raw inferred ->
  exists result, check_inferred declarations universes valid_sort valid_instance fuel
    guard (trans_local Gamma) expected inferred ↦ result /\
    match result with
    | None => True
    | Some s => ∥ { subject : term & { carrier : term &
        (Sigma ⨾ Gamma ⊢ carrier : tSort s) *
        (Sigma ⨾ Gamma ⊢ subject : carrier) *
        (trans subject = raw) * (trans carrier = expected) }} ∥
    end.
Proof.
  intros guard_sound local inferred_correct.
  apply check_sorted_correct; try assumption.
  now apply (direct_check_contract_of wfSigma hInj hNorm hComparison environment conversion).
Qed.

Lemma check_by_inference_correct fuel guard Gamma raw :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  wf_local Sigma Gamma ->
  direct_check_contract (Σ := Sigma) Gamma raw
    (check_by_inference declarations universes valid_sort valid_instance fuel guard (trans_local Gamma) raw).
Proof.
  intros guard_sound local. unfold check_by_inference.
  apply (direct_check_contract_of wfSigma hInj hNorm hComparison environment conversion).
  now apply infer_with_retry_correct.
Qed.

Lemma check_binders_correct fuel budget guard :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  forall Gamma raw,
    wf_local Sigma Gamma ->
    direct_check_contract (Σ := Sigma) Gamma raw
      (check_binders declarations universes valid_sort valid_instance fuel budget guard (trans_local Gamma) raw).
Proof.
  intros guard_sound. induction budget as [|remaining IH]; intros Gamma raw local.
  - now apply check_by_inference_correct.
  - intros expected s sorted.
    destruct raw; cbn [check_binders];
      try solve [now apply (check_by_inference_correct fuel guard Gamma _ guard_sound local expected s sorted)].
    + eapply direct_check_lambda_correct; try eassumption.
      * now apply infer_with_retry_correct.
      * intros sd D typed erased relevant. apply IH.
        apply All_local_env_snoc; [exact local|].
        split; [exact tt|]. exists sd. split; [exact typed|].
        constructor. exact (conj eq_refl relevant).
      * now apply check_by_inference_correct.
    + eapply direct_check_let_correct; try eassumption.
      * now apply infer_with_retry_correct.
      * now apply check_by_inference_correct.
      * intros sd v D typedD typedV erasedD erasedV relevant. apply IH.
        apply All_local_env_snoc; [exact local|].
        split; [exact typedV|]. exists sd. split; [exact typedD|].
        constructor. exact (conj eq_refl relevant).
Qed.

Theorem check_lambda_correct fuel guard Gamma name domain body expected :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  wf_local Sigma Gamma ->
  exists result, check_lambda declarations universes valid_sort valid_instance fuel
    guard (trans_local Gamma) name domain body expected ↦ result /\
    match result with
    | None => True
    | Some s => ∥ { subject : term & { carrier : term &
        (Sigma ⨾ Gamma ⊢ carrier : tSort s) *
        (Sigma ⨾ Gamma ⊢ subject : carrier) *
        (trans subject = Ast.tLambda name domain body) * (trans carrier = expected) }} ∥
    end.
Proof.
  intros guard_sound local. unfold check_lambda.
  apply check_sorted_correct; try assumption.
  now apply check_binders_correct.
Qed.

Theorem check_let_correct fuel guard Gamma name value domain body expected :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  wf_local Sigma Gamma ->
  exists result, check_let declarations universes valid_sort valid_instance fuel
    guard (trans_local Gamma) name value domain body expected ↦ result /\
    match result with
    | None => True
    | Some s => ∥ { subject : term & { carrier : term &
        (Sigma ⨾ Gamma ⊢ carrier : tSort s) *
        (Sigma ⨾ Gamma ⊢ subject : carrier) *
        (trans subject = Ast.tLetIn name value domain body) * (trans carrier = expected) }} ∥
    end.
Proof.
  intros guard_sound local. unfold check_let.
  apply check_sorted_correct; try assumption.
  now apply check_binders_correct.
Qed.

Theorem check_with_guard_correct fuel guard Gamma raw expected :
  (match guard with
   | Some run_guard => direct_recursive_guard_spec (Σ := Sigma) run_guard
   | None => True
   end) ->
  wf_local Sigma Gamma ->
  exists result, check_with_guard declarations universes valid_sort valid_instance fuel guard
    (trans_local Gamma) raw expected ↦ result /\
    match result with
    | None => True
    | Some s => ∥ { subject : term & { carrier : term &
        (Sigma ⨾ Gamma ⊢ carrier : tSort s) *
        (Sigma ⨾ Gamma ⊢ subject : carrier) *
        (trans subject = raw) * (trans carrier = expected) }} ∥
    end.
Proof.
  intros guard_sound local. unfold check_with_guard.
  apply check_inferred_correct; [exact guard_sound|exact local|].
  now apply infer_with_guard_correct.
Qed.
Theorem check_correct fuel Gamma raw expected :
  wf_local Sigma Gamma ->
  exists result, check declarations universes valid_sort valid_instance fuel
    (trans_local Gamma) raw expected ↦ result /\
    match result with
    | None => True
    | Some s => ∥ { subject : term & { carrier : term &
        (Sigma ⨾ Gamma ⊢ carrier : tSort s) *
        (Sigma ⨾ Gamma ⊢ subject : carrier) *
        (trans subject = raw) * (trans carrier = expected) }} ∥
    end.
Proof.
  intro local. apply check_with_guard_correct; [exact I|exact local].
Qed.
End Soundness.
End TemplateLNCaseInference.
