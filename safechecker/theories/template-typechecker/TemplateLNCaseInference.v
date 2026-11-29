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

Definition child_argument check context next delta raw : direct_argument :=
  (raw, direct_check declarations universes context
    (infer_child check raw context next delta)).

Definition infer_application check context next delta head args :=
  match args with
  | [] => p_ret None
  | _ :: _ =>
      if Ast.isApp head then p_ret None
      else direct_spine declarations universes context
        (map (child_argument check context next delta) args)
        (infer_child check head context next delta)
  end.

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

(** The original checker receives the declaration when any part of the
    optional inference declines. *)
Definition infer_with_guard guard context (raw : Ast.term) : partial (option Ast.term) :=
  if case_body raw then
    match R.read_context_from context with
    | Some (next, delta) => infer_open guard fuel raw context next delta
    | None => p_ret None
    end
  else p_ret None.

Definition infer := infer_with_guard None.

Definition check_inferred context expected
    (inferred : partial (option Ast.term)) : partial (option sort) :=
  direct_bind
    (direct_sort declarations universes context (p_ret
      (TemplateLNBinderInference.infer_template declarations valid_sort valid_instance
        fuel context expected)))
    (fun s => if Sort.is_sprop s then p_ret None else direct_bind
      (direct_check declarations universes context inferred expected)
      (fun _ => p_ret (Some s))).

Definition check_with_guard guard context raw expected :=
  check_inferred context expected (infer_with_guard guard context raw).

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
Lemma infer_application_correct fuel check Gamma next delta head args :
  checked_in_context check ->
  TemplateLNTyping.realizes Sigma delta Gamma ->
  C.above next delta ->
  direct_inference_correct (Σ := Sigma) Gamma (Ast.tApp head args)
    (infer_application declarations universes valid_sort valid_instance fuel
      check (trans_local Gamma) next delta head args).
Proof.
  intros correct realized fresh. unfold infer_application.
  destruct args as [|arg rest].
  { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (Ast.isApp head) eqn:canonical.
  { exists None. split; [apply hasdef_ret|exact I]. }
  assert (spine : Ast.mkApps head
    (map fst (map (child_argument declarations universes valid_sort valid_instance
      fuel check (trans_local Gamma) next delta) (arg :: rest))) =
    Ast.tApp head (arg :: rest)).
  { rewrite map_map, map_id. destruct head; cbn [Ast.isApp] in canonical;
      try discriminate; reflexivity. }
  rewrite <- spine.
  apply (direct_spine_correct wfSigma hInj hNorm hComparison environment conversion).
  - now apply infer_child_correct.
  - clear spine. induction (arg :: rest) as [|value values IH]; cbn [map]; constructor; auto.
    apply (direct_check_contract_of wfSigma hInj hNorm hComparison environment conversion).
    now apply infer_child_correct.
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
    |kn u|ind u|ind k u|ci p c brs|p c|defs k|defs k|word|fl|str|u vs default A|ind value];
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
  - destruct guard as [run_guard|]; [|exists None; split; [apply hasdef_ret|exact I]].
    exact (infer_block_correct fuel _ run_guard guard_sound false Gamma next delta defs k IH realized fresh).
  - destruct guard as [run_guard|]; [|exists None; split; [apply hasdef_ret|exact I]].
    exact (infer_block_correct fuel _ run_guard guard_sound true Gamma next delta defs k IH realized fresh).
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
  destruct (case_body raw); [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (R.read_context_from (trans_local Gamma)) as [[next delta]|] eqn:read.
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (R.read_context_from_sound _ _ _ read) as [ordered [fresh erased]].
  apply infer_open_correct; [exact guard_sound| |exact fresh].
  constructor; [exact ordered|symmetry; exact erased|exact local].
Qed.

Theorem infer_correct fuel Gamma raw :
  wf_local Sigma Gamma ->
  direct_inference_correct (Σ := Sigma) Gamma raw
    (infer declarations universes valid_sort valid_instance fuel (trans_local Gamma) raw).
Proof.
  intro local. apply infer_with_guard_correct; [exact I|exact local].
Qed.

Theorem check_inferred_correct fuel Gamma raw expected inferred :
  wf_local Sigma Gamma ->
  direct_inference_correct (Σ := Sigma) Gamma raw inferred ->
  exists result, check_inferred declarations universes valid_sort valid_instance fuel
    (trans_local Gamma) expected inferred ↦ result /\
    match result with
    | None => True
    | Some s => ∥ { subject : term & { carrier : term &
        (Sigma ⨾ Gamma ⊢ carrier : tSort s) *
        (Sigma ⨾ Gamma ⊢ subject : carrier) *
        (trans subject = raw) * (trans carrier = expected) }} ∥
    end.
Proof.
  intros local inferred_correct.
  assert (expected_correct : direct_inference_correct (Σ := Sigma) Gamma expected
    (p_ret (TemplateLNBinderInference.infer_template declarations valid_sort
      valid_instance fuel (trans_local Gamma) expected))).
  { destruct (TemplateLNBinderInference.infer_template declarations valid_sort valid_instance
      fuel (trans_local Gamma) expected) as [A|] eqn:computed.
    - exists (Some A). split; [apply hasdef_ret|].
      eapply TemplateLNBinderInference.infer_template_sound; eauto.
      intros u inst. apply instance_spec.
    - exists None. split; [apply hasdef_ret|exact I]. }
  unfold check_inferred.
  destruct (direct_sort_correct wfSigma hInj hNorm hComparison environment conversion
    _ _ _ expected_correct) as [[s|] [sorted sorted_sound]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct (Sort.is_sprop s) eqn:proof_sort.
  { exists None. split; [|exact I].
    eapply direct_bind_some; [exact sorted|]. rewrite proof_sort. apply hasdef_ret. }
  destruct sorted_sound as [[carrier [typed_carrier erased_carrier]]].
  destruct (direct_check_correct wfSigma hInj hNorm hComparison environment conversion
    _ _ _ _ _ typed_carrier inferred_correct)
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
  apply check_inferred_correct; [exact local|].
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
