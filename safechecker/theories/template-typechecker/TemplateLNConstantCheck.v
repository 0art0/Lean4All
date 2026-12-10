(* Distributed under the terms of the MIT license. *)
(** A positive-only check of a constant's type and body. Its caller supplies
    the already validated environment and universe context. *)
From MetaRocq.Utils Require Import utils.
From Partial Require Import Partial.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPrimitiveFree.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.Export Require TemplateContract.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.SafeChecker Require Import TemplateLNBinderInference TemplateDirectDeclarationCheck
  TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel
  TemplateConversionTwoContexts TemplateLNCaseInference TemplateLNRecursiveInference TemplateLNComplete
  TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness
  TemplateLNKernelTyping TemplateLNKernelReadback TemplateConversionLazyDeltaCorrectness.
From MetaRocq.SafeChecker Require TemplateNatStagedContext TemplateLNKernelConversion.
From Stdlib Require Import List.
Import ListNotations.

Module TemplateLNConstantCheck.

Definition probe_with_cache (use_cache : bool) declarations valid_sort valid_instance fuel relevance
    (raw_type raw_body : Ast.term) : option sort :=
  let check := if use_cache then TemplateLNBinderInference.check_template_cached
               else TemplateLNBinderInference.check_template in
  match check declarations valid_sort valid_instance fuel [] raw_body raw_type with
  | Some s => if eq_relevance (relevance_of_sort s) relevance then Some s else None
  | None => None
  end.

Definition with_fallback_with_cache use_cache declarations valid_sort valid_instance fuel relevance
    raw_type raw_body (reference : unit -> partial (option sort)) : partial (option sort) :=
  match probe_with_cache use_cache declarations valid_sort valid_instance fuel relevance raw_type raw_body with
  | Some s => p_ret (Some s)
  | None => reference tt
  end.

Definition probe := probe_with_cache false.
Definition with_fallback := with_fallback_with_cache false.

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
  (instance_sound : forall u instance,
    valid_instance u instance = true -> consistent_instance_ext Sigma u instance).

Inductive body_evidence relevance raw_type raw_body s : Prop :=
| body_witness (A body : term) :
    lift_typing typing Sigma [] (Judge (Some body) A (Some s) (Some relevance)) ->
    trans A = raw_type -> trans body = raw_body ->
    body_evidence relevance raw_type raw_body s.

Theorem probe_with_cache_sound use_cache fuel relevance raw_type raw_body s :
  probe_with_cache use_cache declarations valid_sort valid_instance fuel relevance raw_type raw_body = Some s ->
  body_evidence relevance raw_type raw_body s.
Proof.
  assert (computed_eq :
    probe_with_cache use_cache declarations valid_sort valid_instance fuel relevance raw_type raw_body =
    probe declarations valid_sort valid_instance fuel relevance raw_type raw_body).
  { destruct use_cache; [|reflexivity]. unfold probe, probe_with_cache.
    now rewrite TemplateLNBinderInference.check_template_cached_spec. }
  rewrite computed_eq. unfold probe, probe_with_cache.
  destruct (TemplateLNBinderInference.check_template declarations valid_sort valid_instance fuel [] raw_body raw_type)
    as [sorted|] eqn:checked; [|discriminate].
  destruct (eq_relevance (relevance_of_sort sorted) relevance) eqn:matched; [|discriminate].
  assert (relevant : relevance_of_sort sorted = relevance).
  { destruct (relevance_of_sort sorted), relevance; cbn in matched; congruence. }
  intros [= <-].
  assert (local : wf_local Sigma []) by constructor.
  destruct (TemplateLNBinderInference.check_template_sound wfSigma hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sort_sound instance_sound fuel [] raw_body raw_type sorted local checked)
    as [[body [A [[[typed_A typed_body] erased_body] erased_A]]]].
  eapply body_witness; [|exact erased_A|exact erased_body].
  exact (typed_body, (sorted; (typed_A, box (conj eq_refl relevant)))).
Qed.

Theorem with_fallback_with_cache_sound use_cache fuel relevance raw_type raw_body reference s :
  (reference tt ↦ Some s -> body_evidence relevance raw_type raw_body s) ->
  with_fallback_with_cache use_cache declarations valid_sort valid_instance fuel relevance raw_type raw_body
    reference ↦ Some s ->
  body_evidence relevance raw_type raw_body s.
Proof.
  intros reference_sound.
  unfold with_fallback_with_cache.
  destruct (probe_with_cache use_cache declarations valid_sort valid_instance fuel relevance raw_type raw_body)
    as [answer|] eqn:computed; [|exact reference_sound].
  intros [ready returned]. specialize (returned ready).
  cbn in returned. inversion returned; subst answer.
  now apply (probe_with_cache_sound use_cache fuel).
Qed.
Definition probe_sound := probe_with_cache_sound false.
Definition with_fallback_sound := with_fallback_with_cache_sound false.
End Soundness.

Definition check_body_attempt (attempt : unit -> partial (option sort))
    relevance (reference : unit -> partial (option sort)) : partial (option sort) :=
  p_bind (attempt tt) (fun result =>
    match result with
    | Some s => if eq_relevance (relevance_of_sort s) relevance
                then p_ret (Some s) else reference tt
    | None => reference tt
    end).

(** Check the inferred type of a relevant lambda against its declared product.
    Bounded inference handles eliminators within the lambda. *)
Definition check_inferred_body declarations universes
    {backend : template_split_driver declarations universes}
    valid_sort valid_instance guard fuel raw_type raw_body :=
  TemplateLNCaseInference.check_inferred declarations universes valid_sort valid_instance
    fuel (Some guard) [] raw_type
    (TemplateLNCaseInference.infer_with_retry declarations universes valid_sort valid_instance
      fuel (Some guard) [] raw_body).

(** Dispatch only on the supported shapes and relevant declared result. *)
Definition check_elimination_body declarations universes
    {backend : template_split_driver declarations universes}
    valid_sort valid_instance guard fuel relevance raw_type raw_body
    (reference : unit -> partial (option sort)) : partial (option sort) :=
  match relevance with
  | Irrelevant => reference tt
  | Relevant =>
      match raw_body with
      | Ast.tFix _ _ | Ast.tCoFix _ _ =>
          check_body_attempt (fun _ =>
            TemplateLNRecursiveInference.check declarations universes
              valid_sort valid_instance fuel guard [] raw_body raw_type) relevance reference
      | _ =>
          if TemplateLNCaseInference.case_body raw_body then
            check_body_attempt (fun _ =>
              TemplateLNCaseInference.check_with_guard declarations universes
                valid_sort valid_instance fuel (Some guard) [] raw_body raw_type) relevance reference
          else
            match raw_body, raw_type, fuel with
            | Ast.tLambda name domain body, Ast.tProd _ _ _, S _ =>
                check_body_attempt (fun _ =>
                  TemplateLNCaseInference.check_lambda declarations universes valid_sort valid_instance
                    fuel (Some guard) [] name domain body raw_type) relevance
                  (fun _ => check_body_attempt (fun _ =>
                    check_inferred_body declarations universes valid_sort valid_instance
                      guard fuel raw_type raw_body) relevance reference)
            | Ast.tLetIn name value domain body, _, S _ =>
                check_body_attempt (fun _ =>
                  TemplateLNCaseInference.check_let declarations universes valid_sort valid_instance
                    fuel (Some guard) [] name value domain body raw_type) relevance reference
            | Ast.tApp _ (_ :: _), _, S _
            | Ast.tProj _ _, _, S _ =>
                check_body_attempt (fun _ =>
                  TemplateLNCaseInference.check_inferred declarations universes
                    valid_sort valid_instance fuel (Some guard) [] raw_type
                    (TemplateLNCaseInference.infer_open_in_context declarations universes
                      valid_sort valid_instance fuel (Some guard) [] raw_body))
                  relevance reference
            | _, _, _ => reference tt
            end
      end
  end.

(** The constant entry uses the same cast view as the reference checker.
    Quotients and declarations without a body go directly to the reference. *)
Definition check_constant_with_cache use_cache declarations universes
    {signatures : direct_signature_backend declarations}
    {backend : template_split_driver declarations universes}
    valid_sort valid_instance guard fuel retro kn (raw : Ast.Env.constant_body) :
    partial (option sort) :=
  let reference (_ : unit) :=
    direct_constant_declaration declarations universes valid_sort valid_instance guard retro kn raw in
  match raw.(Ast.Env.cst_quot), raw.(Ast.Env.cst_body) with
  | None, Some body =>
      let A := direct_cast_view declarations valid_instance raw.(Ast.Env.cst_type) in
      let t := direct_cast_view declarations valid_instance body in
      with_fallback_with_cache use_cache declarations valid_sort valid_instance fuel raw.(Ast.Env.cst_relevance)
        A t (fun _ => check_elimination_body declarations universes valid_sort valid_instance guard fuel
          raw.(Ast.Env.cst_relevance) A t reference)
  | _, _ => reference tt
  end.

Definition check_constant declarations universes
    {signatures : direct_signature_backend declarations}
    {backend : template_split_driver declarations universes} :=
  @check_constant_with_cache false declarations universes signatures backend.

Section ConstantSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma) {retro : RetroknowledgeWellformed Sigma}
  (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma)
  (hComparison : DeclarativeComparisonInjectivity Sigma).
Context {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  {backend : template_split_backend declarations (template_universes Sigma)}
  (environment : direct_environment_contract Sigma declarations signatures)
  (conversion : direct_conversion_contract Sigma declarations backend)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Sigma s)
  (instances : forall u instance,
    valid_instance u instance = true <-> consistent_instance_ext Sigma u instance)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Sigma) guard).

Lemma check_body_attempt_correct relevance raw_type raw_body attempt reference
    (post : option sort -> Prop) :
  (forall s, body_evidence (Sigma := Sigma) relevance raw_type raw_body s -> post (Some s)) ->
  (exists result, reference tt ↦ result /\ post result) ->
  (exists result, attempt tt ↦ result /\
    match result with
    | None => True
    | Some s => ∥ { subject : term & { carrier : term &
        (Sigma ⨾ [] ⊢ carrier : tSort s) *
        (Sigma ⨾ [] ⊢ subject : carrier) *
        (trans subject = raw_body) * (trans carrier = raw_type) }} ∥
    end) ->
  exists result, check_body_attempt attempt relevance reference ↦ result /\ post result.
Proof.
  intros positive fallback [[s|] [computed sound]].
  unfold check_body_attempt.
  - destruct (eq_relevance (relevance_of_sort s) relevance) eqn:relevant.
    + exists (Some s). split.
      { eapply hasdef_bind; [exact computed|].
        cbn beta iota. rewrite relevant. apply hasdef_ret. }
      apply positive.
      destruct sound as [[body [A [[[sorted typed] erased_body] erased_A]]]].
      eapply body_witness; [|exact erased_A|exact erased_body].
      assert (sort_relevance : relevance_of_sort s = relevance).
      { destruct (relevance_of_sort s), relevance; cbn in relevant; congruence. }
      exact (typed, (s; (sorted, box (conj eq_refl sort_relevance)))).
    + destruct fallback as [result [returned evidence]]. exists result. split; [|exact evidence].
      eapply hasdef_bind; [exact computed|].
      cbn beta iota. now rewrite relevant.
  - destruct fallback as [result [returned evidence]]. exists result. split; [|exact evidence].
    eapply hasdef_bind; [exact computed|exact returned].
Qed.

Lemma check_inferred_body_correct fuel raw_type raw_body :
  exists result, check_inferred_body declarations (template_universes Sigma)
    valid_sort valid_instance guard fuel raw_type raw_body ↦ result /\
    match result with
    | None => True
    | Some s => ∥ { subject : term & { carrier : term &
        (Sigma ⨾ [] ⊢ carrier : tSort s) *
        (Sigma ⨾ [] ⊢ subject : carrier) *
        (trans subject = raw_body) * (trans carrier = raw_type) }} ∥
    end.
Proof.
  assert (local : wf_local Sigma []) by constructor.
  unfold check_inferred_body.
  eapply (TemplateLNCaseInference.check_inferred_correct wfSigma hInj hHeads hNorm
    hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
    instances environment conversion fuel (Some guard) [] raw_body raw_type _ guard_sound local).
  now apply (TemplateLNCaseInference.infer_with_retry_correct wfSigma hInj hHeads hNorm
    hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
    instances environment conversion).
Qed.

Lemma check_elimination_body_correct fuel relevance raw_type raw_body reference
    (post : option sort -> Prop) :
  (forall s, body_evidence (Sigma := Sigma) relevance raw_type raw_body s -> post (Some s)) ->
  (exists result, reference tt ↦ result /\ post result) ->
  exists result, check_elimination_body declarations (template_universes Sigma)
    valid_sort valid_instance guard fuel relevance raw_type raw_body reference ↦ result /\ post result.
Proof.
  intros positive fallback. unfold check_elimination_body.
  destruct relevance; [|exact fallback].
  assert (local : wf_local Sigma []) by constructor.
  destruct raw_body as [n|var|ev es|s|v cast A|na A B|na A b|na v A b|f args
    |kn u|ind u|ind k u|ci p c brs|p c|defs k|defs k|word|fl|str|u vs default A|ind value|names payload expansion];
    cbn [TemplateLNCaseInference.case_body]; try exact fallback.
  - destruct (TemplateLNCaseInference.case_body b).
    + eapply check_body_attempt_correct; [exact positive|exact fallback|].
      exact (TemplateLNCaseInference.check_with_guard_correct wfSigma hInj hHeads hNorm
        hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
        instances environment conversion fuel (Some guard) [] _ raw_type guard_sound local).
    + destruct raw_type; try exact fallback.
      destruct fuel; [exact fallback|].
      eapply check_body_attempt_correct; [exact positive| |].
      2: exact (TemplateLNCaseInference.check_lambda_correct wfSigma hInj hHeads hNorm
        hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
        instances environment conversion (S fuel) (Some guard) [] na A b _ guard_sound local).
      eapply check_body_attempt_correct; [exact positive|exact fallback|].
      apply check_inferred_body_correct.
  - destruct (TemplateLNCaseInference.case_body b).
    + eapply check_body_attempt_correct; [exact positive|exact fallback|].
      exact (TemplateLNCaseInference.check_with_guard_correct wfSigma hInj hHeads hNorm
        hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
        instances environment conversion fuel (Some guard) [] _ raw_type guard_sound local).
    + destruct fuel; [exact fallback|].
      eapply check_body_attempt_correct; [exact positive|exact fallback|].
      exact (TemplateLNCaseInference.check_let_correct wfSigma hInj hHeads hNorm
        hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
        instances environment conversion (S fuel) (Some guard) [] na v A b _ guard_sound local).
  - destruct args as [|arg args]; [exact fallback|].
    destruct fuel; [exact fallback|].
    eapply check_body_attempt_correct; [exact positive|exact fallback|].
    eapply (TemplateLNCaseInference.check_inferred_correct wfSigma hInj hHeads hNorm
      hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
      instances environment conversion (S fuel) (Some guard) [] _ raw_type _ guard_sound local).
    now apply (TemplateLNCaseInference.infer_open_in_context_correct
      wfSigma hInj hHeads hNorm hComparison translated valid_sort valid_instance
      (fun s => proj1 (sorts s)) instances environment conversion).
  - destruct (ci_relevance ci); [|exact fallback].
    eapply check_body_attempt_correct; [exact positive|exact fallback|].
    exact (TemplateLNCaseInference.check_with_guard_correct wfSigma hInj hHeads hNorm
      hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
      instances environment conversion fuel (Some guard) [] _ raw_type guard_sound local).
  - destruct fuel; [exact fallback|].
    eapply check_body_attempt_correct; [exact positive|exact fallback|].
    eapply (TemplateLNCaseInference.check_inferred_correct wfSigma hInj hHeads hNorm
      hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
      instances environment conversion (S fuel) (Some guard) [] _ raw_type _ guard_sound local).
    now apply (TemplateLNCaseInference.infer_open_in_context_correct
      wfSigma hInj hHeads hNorm hComparison translated valid_sort valid_instance
      (fun s => proj1 (sorts s)) instances environment conversion).
  - eapply check_body_attempt_correct; [exact positive|exact fallback|].
    exact (TemplateLNRecursiveInference.check_correct wfSigma hInj hHeads hNorm
      hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
      instances environment conversion guard guard_sound fuel [] _ raw_type local).
  - eapply check_body_attempt_correct; [exact positive|exact fallback|].
    exact (TemplateLNRecursiveInference.check_correct wfSigma hInj hHeads hNorm
      hComparison translated valid_sort valid_instance (fun s => proj1 (sorts s))
      instances environment conversion guard guard_sound fuel [] _ raw_type local).
Qed.

Theorem check_constant_with_cache_correct
    (eq_surface : quot_eq_surface Sigma.1 Sigma.1.(retroknowledge).(Retroknowledge.retro_eq))
    use_cache fuel kn raw :
  exists result, check_constant_with_cache use_cache declarations (template_universes Sigma)
    valid_sort valid_instance guard fuel Sigma.1.(retroknowledge) kn raw ↦ result /\
  match result with
  | None => True
  | Some s => ∥ { d : constant_body &
      on_constant_decl (lift_typing typing) Sigma kn d *
      (trans_constant_body d = direct_constant_view declarations valid_instance raw) } ∥
  end.
Proof.
  pose proof (reference :=
    direct_constant_declaration_correct wfSigma hInj hNorm hComparison
      environment conversion valid_sort valid_instance sorts instances guard guard_sound
      eq_surface kn raw).
  unfold check_constant_with_cache.
  destruct raw as [raw_type [raw_body|] univs relevance [quot|] height abbrev opaque];
    cbn [Ast.Env.cst_quot Ast.Env.cst_body Ast.Env.cst_type Ast.Env.cst_relevance] in *;
    try exact reference.
  set (A_raw := direct_cast_view declarations valid_instance raw_type) in *.
  set (t_raw := direct_cast_view declarations valid_instance raw_body) in *.
  assert (accepted : forall s, body_evidence (Sigma := Sigma) relevance A_raw t_raw s ->
    ∥ { d : constant_body &
      on_constant_decl (lift_typing typing) Sigma kn d *
      (trans_constant_body d = direct_constant_view declarations valid_instance
        {| Ast.Env.cst_type := raw_type; Ast.Env.cst_body := Some raw_body;
           Ast.Env.cst_universes := univs; Ast.Env.cst_relevance := relevance;
           Ast.Env.cst_quot := None; Ast.Env.cst_height := height;
           Ast.Env.cst_abbrev := abbrev; Ast.Env.cst_opaque := opaque |}) } ∥).
  { intros s [A body typed erased_A erased_body].
    constructor.
    exists {| cst_type := A; cst_body := Some body; cst_universes := univs;
              cst_relevance := relevance; cst_quot := None; cst_height := height;
              cst_abbrev := abbrev; cst_opaque := opaque |}.
    split.
    - split; [|exact (box I)].
      destruct typed as [value [r [type_A [[equal rel]]]]]. cbn in equal, rel. subst r.
      split; [exact value|]. exists s. split; [exact type_A|].
      constructor; split; [exact I|exact rel].
    - unfold trans_constant_body, direct_constant_view.
      now cbn; rewrite erased_A, erased_body. }
  unfold with_fallback_with_cache.
  destruct (probe_with_cache use_cache declarations valid_sort valid_instance fuel relevance A_raw t_raw)
    as [s|] eqn:computed.
  - exists (Some s). split; [apply hasdef_ret|].
    apply (accepted s).
    exact (probe_with_cache_sound wfSigma hInj hHeads hNorm hComparison translated
      valid_sort valid_instance (fun s => proj1 (sorts s))
      (fun u inst => proj1 (instances u inst)) use_cache fuel relevance _ _ s computed).
  - now apply check_elimination_body_correct.
Qed.
Definition check_constant_correct eq_surface := check_constant_with_cache_correct eq_surface false.
End ConstantSoundness.

(** The staged variant has the same result interface as the current
    constant worker and can be used at its call site after universe checks. *)
Definition check_staged_with_cache use_cache declarations universes valid_sort valid_instance
    guard fuel retro kn raw : partial (option Ast.Env.constant_body) :=
  p_bind (check_constant_with_cache use_cache declarations universes
    (backend := TemplateNatStagedContext.arithmetic_staged_context_driver
      declarations universes valid_sort valid_instance guard)
    valid_sort valid_instance guard fuel retro kn raw)
    (fun result => p_ret (option_map (fun _ =>
      direct_constant_view declarations valid_instance raw) result)).

Definition check_staged_complete declarations universes valid_sort valid_instance guard retro kn raw :
    partial (option Ast.Env.constant_body) :=
  p_bind (TemplateLNComplete.constant declarations universes
    (backend := TemplateNatStagedContext.arithmetic_staged_context_driver
      declarations universes valid_sort valid_instance guard)
    valid_sort valid_instance guard retro kn raw)
    (fun result => match result with
     | Some _ => p_ret (Some (direct_constant_view declarations valid_instance raw))
     | None => p_ret None
     end).

(** Check original declaration casts before returning the cast view. *)
Definition check_encoded_view declarations universes valid_sort valid_instance guard retro kn
    (raw : Ast.Env.constant_body) : partial (option Ast.Env.constant_body) :=
  let check_original := fun _ =>
    TemplateLNKernelTyping.check_cast_declaration_with_policy declarations universes (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only guard)
      valid_sort valid_instance guard [] (Ast.Env.cst_relevance raw)
      (Ast.Env.cst_type raw) (Ast.Env.cst_body raw) in
  let checked :=
    match Ast.Env.cst_quot raw with
    | Some kind =>
      let schema := direct_quot_declaration declarations valid_sort valid_instance retro kn kind raw in
      if TemplateContract.cast_free (Ast.Env.cst_type raw) then p_ret schema
      else match schema with
           | Some _ => check_original tt
           | None => p_ret None
           end
    | None => check_original tt
    end in
  p_bind checked (fun result =>
    p_ret (option_map (fun _ => direct_constant_view declarations valid_instance raw) result)).

Lemma check_encoded_view_accepts declarations universes valid_sort valid_instance guard retro kn raw :
  (match Ast.Env.cst_quot raw with
   | None => True
   | Some kind => exists level,
       direct_quot_declaration declarations valid_sort valid_instance retro kn kind raw = Some level
   end) ->
  (Ast.Env.cst_quot raw = None \/ TemplateContract.cast_free (Ast.Env.cst_type raw) = false ->
   exists level, TemplateLNKernelTyping.check_cast_declaration_with_policy declarations universes
     (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only guard) valid_sort valid_instance guard [] (Ast.Env.cst_relevance raw)
     (Ast.Env.cst_type raw) (Ast.Env.cst_body raw) ↦ Some level) ->
  check_encoded_view declarations universes valid_sort valid_instance guard retro kn raw ↦
    Some (direct_constant_view declarations valid_instance raw).
Proof.
  unfold check_encoded_view.
  destruct (Ast.Env.cst_quot raw) as [kind|].
  - intros [level schema] typed. rewrite schema.
    destruct (TemplateContract.cast_free (Ast.Env.cst_type raw)) eqn:free.
    + eapply hasdef_bind; apply hasdef_ret.
    + destruct (typed (or_intror eq_refl)) as [actual observed].
      eapply hasdef_bind; [exact observed|apply hasdef_ret].
  - intros _ typed. destruct (typed (or_introl eq_refl)) as [level observed].
    eapply hasdef_bind; [exact observed|apply hasdef_ret].
Qed.

Definition check_staged_with_mode (complete use_cache : bool) declarations universes valid_sort valid_instance
    guard fuel retro kn raw :=
  if complete then check_staged_complete declarations universes valid_sort valid_instance guard retro kn raw
  else check_staged_with_cache use_cache declarations universes valid_sort valid_instance guard fuel retro kn raw.

Definition check_staged := check_staged_with_cache false.

Section StagedSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma) {retro : RetroknowledgeWellformed Sigma}
  (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma)
  (hComparison : DeclarativeComparisonInjectivity Sigma).
Context declarations
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Sigma s)
  (instances : forall u instance,
    valid_instance u instance = true <-> consistent_instance_ext Sigma u instance)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Sigma) guard).

Theorem check_encoded_view_sound
    (eq_surface : quot_eq_surface Sigma.1 Sigma.1.(retroknowledge).(Retroknowledge.retro_eq))
    kn raw checked :
  check_encoded_view declarations (template_universes Sigma) valid_sort valid_instance
    guard Sigma.1.(retroknowledge) kn raw ↦ Some checked ->
  (∥ { d : constant_body & on_constant_decl (lift_typing typing) Sigma kn d *
      (trans_constant_body d = checked) } ∥) /\
  checked = direct_constant_view declarations valid_instance raw.
Proof.
  unfold check_encoded_view.
  intros observed.
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ observed)
    as [result [computed returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  destruct result as [s|]; cbn [option_map] in returned; [|discriminate].
  injection returned as <-. split; [|reflexivity].
  destruct raw.(Ast.Env.cst_quot) as [k|] eqn:kind.
  - assert (schema : exists sr, direct_quot_declaration declarations valid_sort valid_instance
        Sigma.1.(retroknowledge) kn k raw = Some sr).
    { destruct (TemplateContract.cast_free (Ast.Env.cst_type raw)).
      - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed. now exists s.
      - destruct (direct_quot_declaration declarations valid_sort valid_instance
          Sigma.1.(retroknowledge) kn k raw) as [sr|].
        + now exists sr.
        + apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed. discriminate. }
    destruct schema as [sr schema].
    eapply (direct_quot_declaration_correct wfSigma); try eassumption.
    exact (completed_direct_environment_contract wfSigma declarations translated).
  - destruct (TemplateLNKernelTyping.check_declaration_with_casts_sound
      wfSigma hInj hHeads hNorm hComparison declarations translated (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only guard) I
      guard guard_sound valid_sort valid_instance
      instances sorts
      [] _ _ _ s localenv_nil computed)
      as [[A [b [typedA [typedb [rel [erasedA erasedb]]]]]]].
    apply sq.
    exists {| cst_type := A; cst_body := b; cst_universes := raw.(Ast.Env.cst_universes);
      cst_relevance := raw.(Ast.Env.cst_relevance); cst_quot := None;
      cst_height := raw.(Ast.Env.cst_height); cst_abbrev := raw.(Ast.Env.cst_abbrev);
      cst_opaque := raw.(Ast.Env.cst_opaque) |}.
    split.
    + split; [|exact (box I)].
      split; [destruct b; [exact typedb|exact tt]|]. exists s. split; [exact typedA|].
      constructor; split; [exact I|exact rel].
    + unfold trans_constant_body, direct_constant_view in *.
      cbn in *. now rewrite erasedA, erasedb, kind.
Qed.

Theorem check_staged_with_cache_correct
    (eq_surface : quot_eq_surface Sigma.1 Sigma.1.(retroknowledge).(Retroknowledge.retro_eq))
    use_cache fuel kn raw :
  exists result, check_staged_with_cache use_cache declarations (template_universes Sigma)
    valid_sort valid_instance guard fuel Sigma.1.(retroknowledge) kn raw ↦ result /\
  match result with
  | None => True
  | Some checked =>
      (∥ { d : constant_body & on_constant_decl (lift_typing typing) Sigma kn d *
          (trans_constant_body d = checked) } ∥) /\
      checked = direct_constant_view declarations valid_instance raw
  end.
Proof.
  pose (model := TemplateNatStagedContext.arithmetic_direct_check_model wfSigma hInj hHeads
    hNorm hComparison declarations translated valid_sort valid_instance sorts instances
    guard guard_sound).
  destruct (check_constant_with_cache_correct wfSigma hInj hHeads hNorm hComparison
    (direct_model_translation model) (direct_model_conversion model)
    translated valid_sort valid_instance sorts instances guard guard_sound eq_surface use_cache fuel kn raw)
    as [[s|] [computed sound]].
  - exists (Some (direct_constant_view declarations valid_instance raw)).
    split; [|now split].
    unfold check_staged_with_cache. eapply hasdef_bind; [exact computed|apply hasdef_ret].
  - exists None. split; [|exact I].
    unfold check_staged_with_cache. eapply hasdef_bind; [exact computed|apply hasdef_ret].
Qed.
Theorem check_staged_with_mode_correct
    (eq_surface : quot_eq_surface Sigma.1 Sigma.1.(retroknowledge).(Retroknowledge.retro_eq))
    complete use_cache fuel kn raw :
  exists result, check_staged_with_mode complete use_cache declarations (template_universes Sigma)
    valid_sort valid_instance guard fuel Sigma.1.(retroknowledge) kn raw ↦ result /\
  match result with
  | None => True
  | Some checked =>
      (∥ { d : constant_body & on_constant_decl (lift_typing typing) Sigma kn d *
          (trans_constant_body d = checked) } ∥) /\
      checked = direct_constant_view declarations valid_instance raw
  end.
Proof.
  destruct complete; [|apply check_staged_with_cache_correct; exact eq_surface].
  pose (model := TemplateNatStagedContext.arithmetic_direct_check_model wfSigma hInj hHeads
    hNorm hComparison declarations translated valid_sort valid_instance sorts instances guard guard_sound).
  destruct (direct_constant_declaration_correct wfSigma hInj hNorm hComparison
    (direct_model_translation model) (direct_model_conversion model)
    valid_sort valid_instance sorts instances guard guard_sound eq_surface kn raw)
    as [[s|] [computed sound]].
  - exists (Some (direct_constant_view declarations valid_instance raw)).
    split; [|now split].
    unfold check_staged_with_mode, check_staged_complete.
    rewrite TemplateLNComplete.constant_agrees.
    eapply hasdef_bind; [exact computed|apply hasdef_ret].
  - exists None. split; [|exact I].
    unfold check_staged_with_mode, check_staged_complete.
    rewrite TemplateLNComplete.constant_agrees.
    eapply hasdef_bind; [exact computed|apply hasdef_ret].
Qed.

Definition check_staged_correct eq_surface := check_staged_with_cache_correct eq_surface false.
End StagedSoundness.

Theorem check_staged_complete_accepts {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (settings : direct_complete_settings Σ)
    (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Σ)) =
      Some settings.(direct_complete_declarations))
    (forward : direct_forward_translation settings) kn d
    (typed : on_constant_decl (lift_typing typing) Σ kn d) :
  check_staged_complete settings.(direct_complete_declarations) (template_universes Σ)
    settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
    Σ.1.(retroknowledge) kn (trans_constant_body d) ↦ Some (trans_constant_body d).
Proof.
  destruct (TemplateNatStagedContext.direct_arithmetic_constant_check_complete
    settings translated forward kn d typed) as [_ accepted].
  unfold check_staged_complete. rewrite TemplateLNComplete.constant_agrees.
  exact accepted.
Qed.

Module C := TemplateLNKernelConversion.TemplateLNKernelConversion.

(** Completeness on translated constants follows from encoded inference for
    ordinary declarations and the shared schema check for quotient primitives. *)
Theorem check_encoded_view_complete {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (settings : direct_complete_settings Σ)
    (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Σ)) =
      Some settings.(direct_complete_declarations))
    (signatures : settings.(direct_complete_signatures) =
      completed_direct_signatures settings.(direct_complete_declarations))
    (certificates : C.ln_certificates_exist (Σ := Σ)
      (declarations := settings.(direct_complete_declarations)))
    (forward : direct_forward_translation settings) kn d
    (typed : on_constant_decl (lift_typing typing) Σ kn d) :
  check_encoded_view settings.(direct_complete_declarations) (template_universes Σ)
    settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
    Σ.1.(retroknowledge) kn (trans_constant_body d) ↦ Some (trans_constant_body d).
Proof.
  destruct (direct_constant_declaration_complete settings forward kn d typed) as [view schema].
  unfold declaration_signatures in view. rewrite signatures in view.
  rewrite <- view at 2.
  apply check_encoded_view_accepts.
  - destruct (Ast.Env.cst_quot (trans_constant_body d)) eqn:quot; [|exact I].
    destruct schema as [s observed]. exists s.
    unfold direct_constant_declaration, declaration_signatures in observed. rewrite signatures, quot in observed.
    now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed.
  - intros [ordinary | casts].
    2: { cbn [trans_constant_body Ast.Env.cst_type] in casts.
         rewrite TemplateLNKernelTyping.translated_term_cast_free in casts. discriminate. }
    destruct typed as [[body [s [sorted [[_ relevant]]]]] _].
    pose (resources := ({|
      TemplateLNKernelTyping.inference_wf := settings.(direct_complete_environment);
      TemplateLNKernelTyping.inference_injectivity := settings.(direct_complete_injectivity);
      TemplateLNKernelTyping.inference_normalization := settings.(direct_complete_normalization);
      TemplateLNKernelTyping.inference_comparison := settings.(direct_complete_comparison);
      TemplateLNKernelTyping.inference_declarations := settings.(direct_complete_declarations);
      TemplateLNKernelTyping.inference_translation := translated;
      TemplateLNKernelTyping.inference_ln_certificates := certificates;
      TemplateLNKernelTyping.inference_valid_sort := settings.(direct_complete_sort);
      TemplateLNKernelTyping.inference_valid_instance := settings.(direct_complete_instance);
      TemplateLNKernelTyping.inference_guard := settings.(direct_complete_guard);
      TemplateLNKernelTyping.inference_guard_sound := settings.(direct_complete_guard_sound);
      TemplateLNKernelTyping.inference_sorts := fun u => proj2 (settings.(direct_complete_sorts) u);
      TemplateLNKernelTyping.inference_instances := fun u i => proj2 (settings.(direct_complete_instances) u i);
      TemplateLNKernelTyping.inference_guards := settings.(direct_complete_guard_total);
      TemplateLNKernelTyping.inference_retro := settings.(direct_complete_retro);
      TemplateLNKernelTyping.inference_sorts_valid := fun u => proj1 (settings.(direct_complete_sorts) u);
      TemplateLNKernelTyping.inference_instances_valid :=
        fun u i => proj1 (settings.(direct_complete_instances) u i)
    |} : TemplateLNKernelTyping.inference_resources Σ)).
    refine (TemplateLNKernelTyping.check_translated_declaration_complete resources []
      d.(cst_type) d.(cst_body) s d.(cst_relevance) sorted _ relevant _ _).
    + destruct (cst_body d); [exact body|exact tt].
    + pose proof (direct_cast_view_typed_erasure settings sorted) as typed_view.
      now rewrite signatures in typed_view.
    + intros b stored. rewrite stored in body.
      pose proof (direct_cast_view_typed_erasure settings body) as typed_view.
      now rewrite signatures in typed_view.
Qed.

End TemplateLNConstantCheck.
