(* Distributed under the terms of the MIT license. *)
(** * Checked casts and global heads throughout direct Template inference

    Cast targets and operands are checked recursively. Checked Template
    views enter inferred types and contexts, preserving exact erasures for
    every conversion and head-exposure call. Annotated terms occur only in
    proofs. Subject soundness is stated up to [template_adaptation]. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateBidirectional TemplateDirectCheck TemplateDirectCheckCase TemplateDirectCheckHeads TemplateDirectCheckSpines TemplateDirectCheckProjection TemplateDirectCheckRecursive.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_cast declarations universes
    `{backend : template_split_backend declarations universes} Γ A
    (declared_type : partial (option Ast.term))
    (operand : Ast.term -> partial (option unit)) : partial (option Ast.term) :=
  direct_bind (direct_sort declarations universes Γ declared_type) (fun _ =>
    direct_bind (operand A) (fun _ =>
      p_ret (Some A))).

(** Only checked subterms are inserted into inferred types and local
    contexts. This view removes casts and eta expands declared global heads
    at those insertion points; the checker still visits the original terms,
    including every cast target. Only Template syntax is constructed.
    Unsupported syntax is left unchanged. *)
Fixpoint direct_cast_view declarations
    `{signature_backend : direct_signature_backend declarations} valid_instance (raw : Ast.term) : Ast.term :=
  match raw with
  | Ast.tCast t _ _ => direct_cast_view declarations valid_instance t
  | Ast.tProd na A B => Ast.tProd na
      (direct_cast_view declarations valid_instance A) (direct_cast_view declarations valid_instance B)
  | Ast.tLambda na A b => Ast.tLambda na
      (direct_cast_view declarations valid_instance A) (direct_cast_view declarations valid_instance b)
  | Ast.tLetIn na b A t =>
      Ast.tLetIn na (direct_cast_view declarations valid_instance b)
        (direct_cast_view declarations valid_instance A) (direct_cast_view declarations valid_instance t)
  | Ast.tApp f args =>
      if Ast.isApp f then raw else
      match args with
      | [] => raw
      | _ :: _ => Ast.mkApps
          (if direct_saturated declarations f #|args| then f else direct_cast_view declarations valid_instance f)
          (map (direct_cast_view declarations valid_instance) args)
      end
  | Ast.tCase ci p c brs => Ast.tCase ci
      (Ast.map_predicate (fun u => u) (direct_cast_view declarations valid_instance)
        (direct_cast_view declarations valid_instance) p)
      (direct_cast_view declarations valid_instance c)
      (map (Ast.map_branch (direct_cast_view declarations valid_instance)) brs)
  | Ast.tFix ds n => Ast.tFix (map (fun d => TemplateBasicAst.map_def
      (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance) d) ds) n
  | Ast.tCoFix ds n => Ast.tCoFix (map (fun d => TemplateBasicAst.map_def
      (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance) d) ds) n
  | Ast.tProj p c => Ast.tProj p (direct_cast_view declarations valid_instance c)
  | Ast.tArray u xs d A => Ast.tArray u
      (map (direct_cast_view declarations valid_instance) xs)
      (direct_cast_view declarations valid_instance d) (direct_cast_view declarations valid_instance A)
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ => direct_global_checked_view declarations valid_instance raw
  | _ => raw
  end.

(** Checking is term directed and never eta expands (TO_REVIEW note 63).
    A checked abstraction pushes under the binder: its annotation is
    converted with the domain of the expected type, whose codomain checks
    the body. A checked let checks its bound term against its annotation and
    its body against the weakened expected type. Every other checked term
    is inferred and compared by [direct_check]. The inference is a
    parameter, instantiated below by the inference it is mutually
    recursive with; it is only called on subterms of the checked term. *)
(** Heads whose applications the checker treats as redexes: their
    spine is checked against interpolated types (notes 62 and 65). *)
Definition direct_redex_head (f : Ast.term) : bool :=
  match f with
  | Ast.tLambda _ _ _ | Ast.tLetIn _ _ _ _ => true
  | _ => false
  end.

Lemma direct_redex_head_view declarations `{signature_backend : direct_signature_backend declarations}
    valid_instance f a rest :
  direct_redex_head f = true ->
  direct_cast_view declarations valid_instance (Ast.tApp f (a :: rest)) =
  Ast.mkApps (direct_cast_view declarations valid_instance f)
    (map (direct_cast_view declarations valid_instance) (a :: rest)).
Proof. destruct f; cbn; congruence. Qed.

Fixpoint direct_check_with declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes} valid_instance
    (infer : Ast.term -> Ast.Env.context -> partial (option Ast.term))
    (raw : Ast.term) (Γ : Ast.Env.context) (A : Ast.term) {struct raw} : partial (option unit) :=
  match raw with
  | Ast.tLambda na D b =>
      direct_check_lambda declarations universes Γ na (direct_cast_view declarations valid_instance D)
        (infer D Γ) (fun Γ' B => direct_check_with declarations universes valid_instance infer b Γ' B)
        (fun A => direct_check declarations universes Γ (infer raw Γ) A) A
  | Ast.tLetIn na b D t =>
      direct_check_let declarations universes Γ na (direct_cast_view declarations valid_instance b)
        (direct_cast_view declarations valid_instance D) (infer D Γ)
        (direct_check_with declarations universes valid_instance infer b Γ)
        (fun Γ' A => direct_check_with declarations universes valid_instance infer t Γ' A) A
  | Ast.tApp f args =>
      match direct_redex_head f, args with
      | true, _ :: _ =>
          direct_check_spine declarations universes Γ (infer f Γ)
            (map (fun a => (direct_cast_view declarations valid_instance a,
              direct_check_with declarations universes valid_instance infer a Γ)) args)
            (direct_check_with declarations universes valid_instance infer f Γ) A
      | _, _ => direct_check declarations universes Γ (infer raw Γ) A
      end
  | _ => direct_check declarations universes Γ (infer raw Γ) A
  end.

Fixpoint template_direct_infer_terms declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes} valid_sort valid_instance guard
    (raw : Ast.term) (Γ : Ast.Env.context) {struct raw} : partial (option Ast.term) :=
  match raw with
  | Ast.tCast t _ A =>
      direct_cast declarations universes Γ (direct_cast_view declarations valid_instance A)
        (template_direct_infer_terms declarations universes valid_sort valid_instance guard A Γ)
        (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) t Γ)
  | Ast.tProd na A B =>
      direct_product declarations universes Γ na (direct_cast_view declarations valid_instance A)
        (template_direct_infer_terms declarations universes valid_sort valid_instance guard A Γ)
        (fun _ => template_direct_infer_terms declarations universes valid_sort valid_instance guard B
          (Ast.Env.vass na (direct_cast_view declarations valid_instance A) :: Γ))
  | Ast.tLambda na A b =>
      direct_lambda declarations universes Γ na (direct_cast_view declarations valid_instance A)
        (template_direct_infer_terms declarations universes valid_sort valid_instance guard A Γ)
        (fun _ => template_direct_infer_terms declarations universes valid_sort valid_instance guard b
          (Ast.Env.vass na (direct_cast_view declarations valid_instance A) :: Γ))
  | Ast.tLetIn na b A t =>
      direct_let declarations universes Γ na
        (direct_cast_view declarations valid_instance b) (direct_cast_view declarations valid_instance A)
        (template_direct_infer_terms declarations universes valid_sort valid_instance guard A Γ)
        (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) b Γ)
        (fun _ => template_direct_infer_terms declarations universes valid_sort valid_instance guard t
          (Ast.Env.vdef na (direct_cast_view declarations valid_instance b)
            (direct_cast_view declarations valid_instance A) :: Γ))
  | Ast.tApp f args =>
      if Ast.isApp f then p_ret None else
      match args with
      | [] => p_ret None
      | _ :: _ => if direct_saturated declarations f #|args| then
          direct_global_application declarations universes valid_instance Γ f
            (map (fun a => (direct_cast_view declarations valid_instance a,
              direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ)) args)
        else direct_spine declarations universes Γ
          (map (fun a => (direct_cast_view declarations valid_instance a,
            direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ)) args)
          (template_direct_infer_terms declarations universes valid_sort valid_instance guard f Γ)
      end
  | Ast.tCase ci p c brs => direct_case declarations universes valid_instance Γ ci
      (Ast.map_predicate (fun u => u) (direct_cast_view declarations valid_instance)
        (direct_cast_view declarations valid_instance) p)
      (direct_cast_view declarations valid_instance c)
      (map (fun a => (direct_cast_view declarations valid_instance a,
        direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ)) p.(Ast.pparams))
      (match p.(Ast.pinvert) with
       | Some indices => map (fun a => (direct_cast_view declarations valid_instance a,
           direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ)) indices
       | None => [] end)
      (fun Ξ => template_direct_infer_terms declarations universes valid_sort valid_instance guard p.(Ast.preturn) Ξ)
      (template_direct_infer_terms declarations universes valid_sort valid_instance guard c Γ)
      (map (fun b => (Ast.map_branch (direct_cast_view declarations valid_instance) b,
        fun Ξ => direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) b.(Ast.bbody) Ξ)) brs)
  | Ast.tFix ds n =>
      direct_recursive declarations universes guard Γ false
        (map (fun d => (TemplateBasicAst.map_def
          (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance) d,
          ((fun _ : unit => template_direct_infer_terms declarations universes valid_sort valid_instance guard d.(TemplateBasicAst.dtype) Γ),
           (fun Ξ => direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) d.(TemplateBasicAst.dbody) Ξ)))) ds) n
  | Ast.tCoFix ds n =>
      direct_recursive declarations universes guard Γ true
        (map (fun d => (TemplateBasicAst.map_def
          (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance) d,
          ((fun _ : unit => template_direct_infer_terms declarations universes valid_sort valid_instance guard d.(TemplateBasicAst.dtype) Γ),
           (fun Ξ => direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) d.(TemplateBasicAst.dbody) Ξ)))) ds) n
  | Ast.tProj p c =>
      direct_projection declarations universes Γ p (direct_cast_view declarations valid_instance c)
        (template_direct_infer_terms declarations universes valid_sort valid_instance guard c Γ)
  | Ast.tArray u xs d A =>
      direct_array_literal declarations universes valid_sort u (direct_cast_view declarations valid_instance A)
        (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) A Γ)
        (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) d Γ)
        (map (fun x => direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) x Γ) xs)
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ =>
      direct_global_infer declarations universes valid_instance Γ raw
  | _ => template_direct_infer declarations universes valid_sort valid_instance raw Γ
  end.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    {declarations : Ast.Env.global_declarations}
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signature_backend)
    (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Definition direct_adapted_spec Γ raw result : Prop :=
  match result with
  | None => True
  | Some A => ∥ ∑ t T, typing Σ Γ t T * template_adaptation raw (trans t) * (trans T = A) ∥
  end.
Definition direct_adapted_correct Γ raw (inferred : partial (option Ast.term)) : Prop :=
  exists result, inferred ↦ result /\ direct_adapted_spec Γ raw result.

(** The stronger internal invariant gives an exact erasure for the
    checked view as well as for its inferred type. Existing conversion and
    exposure totality therefore apply without an adaptation hypothesis. *)
Lemma direct_cast_view_correct Γ rawt rawA declared_type operand
    (type_correct : direct_inference_correct (Σ := Σ) Γ rawA declared_type)
    (operand_correct : direct_check_contract (Σ := Σ) Γ rawt operand) :
  direct_inference_correct (Σ := Σ) Γ rawt
    (direct_cast declarations universes (trans_local Γ) rawA declared_type operand).
Proof.
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ type_correct)
    as [[s|] [sorted soundA]].
  - destruct soundA as [[A [typedA erasedA]]].
    destruct (operand_correct _ _ typedA) as [[[]|] [checked soundt]].
    + exists (Some rawA). split.
      * unfold direct_cast. eapply direct_bind_some; [exact sorted|].
        rw -erasedA. eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * destruct soundt as [[t [typed erased]]]. apply sq. exists t, A.
        split; [now split|exact erasedA].
    + exists None. split; [|exact I]. unfold direct_cast.
      eapply direct_bind_some; [exact sorted|]. rw -erasedA. now apply direct_bind_none.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma direct_cast_view_adaptation raw : template_adaptation raw (direct_cast_view declarations valid_instance raw).
Proof.
  revert raw. fix ih 1. intro raw. destruct raw; cbn [direct_cast_view];
    try solve [apply adapt_refl];
    try solve [exact (direct_global_checked_view_adaptation wfΣ translated valid_instance valid_instance_spec _)].
  - apply adapt_cast. apply ih.
  - apply adapt_prod; apply ih.
  - apply adapt_lambda; apply ih.
  - apply adapt_let; apply ih.
  - destruct (Ast.isApp raw) eqn:canonical; [apply adapt_refl|].
    destruct args as [|a args]; [apply adapt_refl|].
    assert (adapted : template_adaptation (Ast.mkApps raw (a :: args))
      (Ast.mkApps (if direct_saturated declarations raw #|a :: args| then raw else
        direct_cast_view declarations valid_instance raw) (map (direct_cast_view declarations valid_instance) (a :: args)))).
    { apply adapt_apps; [destruct (direct_saturated declarations raw #|a :: args|); [apply adapt_refl|apply ih]|].
      induction (a :: args) as [|arg rest restIH]; constructor.
      - apply ih.
      - exact restIH. }
    destruct raw; try exact adapted; discriminate canonical.
  - apply adapt_case; try reflexivity.
    + cbn [Ast.map_predicate Ast.pparams].
      induction (Ast.pparams type_info) as [|a rest tail]; constructor; [apply ih|exact tail].
    + apply ih.
    + apply ih.
    + induction branches as [|b rest tail]; constructor; [|exact tail].
      split; [reflexivity|apply ih].
  - apply adapt_proj. apply ih.
  - apply adapt_fix. induction mfix as [|d ds tail]; constructor; [|exact tail].
    split; [reflexivity|]. split; [reflexivity|]. split; apply ih.
  - apply adapt_cofix. induction mfix as [|d ds tail]; constructor; [|exact tail].
    split; [reflexivity|]. split; [reflexivity|]. split; apply ih.
- apply adapt_array; [|apply ih|apply ih].
    match goal with |- All2 _ ?xs _ => induction xs as [|x rest tail] end; constructor; [apply ih|exact tail].
Qed.

Context (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).

Local Ltac inf ih := eapply (fun w => proj1 (ih _ _ w)).
Local Ltac chk ih := eapply (fun w => proj2 (ih _ _ w)).

(** Inference and checking are proved together, by one structural
    induction, as they are defined. *)
Theorem template_direct_terms_view_correct raw : forall Γ, wf_local Σ Γ ->
  direct_inference_correct (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ)) /\
  direct_check_contract (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (direct_check_with declarations universes valid_instance
      (template_direct_infer_terms declarations universes valid_sort valid_instance guard) raw (trans_local Γ)).
Proof.
  revert raw. fix ih 1. intros raw Γ wfΓ.
  assert (inferred : direct_inference_correct (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ))).
  { destruct raw;
      try solve [exact (template_direct_infer_correct wfΣ hInj hNorm hComparison translated conversion
        valid_sort valid_instance valid_sort_spec valid_instance_spec _ Γ wfΓ)].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply direct_cast_view_correct; [now inf ih|now chk ih].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply (direct_product_correct wfΣ hInj hNorm hComparison translated conversion); [now inf ih|].
      intros sa A typedA erasedA rel.
      rw -erasedA -(trans_local_assumption na sa A Γ).
      inf ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact tt|]. exists sa. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply (direct_lambda_correct wfΣ hInj hNorm hComparison translated conversion); [now inf ih|].
      intros sa A typedA erasedA rel.
      rw -erasedA -(trans_local_assumption na sa A Γ).
      inf ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact tt|]. exists sa. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply (direct_let_correct wfΣ hInj hNorm hComparison translated conversion); [now inf ih|now chk ih|].
      intros s b A typedA typedb erasedA erasedb rel.
      rw -erasedA -erasedb -(trans_local_definition na s b A Γ).
      inf ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact typedb|]. exists s. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    - cbn [template_direct_infer_terms direct_cast_view].
      destruct (Ast.isApp raw) eqn:canonical;
        [exists None; split; [apply hasdef_ret|exact I]|].
      destruct args as [|a args]; [exists None; split; [apply hasdef_ret|exact I]|].
      assert (arguments_correct : All (fun a =>
        direct_check_contract (Σ := Σ) Γ a.1 a.2)
        (map (fun a => (direct_cast_view declarations valid_instance a, 
          direct_check_with declarations universes valid_instance
            (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a (trans_local Γ)))
          (a :: args))).
      { apply All_map. induction (a :: args) as [|arg rest restIH]; constructor.
        - now chk ih.
        - exact restIH. }
      destruct (direct_saturated declarations raw #|a :: args|) eqn:saturated.
      + pose proof (complete := direct_global_application_correct wfΣ translated
          valid_instance valid_instance_spec Γ raw _ wfΓ arguments_correct).
        rw map_map in complete. exact complete.
      + pose proof (complete := direct_spine_correct wfΣ hInj hNorm hComparison translated conversion
        Γ (direct_cast_view declarations valid_instance raw) _ _ (proj1 (ih raw Γ wfΓ)) arguments_correct).
        rw map_map in complete. exact complete.
    - exact (direct_global_infer_correct wfΣ translated valid_instance valid_instance_spec Γ _ wfΓ).
    - exact (direct_global_infer_correct wfΣ translated valid_instance valid_instance_spec Γ _ wfΓ).
    - cbn [template_direct_infer_terms direct_cast_view].
      match goal with |- direct_inference_correct _ (Ast.tCase ?ci ?p ?c ?brs)
        (direct_case _ _ _ _ _ _ _ _ _ _ _ ?inputs) =>
        assert (same : brs = map fst inputs) by (now rw map_map); rw same
      end.
      apply (direct_case_correct wfΣ hInj hNorm hComparison translated conversion valid_instance valid_instance_spec);
        [exact wfΓ| | | | | |].
      + now rw map_map.
      + cbn [Ast.map_predicate Ast.pinvert]. destruct type_info.(Ast.pinvert) as [indices|];
          intros inversion same_indices; [inversion same_indices; now rw map_map|discriminate].
      + apply All_app_inv.
        * apply All_map. induction (Ast.pparams type_info) as [|a rest tail]; constructor; [now chk ih|exact tail].
        * destruct type_info.(Ast.pinvert) as [indices|]; [|constructor].
          apply All_map. induction indices as [|a rest tail]; constructor; [now chk ih|exact tail].
      + intros Δ wfΔ. now inf ih.
      + now inf ih.
      + apply All_map. clear same. induction branches as [|b rest tail]; [constructor|].
        constructor; [intros Δ wfΔ; now chk ih|exact tail].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply (direct_projection_correct wfΣ hInj hNorm hComparison translated conversion). now inf ih.
    - cbn [template_direct_infer_terms direct_cast_view].
      match goal with |- direct_inference_correct _ ?subject (direct_recursive _ _ _ _ ?kind ?inputs _) =>
        assert (same : subject = (if kind then Ast.tCoFix (direct_recursive_definitions inputs) idx
          else Ast.tFix (direct_recursive_definitions inputs) idx)) by (unfold direct_recursive_definitions; now rw map_map);
        rw same
      end.
      apply (direct_recursive_correct wfΣ hInj hNorm hComparison translated conversion guard guard_sound); [exact wfΓ| |].
      + apply All_map. clear same. induction mfix as [|d ds tail]; [constructor|].
        constructor; [now inf ih|exact tail].
      + intros Ξ wfΞ. apply All_map.
        clear same. induction mfix as [|d ds tail]; [constructor|].
        constructor; [now chk ih|exact tail].
    - cbn [template_direct_infer_terms direct_cast_view].
      match goal with |- direct_inference_correct _ ?subject (direct_recursive _ _ _ _ ?kind ?inputs _) =>
        assert (same : subject = (if kind then Ast.tCoFix (direct_recursive_definitions inputs) idx
          else Ast.tFix (direct_recursive_definitions inputs) idx)) by (unfold direct_recursive_definitions; now rw map_map);
        rw same
      end.
      apply (direct_recursive_correct wfΣ hInj hNorm hComparison translated conversion guard guard_sound); [exact wfΓ| |].
      + apply All_map. clear same. induction mfix as [|d ds tail]; [constructor|].
        constructor; [now inf ih|exact tail].
      + intros Ξ wfΞ. apply All_map.
        clear same. induction mfix as [|d ds tail]; [constructor|].
        constructor; [now chk ih|exact tail].
  - cbn [template_direct_infer_terms direct_cast_view].
      eapply (direct_array_literal_correct translated valid_sort valid_sort_spec Γ wfΓ); [now chk ih|now chk ih|].
      match goal with |- All2 _ (map _ ?xs) _ => induction xs as [|x rest tail] end; cbn [map]; constructor; [now chk ih|exact tail].
  }
  split; [exact inferred|].
  destruct raw; try exact (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion _ _ _ inferred).
  - cbn [direct_check_with direct_cast_view].
    apply (direct_check_lambda_correct wfΣ hInj hNorm hComparison translated conversion _ wfΓ).
    + now inf ih.
    + intros s D typedD erasedD rel.
      chk ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact tt|]. exists s. split; [exact typedD|].
      constructor; split; [reflexivity|exact rel].
    + exact (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion _ _ _ inferred).
  - cbn [direct_check_with direct_cast_view].
    apply (direct_check_let_correct wfΣ hInj hNorm hComparison translated conversion _ wfΓ).
    + now inf ih.
    + now chk ih.
    + intros s b D typedD typedb erasedD erasedb rel.
      chk ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact typedb|]. exists s. split; [exact typedD|].
      constructor; split; [reflexivity|exact rel].
  - cbn [direct_check_with].
    match goal with |- context [direct_redex_head ?f] => rename f into head end.
    match goal with |- context [Ast.tApp head ?l] => rename l into args' end.
    destruct (direct_redex_head head) eqn:redex;
      [|exact (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion _ _ _ inferred)].
    destruct args' as [|a rest];
      [exact (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion _ _ _ inferred)|].
    rewrite (direct_redex_head_view declarations valid_instance head a rest redex).
    match goal with |- context [direct_check_spine _ _ _ _ ?inputs] =>
      replace (map (direct_cast_view declarations valid_instance) (a :: rest)) with (map fst inputs) by (now rw map_map)
    end.
    apply (direct_check_spine_correct wfΣ hInj hNorm hComparison translated conversion).
    + exact (proj1 (ih head Γ wfΓ)).
    + apply All_map; constructor; [now chk ih|]; clear inferred.
      induction rest as [|x xs tail]; [constructor|constructor; [now chk ih|exact tail]].
    + exact (proj2 (ih head Γ wfΓ)).
Qed.

Theorem template_direct_infer_terms_view_correct raw Γ (wfΓ : wf_local Σ Γ) :
  direct_inference_correct (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ)).
Proof. exact (proj1 (template_direct_terms_view_correct raw Γ wfΓ)). Qed.

Theorem template_direct_check_terms_view_correct raw Γ (wfΓ : wf_local Σ Γ) :
  direct_check_contract (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (direct_check_with declarations universes valid_instance
      (template_direct_infer_terms declarations universes valid_sort valid_instance guard) raw (trans_local Γ)).
Proof. exact (proj2 (template_direct_terms_view_correct raw Γ wfΓ)). Qed.

Theorem template_direct_infer_terms_correct raw Γ (wfΓ : wf_local Σ Γ) :
  direct_adapted_correct Γ raw
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ)).
Proof.
  destruct (template_direct_infer_terms_view_correct raw Γ wfΓ)
    as [[A|] [computed sound]]; eexists; split; [exact computed| |exact computed|exact I].
  destruct sound as [[t [T [[typed erased] erasedT]]]]. apply sq. exists t, T.
  split; [split; [exact typed|]|exact erasedT]. rw erased. apply direct_cast_view_adaptation.
Qed.

Corollary template_direct_infer_terms_total raw Γ (wfΓ : wf_local Σ Γ) :
  defined (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ)).
Proof.
  destruct (template_direct_infer_terms_correct raw Γ wfΓ) as [answer [[domain computed] sound]].
  exact domain.
Qed.

Corollary template_direct_infer_terms_sound raw Γ A (wfΓ : wf_local Σ Γ) :
  template_direct_infer_terms declarations universes valid_sort valid_instance guard raw (trans_local Γ) ↦ Some A ->
  ∥ ∑ t T, typing Σ Γ t T * template_adaptation raw (trans t) * (trans T = A) ∥.
Proof.
  intro accepted. destruct (template_direct_infer_terms_correct raw Γ wfΓ) as [answer [computed sound]].
  pose proof (same := direct_hasdef_unique _ _ _ computed accepted). subst answer. exact sound.
Qed.

Corollary template_direct_infer_terms_inductive_complete ind inst md id Γ
    (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  exists A, template_direct_infer_terms declarations universes valid_sort valid_instance guard
    (Ast.tInd ind inst) Γ ↦ Some A.
Proof.
  destruct (direct_global_inductive_complete translated valid_instance valid_instance_spec
    ind inst md id declared consistent) as [[view A] accepted].
  cbn [template_direct_infer_terms].
  exact (direct_global_infer_accepts declarations universes valid_instance Γ _ _ accepted).
Qed.

Corollary template_direct_infer_terms_constructor_complete ind k inst md id cd Γ
    (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  exists A, template_direct_infer_terms declarations universes valid_sort valid_instance guard
    (Ast.tConstruct ind k inst) Γ ↦ Some A.
Proof.
  destruct (direct_global_constructor_complete translated valid_instance valid_instance_spec
    ind k inst md id cd declared consistent) as [[view A] accepted].
  cbn [template_direct_infer_terms].
  exact (direct_global_infer_accepts declarations universes valid_instance Γ _ _ accepted).
Qed.

End Correctness.

(** The same model serves correctness and totality. Guard soundness and
    validator correctness remain explicit; guard completeness is not assumed. *)
Section ModelCorrectness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (model : direct_check_model Σ).
Let wfΣ := model.(direct_model_environment).
Let retro : RetroknowledgeWellformed Σ :=
  model.(direct_model_retro).
Let hInj := model.(direct_model_injectivity).
Let hHeads := direct_model_heads model.
Let hNorm := model.(direct_model_normalization).
Let hComparison := model.(direct_model_comparison).
Let translated := model.(direct_model_translation).
Let conversion := model.(direct_model_conversion).
Definition template_direct_model_infer_terms_view_correct :=
  template_direct_infer_terms_view_correct wfΣ (retro := retro) hInj hNorm hComparison translated conversion.
Definition template_direct_model_infer_terms_total :=
  template_direct_infer_terms_total wfΣ (retro := retro) hInj hNorm hComparison translated conversion.
Definition template_direct_model_infer_terms_sound :=
  template_direct_infer_terms_sound wfΣ (retro := retro) hInj hNorm hComparison translated conversion.
End ModelCorrectness.

Definition template_direct_infer_casts declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes} valid_sort valid_instance :=
  template_direct_infer_terms declarations universes valid_sort valid_instance (fun _ _ _ => false).

Definition template_direct_infer_casts_view_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    wfΣ hInj hNorm hComparison declarations
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    translated conversion valid_sort valid_instance sorts instances :=
  @template_direct_infer_terms_view_correct cf gc pc pst gcc Σ wfΣ retro hInj hNorm hComparison declarations signature_backend backend translated conversion
    valid_sort valid_instance sorts instances (fun _ _ _ => false)
    (direct_reject_recursive_guard_spec (Σ := Σ)).
Arguments template_direct_infer_casts_view_correct {cf gc pc pst gcc Σ retro} _ _ _ _ {declarations signature_backend backend} _ _ _ _ _ _.
Definition template_direct_infer_casts_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    wfΣ hInj hNorm hComparison declarations
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    translated conversion valid_sort valid_instance sorts instances :=
  @template_direct_infer_terms_correct cf gc pc pst gcc Σ wfΣ retro hInj hNorm hComparison declarations signature_backend backend translated conversion
    valid_sort valid_instance sorts instances (fun _ _ _ => false)
    (direct_reject_recursive_guard_spec (Σ := Σ)).
Arguments template_direct_infer_casts_correct {cf gc pc pst gcc Σ retro} _ _ _ _ {declarations signature_backend backend} _ _ _ _ _ _.

Definition template_direct_infer_casts_total {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    wfΣ hInj hNorm hComparison declarations
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    translated conversion valid_sort valid_instance sorts instances :=
  @template_direct_infer_terms_total cf gc pc pst gcc Σ wfΣ retro hInj hNorm hComparison declarations signature_backend backend translated conversion
    valid_sort valid_instance sorts instances (fun _ _ _ => false)
    (direct_reject_recursive_guard_spec (Σ := Σ)).
Definition template_direct_infer_casts_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    wfΣ hInj hNorm hComparison declarations
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    translated conversion valid_sort valid_instance sorts instances :=
  @template_direct_infer_terms_sound cf gc pc pst gcc Σ wfΣ retro hInj hNorm hComparison declarations signature_backend backend translated conversion
    valid_sort valid_instance sorts instances (fun _ _ _ => false)
    (direct_reject_recursive_guard_spec (Σ := Σ)).
Arguments template_direct_infer_casts_total {cf gc pc pst gcc Σ retro} _ _ _ _ {declarations signature_backend backend} _ _ _ _ _ _.
Arguments template_direct_infer_casts_sound {cf gc pc pst gcc Σ retro} _ _ _ _ {declarations signature_backend backend} _ _ _ _ _ _.

Definition direct_casts_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) :
    defined (template_direct_infer_casts declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
      valid_sort (direct_instanceb levels constraints) raw Γ).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated).
  exact (template_direct_infer_casts_total wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ wfΔ).
Qed.

Definition infer_template_direct_with_casts {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) : option Ast.term :=
  value (template_direct_infer_casts declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
    valid_sort (direct_instanceb levels constraints) raw Γ)
    (direct_casts_domain declarations levels constraints retro valid_sort raw Γ certificate).

Theorem infer_template_direct_with_casts_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ certificate A :
  infer_template_direct_with_casts declarations levels constraints retro valid_sort raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf gc Σ)) Δ * (trans_local Δ = Γ) * @typing cf gc Σ Δ t T *
      template_adaptation raw (trans t) * (trans T = A) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  revert computed. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). intro computed.
  destruct (template_direct_infer_casts_sound wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ A wfΔ computed) as [[t [T [[typed adapted] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. repeat split; assumption || reflexivity.
Qed.

(** The guard oracle and its specification are separated: the extracted
    checker receives only a function on Template contexts and blocks. *)
Inductive direct_guarded_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (declarations : Ast.Env.global_declarations)
    (levels : LevelSet.t) (constraints : UnivConstraintSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (valid_sort : sort -> bool)
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (Γ : Ast.Env.context) : Prop :=
| certify_direct_guarded_context {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ Property1 Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ∥ ->
    levels = global_ext_levels Σ -> constraints = Σ -> retro = Σ.1.(PCUICEnvironment.retroknowledge) ->
    (forall s, valid_sort s = true <-> wf_sort Σ s) ->
    direct_recursive_guard_spec (Σ := Σ) guard ->
    ∥ ∑ Δ, wf_local Σ Δ * (trans_local Δ = Γ) ∥ ->
    direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ.

Definition direct_guarded_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard raw Γ
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) :
    defined (template_direct_infer_terms declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
      valid_sort (direct_instanceb levels constraints) guard raw Γ).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated).
  exact (template_direct_model_infer_terms_total
    (completed_direct_check_model wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) guard guarded raw Δ wfΔ).
Qed.

Definition infer_template_direct_guarded {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard raw Γ
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) : option Ast.term :=
  value (template_direct_infer_terms declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
    valid_sort (direct_instanceb levels constraints) guard raw Γ)
    (direct_guarded_domain declarations levels constraints retro valid_sort guard raw Γ certificate).

Theorem infer_template_direct_guarded_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard raw Γ certificate A :
  infer_template_direct_guarded declarations levels constraints retro valid_sort guard raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf gc Σ)) Δ * (trans_local Δ = Γ) * @typing cf gc Σ Δ t T *
      template_adaptation raw (trans t) * (trans T = A) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  revert computed. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). intro computed.
  destruct (template_direct_model_infer_terms_sound
    (completed_direct_check_model wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) guard guarded raw Δ A wfΔ computed) as [[t [T [[typed adapted] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. repeat split; assumption || reflexivity.
Qed.
