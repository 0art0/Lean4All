(* Distributed under the terms of the MIT license. *)
(** Comparison branches of the joint progress induction. Recursive calls
    use certificates retained by the comparison's operands. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAstUtils
  PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound
  PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
  TemplateConversionTranslation TemplateConversionCorrectness TemplateConversionTypeHeadShape
  TemplateConversionSortProgress TemplateConversionRank TemplateConversionRankProgress
  TemplateConversionNeutralProgress
  TemplateConversionApplicationProgress
  TemplateConversionComparison TemplateConversionPositive TemplateConversionCompleteness
  TemplateConversionTermPositive TemplateConversionWorkerPositive TemplateConversionEnvironment
  TemplateConversionRecordTelescope TemplateConversionReaderPlan TemplateConversionReaderProgress
  TemplateSyntaxEquality
  PCUICCertifiedComparisonOrder TemplateMetadataCompleteness TemplateFixpointCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_atomic_type_view (t : Ast.term) : Prop :=
  match t with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _ => True
  | _ => False
  end.

Definition template_atomic_type_form (n : normal_form) : Prop :=
  match n with nfSort _ | nfRel _ | nfConst _ _ => True | _ => False end.

Definition template_certified_atomic_view_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_type_whnf _ t n _ | C.nj_neutral _ t n _ _ =>
      template_atomic_type_form n -> template_atomic_type_view (trans t)
  | _ => unit
  end.

Lemma template_certified_atomic_view {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_atomic_view_statement j.
Proof.
  induction cert; cbn [template_certified_atomic_view_statement] in *; try exact tt.
  all: intro atomic; cbn [template_atomic_type_form] in atomic; try contradiction.
  all: first [exact I | apply IHcert1; exact atomic | apply IHcert2; exact atomic].
Qed.

Section RawProgress.
Context (declarations : Ast.Env.global_declarations) (constraints : UnivConstraintSet.t).
Local Abbreviation universes := (template_constraint_universes constraints).

(** The outer shortcuts may accept before the worker is needed. A worker
    bound therefore suffices even when the shortcut changes with the fuel. *)
Lemma template_comparison_worker_progress Γ A s t u :
  eventually (fun fuel => ∑ answer,
    template_compare_worker declarations universes fuel Γ A s t u = Some answer) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ A s t u = Some answer).
Proof.
  intros [bound complete]. exists bound. intros fuel enough.
  unfold isconv_template_direct, template_compare, template_compare_with.
  destruct (TemplateSyntacticComparison.template_syntax_equal fuel t u);
    [exists true; reflexivity|].
  destruct (Sort.is_sprop s); [exists true; reflexivity|].
  exact (complete fuel enough).
Qed.

Lemma template_neutral_head_comparison_progress Γ A s t u H h k
  (not_product : match H with Ast.tProd _ _ _ => False | _ => True end)
  (not_former : match h with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end)
  (observations : forall compare neutral,
    template_compare_observations declarations universes compare neutral Γ H h k =
    template_compare_ready_heads universes compare neutral Γ h k) :
  eventually (fun fuel => template_whnf declarations universes fuel Γ A = Some H) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some h) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some k) ->
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ h k = Some answer) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ A s t u = Some answer).
Proof.
  intros type_head left right neutral. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ type_head
    (eventually_pair _ _ left (eventually_pair _ _ right neutral))) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [exposed_type [exposed_left [exposed_right [answer computed]]]].
  rw template_compare_worker_step.
  erewrite template_compare_step_observations;
    [|exact not_product|exact exposed_type|exact exposed_left|exact exposed_right].
  rw observations. unfold template_compare_ready_heads.
  destruct h; try contradiction; exact (existT _ answer computed).
Qed.

Lemma template_function_comparison_progress Γ A s t u na dom cod :
  eventually (fun fuel => template_whnf declarations universes fuel Γ A =
    Some (Ast.tProd na dom cod)) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel (Ast.Env.vass na dom :: Γ) cod s
      (Ast.mkApps (Ast.lift 1 0 t) [Ast.tRel 0])
      (Ast.mkApps (Ast.lift 1 0 u) [Ast.tRel 0]) = Some answer) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ A s t u = Some answer).
Proof.
  intros head body. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ head body) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [exposed [answer computed]].
  exists answer. rw template_compare_worker_step. unfold template_compare_step.
  rw exposed. exact computed.
Qed.

(** With an identical domain the two codomains live in the same context.
    The domain comparison accepts by reflexivity at every fuel. *)
Lemma template_common_domain_comparison_progress Γ read_sort t u na dom cod cod' :
  eventually (fun fuel => template_whnf declarations universes fuel Γ t =
    Some (Ast.tProd na dom cod)) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u =
    Some (Ast.tProd na dom cod')) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel (Ast.Env.vass na dom :: Γ)
      (Ast.tSort Sort.type0) (Sort.super Sort.type0) cod cod' = Some answer) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ (Ast.tSort read_sort)
      (Sort.super read_sort) t u = Some answer).
Proof.
  intros left right body. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ left (eventually_pair _ _ right body)) as [bound complete].
  exists (S (S bound)). intros [|[|fuel]] enough; try lia.
  destruct (complete (S fuel) ltac:(lia)) as [exposed_left [exposed_right [answer computed]]].
  exists answer. rw template_compare_worker_step. unfold template_compare_step.
  change (template_whnf declarations universes (S fuel) Γ (Ast.tSort read_sort))
    with (Some (Ast.tSort read_sort)).
  cbv beta iota zeta. rw exposed_left. cbv beta iota zeta. rw exposed_right.
  cbn [AstUtils.decompose_app]. rw ReflectEq.eqb_refl.
  unfold template_compare_types.
  change (template_compare_with (S fuel) (template_compare_worker declarations universes (S fuel))
    Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0) dom dom)
    with (isconv_template_direct declarations universes (S fuel) Γ
      (Ast.tSort Sort.type0) (Sort.super Sort.type0) dom dom).
  rw template_compare_reflexive. exact computed.
Qed.

Lemma template_rejected_domain_comparison_progress Γ read_sort t u na na' dom dom' cod cod' :
  eventually (fun fuel => template_whnf declarations universes fuel Γ t =
    Some (Ast.tProd na dom cod)) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u =
    Some (Ast.tProd na' dom' cod')) ->
  eventually (fun fuel =>
    template_compare_types (template_compare_with fuel (template_compare_worker declarations universes fuel))
      Γ dom dom' = Some false) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ (Ast.tSort read_sort)
      (Sort.super read_sort) t u = Some answer).
Proof.
  intros left right domain. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ left (eventually_pair _ _ right domain)) as [bound complete].
  exists (S (S bound)). intros [|[|fuel]] enough; try lia.
  destruct (complete (S fuel) ltac:(lia)) as [exposed_left [exposed_right rejected]].
  exists false. rw template_compare_worker_step. unfold template_compare_step.
  change (template_whnf declarations universes (S fuel) Γ (Ast.tSort read_sort))
    with (Some (Ast.tSort read_sort)).
  cbv beta iota zeta. rw exposed_left. cbv beta iota zeta. rw exposed_right.
  cbn [AstUtils.decompose_app]. destruct (eqb na.(binder_relevance) na'.(binder_relevance));
    [now rw rejected|reflexivity].
Qed.

Lemma template_product_relevance_mismatch_progress Γ read_sort t u na na' dom dom' cod cod'
  (different : na.(binder_relevance) <> na'.(binder_relevance)) :
  eventually (fun fuel => template_whnf declarations universes fuel Γ t =
    Some (Ast.tProd na dom cod)) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u =
    Some (Ast.tProd na' dom' cod')) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ (Ast.tSort read_sort)
      (Sort.super read_sort) t u = Some answer).
Proof.
  intros left right. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ left right) as [bound complete].
  exists (S (S bound)). intros [|[|fuel]] enough; try lia.
  destruct (complete (S fuel) ltac:(lia)) as [exposed_left exposed_right].
  exists false. rw template_compare_worker_step. unfold template_compare_step.
  change (template_whnf declarations universes (S fuel) Γ (Ast.tSort read_sort))
    with (Some (Ast.tSort read_sort)).
  cbv beta iota zeta. rw exposed_left. cbv beta iota zeta. rw exposed_right.
  cbn [AstUtils.decompose_app].
  destruct (eqb na.(binder_relevance) na'.(binder_relevance)) eqn:same; [|reflexivity].
  apply ReflectEq.eqb_eq in same. contradiction.
Qed.

(** An atomic left head either compares indices/universes or disagrees
    with the right head's constructor. Neither path makes a recursive call. *)
Lemma template_atomic_neutral_comparison_defined fuel Γ t u :
  template_atomic_type_view t -> template_supported_type_view u ->
  ∑ answer, template_compare_neutral declarations universes (S fuel) Γ t u = Some answer.
Proof.
  intros atomic supported. destruct t; cbn [template_atomic_type_view] in atomic;
    try contradiction.
  all: destruct u;
    cbn [template_supported_type_view template_supported_type_head AstUtils.decompose_app] in supported;
    try contradiction.
  all: cbn [template_compare_neutral];
    destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    try (eexists; reflexivity).
  all: repeat match goal with
    | |- context [if ?b then _ else _] => destruct b
    end; eexists; reflexivity.
Qed.

Theorem template_atomic_type_comparison_progress Γ read_sort t u h k :
  template_atomic_type_view h -> template_supported_type_view k ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some h) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some k) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ (Ast.tSort read_sort)
      (Sort.super read_sort) t u = Some answer).
Proof.
  intros atomic supported left right. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ left right) as [bound complete].
  exists (S (S bound)). intros [|[|fuel]] enough; try lia.
  destruct (complete (S fuel) ltac:(lia)) as [exposed_left exposed_right].
  rw template_compare_worker_step. unfold template_compare_step.
  change (template_whnf declarations universes (S fuel) Γ (Ast.tSort read_sort))
    with (Some (Ast.tSort read_sort)).
  cbv beta iota zeta. rw exposed_left. cbv beta iota zeta. rw exposed_right.
  cbn [AstUtils.decompose_app].
  destruct h; cbn [template_atomic_type_view] in atomic; try contradiction.
  all: cbv beta iota zeta.
  all: try (match type of exposed_left with
    | _ = Some ?h => exact (template_atomic_neutral_comparison_defined fuel Γ h k atomic supported)
    end).
  all: destruct k; try (match type of exposed_left with
    | _ = Some ?h => match type of exposed_right with
      | _ = Some ?k => exact (template_atomic_neutral_comparison_defined fuel Γ h k atomic supported)
      end
    end).
  all: eexists; reflexivity.
Qed.

Theorem template_projection_head_comparison_progress Γ A s t u H h k
  (not_product : match H with Ast.tProd _ _ _ => False | _ => True end)
  (observations : forall compare neutral,
    template_compare_observations declarations universes compare neutral Γ H h k =
    template_compare_ready_heads universes compare neutral Γ h k) :
  template_projection_chain h -> template_neutral_comparison_shape k ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ A = Some H) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some h) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some k) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ A s t u = Some answer).
Proof.
  intros chain shape type_head left right. apply template_comparison_worker_progress.
  pose proof (neutral := template_projection_chain_neutral_progress declarations constraints Γ h k chain shape).
  destruct (eventually_pair _ _ type_head
    (eventually_pair _ _ left (eventually_pair _ _ right neutral))) as [bound complete].
  exists (S (S bound)). intros [|[|fuel]] enough; try lia.
  destruct (complete (S fuel) ltac:(lia)) as [exposed_type [exposed_left [exposed_right [answer computed]]]].
  rw template_compare_worker_step.
  erewrite template_compare_step_observations;
    [|exact not_product|exact exposed_type|exact exposed_left|exact exposed_right].
  rw observations. unfold template_compare_ready_heads.
  destruct h; cbn [template_projection_chain] in chain; try contradiction.
  all: destruct k; try exact (existT _ answer computed).
  all: eexists; reflexivity.
Qed.

Theorem template_projection_value_comparison_progress Γ A s t u assigned h k :
  template_projection_chain h -> template_neutral_comparison_shape k ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ A = Some (Ast.tSort assigned)) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some h) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some k) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ A s t u = Some answer).
Proof.
  exact (template_projection_head_comparison_progress Γ A s t u (Ast.tSort assigned) h k
    I ltac:(intros; reflexivity)).
Qed.

Theorem template_projection_type_comparison_progress Γ read_sort t u h k :
  template_projection_chain h -> template_neutral_comparison_shape k ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some h) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some k) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ (Ast.tSort read_sort)
      (Sort.super read_sort) t u = Some answer).
Proof.
  intros chain shape left right.
  eapply template_projection_value_comparison_progress; try eassumption.
  exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.
End RawProgress.

Section RetainedComponents.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_retained_projection_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ t _ _ _ => fun cert => forall p u params field_sort c,
      t = tProj p u params field_sort c ->
      ∑ nc Tc sc, ∑ child : C.deep_neutral Σ Γ c nc Tc sc, csize child < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_projection j (cert : C.certified_derivation Σ j) :
  template_retained_projection_statement j cert.
Proof.
  induction cert; cbn [template_retained_projection_statement] in *; try exact tt.
  all: intros pr inst pars field_sort0 scrutinee same; try discriminate same.
  - noconf same. exists nc, _, src, cert4.
    change (csize cert4 < S (csize cert1 + csize cert2 + csize cert3 +
      csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
  - exfalso. destruct (mkApps_shape (tFix mfix idx) args) as [head|app].
    + rw head in same. discriminate same.
    + rw same in app. discriminate app.
  - destruct (IHcert1 pr inst pars field_sort0 scrutinee same) as [nc [Tc [sc [child smaller]]]].
    exists nc, Tc, sc, child. change (csize child < S (csize cert1 + csize cert2)). lia.
Qed.

(** A stopped source has no hidden prefix before its eta certificate. The
    selected body is consequently a strict subcertificate, even though its
    syntax is larger than that of the source. *)
Lemma template_retained_stopped_eta Γ f A n nA s
  (cert : C.deep_normal Σ Γ f n A nA s)
  (nonproof : Sort.is_sprop s = false) (stopped : C.whnf Σ Γ f)
  na sa sb dom cod (type_head : C.whred Σ Γ A (tProd na sa sb dom cod)) :
  ∑ nf nB, ∑ body : C.deep_normal Σ (Γ ,, vass na sa dom)
    (tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 f) (tRel 0)) nf cod nB sb,
    csize body < csize cert.
Proof.
  unfold C.deep_normal in cert. depelim cert; [|discriminate nonproof].
  unfold C.deep_red_type in cert1. depelim cert1.
  pose proof (same_type := whnf_reduct_unique wfΣ hNorm hInj cert1_1 cert1_2
    type_head (C.dn_whnf_prod Σ Γ na sa sb dom cod)). subst A'.
  unfold C.deep_red_term in cert2. depelim cert2.
  pose proof (same_term := whnf_reduct_unique wfΣ hNorm hInj cert2_1 cert2_2
    (C.dn_red_refl Σ Γ f) stopped). subst t'.
  unfold C.deep_normal_whnf in cert3. depelim cert3; [|contradiction].
  exists nf, nB, cert3_3.
  change (csize cert3_3 <
    S (S (csize cert1_1 + csize cert1_2) + S (csize cert2_1 + csize cert2_2) +
      S (csize cert3_1 + csize cert3_2 + csize cert3_3))). lia.
Qed.

Lemma template_retained_product_codomain Γ T n s
  (cert : C.deep_type Σ Γ T n s) na sa sb dom cod
  (type_head : C.whred Σ Γ T (tProd na sa sb dom cod)) :
  ∑ nB, ∑ body : C.deep_type Σ (Γ ,, vass na sa dom) cod nB sb,
    csize body < csize cert.
Proof.
  unfold C.deep_type in cert. depelim cert.
  unfold C.deep_red_type in cert1. depelim cert1.
  pose proof (same := whnf_reduct_unique wfΣ hNorm hInj cert1_1 cert1_2
    type_head (C.dn_whnf_prod Σ Γ na sa sb dom cod)). subst A'.
  unfold C.deep_type_whnf in cert2. depelim cert2.
  - exists nB, cert2_2.
    change (csize cert2_2 < S (S (csize cert1_1 + csize cert1_2) +
      S (csize cert2_1 + csize cert2_2))). lia.
  - exfalso. pose proof (whne_not_value_former _ _ cert2_1) as impossible.
    discriminate impossible.
Qed.

Lemma template_retained_product_domain Γ T n s
  (cert : C.deep_type Σ Γ T n s) na sa sb dom cod
  (type_head : C.whred Σ Γ T (tProd na sa sb dom cod)) :
  ∑ nA, ∑ domain : C.deep_type Σ Γ dom nA sa,
    csize domain < csize cert.
Proof.
  unfold C.deep_type in cert. depelim cert.
  unfold C.deep_red_type in cert1. depelim cert1.
  pose proof (same := whnf_reduct_unique wfΣ hNorm hInj cert1_1 cert1_2
    type_head (C.dn_whnf_prod Σ Γ na sa sb dom cod)). subst A'.
  unfold C.deep_type_whnf in cert2. depelim cert2.
  - exists nA, cert2_1.
    change (csize cert2_1 < S (S (csize cert1_1 + csize cert1_2) +
      S (csize cert2_1 + csize cert2_2))). lia.
  - exfalso. pose proof (whne_not_value_former _ _ cert2_1) as impossible.
    discriminate impossible.
Qed.
End RetainedComponents.

Section RankedComparisons.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ))
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation progress := (template_task_progress (cf := cf) (Σ := Σ) (declarations := declarations)).

Definition template_neutral_progress_below bound : Type :=
  forall Γ t u n m A B s r (left : C.deep_neutral Σ Γ t n A s)
    (right : C.deep_neutral Σ Γ u m B r), csize left + csize right < bound ->
    eventually (fun fuel => ∑ answer,
      template_compare_neutral declarations universes fuel (trans_local Γ) (trans t) (trans u) = Some answer).

Definition template_neutral_recursive_head (t : term) : Prop :=
  match trans t with
  | Ast.tApp _ _ | Ast.tCase _ _ _ _ | Ast.tFix _ _ => True
  | _ => False
  end.

Definition template_neutral_progress_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral Γ t n A s => forall original : C.deep_neutral Σ Γ t n A s,
      forall u m B r, C.deep_neutral Σ Γ u m B r ->
      eventually (fun fuel => ∑ answer,
        template_compare_neutral declarations universes fuel (trans_local Γ) (trans t) (trans u) = Some answer)
  | _ => unit
  end.

(** Projection descent and changes of inferred type are handled here.
    The remaining premise names exactly the heads whose comparison calls
    the type reader, compares case components, or compares a recursive block. *)
Theorem template_neutral_progress_from_recursive_heads
  (remaining : forall Γ t u n m A B s r,
    C.deep_neutral Σ Γ t n A s -> C.deep_neutral Σ Γ u m B r ->
    template_neutral_recursive_head t ->
    eventually (fun fuel => ∑ answer,
      template_compare_neutral declarations universes fuel (trans_local Γ) (trans t) (trans u) = Some answer)) :
  forall j (cert : C.certified_derivation Σ j), template_neutral_progress_statement j.
Proof.
  intros j cert. induction cert; cbn [template_neutral_progress_statement] in *; try exact tt.
  all: intros original rhs rhsform rhsTy rhssort rhsCert.
  - apply template_projection_chain_neutral_progress; [exact I|].
    exact (template_certified_neutral_shape _ rhsCert).
  - apply template_projection_chain_neutral_progress; [exact I|].
    exact (template_certified_neutral_shape _ rhsCert).
  - eapply (remaining _ _ _ _ _ _ _ _ _ original rhsCert).
    unfold template_neutral_recursive_head. cbn [trans]. destruct (trans f); exact I.
  - destruct rhs; try solve [
      apply template_neutral_projection_mismatch_progress;
      [exact (template_certified_neutral_shape _ rhsCert) | apply template_trans_not_projection; exact I]].
    match type of rhsCert with
    | C.deep_neutral _ _ (tProj ?q ?inst ?params ?fs ?d) _ _ _ =>
        destruct (template_retained_projection _ rhsCert q inst params fs d eq_refl)
          as [nd [Td [sd [child_right smaller_right]]]]
    end.
    apply template_neutral_projection_progress.
    exact (IHcert4 cert4 _ _ _ _ child_right).
  - exact (remaining _ _ _ _ _ _ _ _ _ original rhsCert I).
  - exact (remaining _ _ _ _ _ _ _ _ _ original rhsCert I).
  - exact (remaining _ _ _ _ _ _ _ _ _ original rhsCert I).
  - eapply (remaining _ _ _ _ _ _ _ _ _ original rhsCert).
    unfold template_neutral_recursive_head. rw trans_mkApps. destruct args; exact I.
  - exact (IHcert1 cert1 _ _ _ _ rhsCert).
Qed.

(** Both scrutinee certificates retain their own inferred types and sorts.
    Projection congruence needs no agreement between those annotations. *)
Theorem template_ranked_neutral_projection Γ p q inst inst' params params' field_sort field_sort'
  c d n m A B s r
  (left : C.deep_neutral Σ Γ (tProj p inst params field_sort c) n A s)
  (right : C.deep_neutral Σ Γ (tProj q inst' params' field_sort' d) m B r)
  (earlier : template_neutral_progress_below (csize left + csize right)) :
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel (trans_local Γ)
      (trans (tProj p inst params field_sort c))
      (trans (tProj q inst' params' field_sort' d)) = Some answer).
Proof.
  destruct (template_retained_projection _ left p inst params field_sort c eq_refl)
    as [nc [Tc [sc [child_left smaller_left]]]].
  destruct (template_retained_projection _ right q inst' params' field_sort' d eq_refl)
    as [nd [Td [sd [child_right smaller_right]]]].
  apply template_neutral_projection_progress.
  exact (earlier Γ c d nc nd Tc Td sc sd child_left child_right ltac:(lia)).
Qed.

Lemma template_ranked_proof_comparison Γ t u A
  (parent : template_value_task (Σ := Σ) Γ t u A sSProp) :
  progress (task_values Γ t u A sSProp parent).
Proof.
  exists 0. intros fuel _. exists true. apply template_compare_irrelevant.
Qed.

Lemma template_ranked_reflexive_comparison Γ t A s
  (parent : template_value_task (Σ := Σ) Γ t t A s) :
  progress (task_values Γ t t A s parent).
Proof.
  exists 0. intros fuel _. exists true. apply template_compare_reflexive.
Qed.

Lemma template_ranked_type_heads_at Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) H K
  (left_head : C.whred Σ Γ A H) (normal_left : C.whnf Σ Γ H)
  (right_head : C.whred Σ Γ B K) (normal_right : C.whnf Σ Γ K)
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  (eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans A) = Some (trans H))) *
  (eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans B) = Some (trans K))).
Proof.
  destruct (template_ranked_type_heads Γ A B s parent earlier) as [left [right [read_left read_right]]].
  pose proof (same_left := whnf_reduct_unique wfΣ hNorm hInj left.(head_task_red)
    left.(head_task_stop) left_head normal_left).
  pose proof (same_right := whnf_reduct_unique wfΣ hNorm hInj right.(head_task_red)
    right.(head_task_stop) right_head normal_right).
  split.
  - rw -same_left. exact (read_left _ (C.deep_type_has_type Σ _ _ _ _ parent.(type_task_left))).
  - rw -same_right. exact (read_right _ (C.deep_type_has_type Σ _ _ _ _ parent.(type_task_right))).
Qed.

Lemma template_certified_observations_without_eta Γ T n s
  (cert : C.deep_type_whnf Σ Γ T n s) (without_eta : template_type_without_eta Σ T)
  compare neutral Δ t u :
  template_compare_observations declarations universes compare neutral Δ (trans T) t u =
  template_compare_ready_heads universes compare neutral Δ t u.
Proof.
  destruct without_eta as [nonproduct nonrecord].
  unfold C.deep_type_whnf in cert. depelim cert.
  - reflexivity.
  - contradiction.
  - destruct (template_declared_inductive wfΣ translated d)
      as [rawmd [rawid [[block body] lookup]]].
    unfold template_compare_observations.
    change (trans (tInd i u args)) with (Ast.mkApps (Ast.tInd i u) (map trans args)).
    rw (AstUtils.decompose_app_mkApps (Ast.tInd i u) _ eq_refl) lookup
      (template_translated_eta_record _ _ _ _ _ _ body)
      (nonrecord i u args mdecl idecl eq_refl d). reflexivity.
  - pose proof (shape := template_certified_neutral_type_head_only Γ T cert1).
    unfold template_neutral_type_head in shape. unfold template_compare_observations.
    destruct (AstUtils.decompose_app (trans T)) as [h args]. cbn [fst] in shape.
    destruct h; try contradiction; reflexivity.
Qed.

(** Neutral comparison keeps each operand's own inferred type. The enclosing
    type comparison supplies the smaller head queries; the continuation
    follows the two retained neutral certificates at a smaller total size. *)
Theorem template_ranked_neutral_type_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s)
  (neutral_left : neutral_nf parent.(type_task_left_form) = true)
  (neutral_right : neutral_nf parent.(type_task_right_form) = true)
  (finish : forall t u T U st su
    (left : C.deep_neutral Σ Γ t parent.(type_task_left_form) T st)
    (right : C.deep_neutral Σ Γ u parent.(type_task_right_form) U su),
    csize left + csize right < template_type_task_size parent ->
    eventually (fun fuel => ∑ answer,
      template_compare_neutral declarations universes fuel (trans_local Γ) (trans t) (trans u) = Some answer))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  remember parent.(type_task_left) as left eqn:same_left.
  remember parent.(type_task_right) as right eqn:same_right.
  unfold C.deep_type in left, right. depelim left. depelim right.
  destruct (template_retained_neutral _ left2 neutral_left) as [T [st [inner_left smaller_left]]].
  destruct (template_retained_neutral _ right2 neutral_right) as [U [su [inner_right smaller_right]]].
  assert (smaller : csize inner_left + csize inner_right < template_type_task_size parent).
  { unfold template_type_task_size. rw -same_left -same_right.
    change (csize inner_left + csize inner_right <
      S (csize left1 + csize left2) + S (csize right1 + csize right2)). lia. }
  pose proof (neutral := finish _ _ _ _ _ _ inner_left inner_right smaller).
  unfold C.deep_red_type in left1, right1. depelim left1. depelim right1.
  destruct (template_ranked_type_heads_at Γ A B s parent _ _ left1_1 left1_2
    right1_1 right1_2 earlier) as [read_left read_right].
  eapply (template_neutral_head_comparison_progress declarations Σ (trans_local Γ)
    (trans (tSort s)) (Sort.super s) (trans A) (trans B) (trans (tSort s))
    (trans A') (trans A'0)).
  - exact I.
  - apply template_neutral_type_head_not_former.
    exact (template_certified_neutral_type_head_only Γ A'
      (normal_derivation_neutral_whne wfΣ inner_left)).
  - intros. reflexivity.
  - exists 1. intros [|fuel] enough; [lia|reflexivity].
  - exact read_left.
  - exact read_right.
  - exact neutral.
Qed.

Theorem template_ranked_atomic_application_types Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) index
  (left_index : template_declared_application_head parent.(type_task_left_form) = Some index)
  (right_index : template_declared_application_head parent.(type_task_right_form) = Some index)
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  eapply template_ranked_neutral_type_comparison.
  - exact (template_declared_application_neutral _ _ left_index).
  - exact (template_declared_application_neutral _ _ right_index).
  - intros t u T U st su left right smaller.
    exact (template_ranked_atomic_application wfΣ hInj hNorm translated (task_types Γ A B s parent)
      Γ t u _ _ T U st su left right index left_index right_index (Nat.lt_le_incl _ _ smaller) earlier).
  - exact earlier.
Qed.

Theorem template_ranked_neutral_value_comparison Γ t u A s
  (parent : template_value_task (Σ := Σ) Γ t u A s) (nonproof : Sort.is_sprop s = false)
  (neutral_left : neutral_nf (value_task_left_form Γ t u A s parent) = true)
  (neutral_right : neutral_nf (value_task_right_form Γ t u A s parent) = true)
  (finish : forall ht hu T U st su
    (left : C.deep_neutral Σ Γ ht (value_task_left_form Γ t u A s parent) T st)
    (right : C.deep_neutral Σ Γ hu (value_task_right_form Γ t u A s parent) U su),
    csize left + csize right < template_value_task_size parent ->
    eventually (fun fuel => ∑ answer,
      template_compare_neutral declarations universes fuel (trans_local Γ) (trans ht) (trans hu) = Some answer))
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) -> progress child) :
  progress (task_values Γ t u A s parent).
Proof.
  destruct (template_ranked_value_heads Γ t u A s parent nonproof earlier)
    as [[[type_head_task read_type] [left_head_task read_left]] [right_head_task read_right]].
  pose proof (sorted := C.deep_type_has_type Σ _ _ _ _
    (C.deep_normal_boundary Σ _ _ _ _ _ _ parent.(value_task_left))).
  pose proof (readA := read_type _ sorted).
  pose proof (readt := read_left _ (C.normal_derivation_typing Σ _ parent.(value_task_left))).
  pose proof (readu := read_right _ (C.normal_derivation_typing Σ _ parent.(value_task_right))).
  remember parent.(value_task_left) as left eqn:same_left.
  remember parent.(value_task_right) as right eqn:same_right.
  unfold C.deep_normal in left, right.
  depelim left; [|discriminate nonproof]. depelim right; [|discriminate nonproof].
  destruct (template_retained_neutral _ left3 neutral_left) as [T [st [inner_left smaller_left]]].
  destruct (template_retained_neutral _ right3 neutral_right) as [U [su [inner_right smaller_right]]].
  assert (smaller : csize inner_left + csize inner_right < template_value_task_size parent).
  { unfold template_value_task_size. rw -same_left -same_right.
    change (csize inner_left + csize inner_right <
      S (csize left1 + csize left2 + csize left3) + S (csize right1 + csize right2 + csize right3)). lia. }
  pose proof (neutral := finish _ _ _ _ _ _ inner_left inner_right smaller).
  unfold C.deep_red_type in left1, right1. depelim left1. depelim right1.
  pose proof (same_type_right := whnf_reduct_unique wfΣ hNorm hInj right1_1 right1_2 left1_1 left1_2).
  subst A'0.
  unfold C.deep_red_term in left2, right2. depelim left2. depelim right2.
  destruct (template_neutral_value_type _ left3 neutral_left) as [type_cert without_eta].
  pose proof (same_type := whnf_reduct_unique wfΣ hNorm hInj type_head_task.(head_task_red)
    type_head_task.(head_task_stop) left1_1 left1_2).
  pose proof (same_head_left := whnf_reduct_unique wfΣ hNorm hInj left_head_task.(head_task_red)
    left_head_task.(head_task_stop) left2_1 left2_2).
  pose proof (same_head_right := whnf_reduct_unique wfΣ hNorm hInj right_head_task.(head_task_red)
    right_head_task.(head_task_stop) right2_1 right2_2).
  eapply (template_neutral_head_comparison_progress declarations Σ (trans_local Γ)
    (trans A) s (trans t) (trans u) (trans A') (trans t') (trans t'0)).
  - exact (template_trans_not_product A' (proj1 without_eta)).
  - apply template_neutral_type_head_not_former.
    exact (template_certified_neutral_type_head_only Γ t' (normal_derivation_neutral_whne wfΣ inner_left)).
  - intros compare neutral_compare.
    exact (template_certified_observations_without_eta Γ A' _ s type_cert without_eta
      compare neutral_compare (trans_local Γ) (trans t') (trans t'0)).
  - now rw -same_type.
  - now rw -same_head_left.
  - now rw -same_head_right.
  - exact neutral.
Qed.

Theorem template_ranked_atomic_application_values Γ t u A s
  (parent : template_value_task (Σ := Σ) Γ t u A s) (nonproof : Sort.is_sprop s = false) index
  (left_index : template_declared_application_head (value_task_left_form Γ t u A s parent) = Some index)
  (right_index : template_declared_application_head (value_task_right_form Γ t u A s parent) = Some index)
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) -> progress child) :
  progress (task_values Γ t u A s parent).
Proof.
  eapply template_ranked_neutral_value_comparison; [exact nonproof| | | |exact earlier].
  - exact (template_declared_application_neutral _ _ left_index).
  - exact (template_declared_application_neutral _ _ right_index).
  - intros ht hu T U st su left right smaller.
    exact (template_ranked_atomic_application wfΣ hInj hNorm translated (task_values Γ t u A s parent)
      Γ ht hu _ _ T U st su left right index left_index right_index (Nat.lt_le_incl _ _ smaller) earlier).
Qed.

Theorem template_ranked_atomic_type_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) H
  (left_head : C.whred Σ Γ A H) (normal_left : C.whnf Σ Γ H)
  (atomic : template_atomic_type_view (trans H))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  destruct (template_ranked_type_heads Γ A B s parent earlier) as [left [right [read_left read_right]]].
  pose proof (typed_left := C.deep_type_has_type Σ _ _ _ _ parent.(type_task_left)).
  pose proof (typed_right := C.deep_type_has_type Σ _ _ _ _ parent.(type_task_right)).
  pose proof (same := whnf_reduct_unique wfΣ hNorm hInj left.(head_task_red)
    left.(head_task_stop) left_head normal_left).
  eapply (template_atomic_type_comparison_progress declarations Σ (trans_local Γ) s
    (trans A) (trans B) (trans H) (trans right.(head_task_end))).
  - exact atomic.
  - eapply (template_certified_type_head_supported wfΣ hInj hNorm hComparison
      (s := s)); [|exact right.(head_task_stop)].
    exact (template_retained_red_typing wfΣ hInj hNorm hComparison _ right.(head_task_red) _ typed_right).
  - rw -same. exact (read_left _ typed_left).
  - exact (read_right _ typed_right).
Qed.

(** No head query is supplied by the caller here: the atomic form selects
    both the endpoint and its trace from the original type certificate. *)
Theorem template_ranked_atomic_form_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s)
  (atomic : template_atomic_type_form parent.(type_task_left_form))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  pose proof (cert := parent.(type_task_left)).
  unfold C.deep_type in cert. depelim cert.
  pose proof (view := template_certified_atomic_view _ cert2 atomic).
  unfold C.deep_red_type in cert1. depelim cert1.
  exact (template_ranked_atomic_type_comparison Γ A B s parent A'
    cert1_1 cert1_2 view earlier).
Qed.

Theorem template_ranked_projection_form_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s)
  (chain : template_projection_form parent.(type_task_left_form))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  pose proof (left := parent.(type_task_left)).
  pose proof (right := parent.(type_task_right)).
  unfold C.deep_type in left, right. depelim left. depelim right.
  pose proof (left_shape := template_certified_projection _ left2 chain).
  pose proof (right_shape := template_certified_neutral_shape _ right2).
  unfold C.deep_red_type in left1, right1. depelim left1. depelim right1.
  destruct (template_ranked_type_heads_at Γ A B s parent _ _ left1_1 left1_2
    right1_1 right1_2 earlier) as [read_left read_right].
  exact (template_projection_type_comparison_progress declarations Σ (trans_local Γ) s
    (trans A) (trans B) (trans A') (trans A'0) left_shape right_shape read_left read_right).
Qed.

(** The left projection form certifies that neither function nor record eta
    applies at the exposed type. Subject reductions may be nonempty: their
    original retained head tasks supply the bounds. *)
Theorem template_ranked_projection_value_comparison Γ t u A s
  (parent : template_value_task (Σ := Σ) Γ t u A s)
  (nonproof : Sort.is_sprop s = false)
  (chain : template_projection_form (value_task_left_form Γ t u A s parent))
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) -> progress child) :
  progress (task_values Γ t u A s parent).
Proof.
  destruct (template_ranked_value_heads Γ t u A s parent nonproof earlier)
    as [[[type_head_task read_type] [left_head_task read_left]] [right_head_task read_right]].
  pose proof (sorted := C.deep_type_has_type Σ _ _ _ _
    (C.deep_normal_boundary Σ _ _ _ _ _ _ parent.(value_task_left))).
  pose proof (readA := read_type _ sorted).
  pose proof (readt := read_left _ (C.normal_derivation_typing Σ _ parent.(value_task_left))).
  pose proof (readu := read_right _ (C.normal_derivation_typing Σ _ parent.(value_task_right))).
  pose proof (left := parent.(value_task_left)).
  pose proof (right := parent.(value_task_right)).
  unfold C.deep_normal in left, right.
  depelim left; [|discriminate nonproof]. depelim right; [|discriminate nonproof].
  unfold C.deep_red_type in left1, right1. depelim left1. depelim right1.
  pose proof (same_type_right := whnf_reduct_unique wfΣ hNorm hInj right1_1 right1_2
    left1_1 left1_2). subst A'0.
  unfold C.deep_red_term in left2, right2. depelim left2. depelim right2.
  destruct (template_projection_value_type _ left3 chain) as [type_cert without_eta].
  pose proof (left_shape := template_certified_projection _ left3 chain).
  pose proof (right_shape := template_certified_value_shape _ right3 without_eta).
  pose proof (same_type := whnf_reduct_unique wfΣ hNorm hInj type_head_task.(head_task_red)
    type_head_task.(head_task_stop) left1_1 left1_2).
  pose proof (same_left := whnf_reduct_unique wfΣ hNorm hInj left_head_task.(head_task_red)
    left_head_task.(head_task_stop) left2_1 left2_2).
  pose proof (same_right := whnf_reduct_unique wfΣ hNorm hInj right_head_task.(head_task_red)
    right_head_task.(head_task_stop) right2_1 right2_2).
  eapply (template_projection_head_comparison_progress declarations Σ (trans_local Γ)
    (trans A) s (trans t) (trans u) (trans A') (trans t') (trans t'0)).
  - exact (template_trans_not_product A' (proj1 without_eta)).
  - intros compare neutral.
    exact (template_certified_observations_without_eta Γ A' _ s type_cert without_eta
      compare neutral (trans_local Γ) (trans t') (trans t'0)).
  - exact left_shape.
  - exact right_shape.
  - now rw -same_type.
  - now rw -same_left.
  - now rw -same_right.
Qed.

(** Products with the same domain select their codomain certificates in
    exactly the context used by the executable comparison. *)
Theorem template_ranked_common_domain_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) na sa sb dom cod cod'
  (left_head : C.whred Σ Γ A (tProd na sa sb dom cod))
  (right_head : C.whred Σ Γ B (tProd na sa sb dom cod'))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  destruct (template_retained_product_codomain wfΣ hInj hNorm Γ A _ s
    parent.(type_task_left) na sa sb dom cod left_head) as [nB [left smaller_left]].
  destruct (template_retained_product_codomain wfΣ hInj hNorm Γ B _ s
    parent.(type_task_right) na sa sb dom cod' right_head) as [nB' [right smaller_right]].
  pose (bodies := ({| type_task_left := left; type_task_right := right |} :
    template_type_task (Σ := Σ) (Γ ,, vass na sa dom) cod cod' sb)).
  assert (body_smaller : template_task_lt
    (task_types _ _ _ _ bodies) (task_types Γ A B s parent)).
  { left. change (csize left + csize right < template_type_task_size parent).
    unfold template_type_task_size. lia. }
  pose proof (body_progress := earlier _ body_smaller).
  destruct (template_ranked_type_heads Γ A B s parent earlier)
    as [head_left [head_right [read_left read_right]]].
  pose proof (same_left := whnf_reduct_unique wfΣ hNorm hInj head_left.(head_task_red)
    head_left.(head_task_stop) left_head (C.dn_whnf_prod Σ Γ na sa sb dom cod)).
  pose proof (same_right := whnf_reduct_unique wfΣ hNorm hInj head_right.(head_task_red)
    head_right.(head_task_stop) right_head (C.dn_whnf_prod Σ Γ na sa sb dom cod')).
  eapply (template_common_domain_comparison_progress declarations Σ (trans_local Γ) s
    (trans A) (trans B) na (trans dom) (trans cod) (trans cod')).
  - change (eventually (fun fuel => template_whnf declarations universes fuel
      (trans_local Γ) (trans A) = Some (trans (tProd na sa sb dom cod)))).
    rw -same_left. exact (read_left _ (C.deep_type_has_type Σ _ _ _ _ parent.(type_task_left))).
  - change (eventually (fun fuel => template_whnf declarations universes fuel
      (trans_local Γ) (trans B) = Some (trans (tProd na sa sb dom cod')))).
    rw -same_right. exact (read_right _ (C.deep_type_has_type Σ _ _ _ _ parent.(type_task_right))).
  - destruct body_progress as [bound complete]. exists bound. intros fuel enough.
    destruct (complete fuel enough) as [answer computed]. exists answer.
    unfold isconv_template_direct, template_compare in computed |- *.
    rw (template_compare_type_sort_irrelevant declarations universes fuel _ _ sb).
    exact computed.
Qed.

Theorem template_ranked_disjoint_domain_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) na na' sa sb sb' dom dom' cod cod'
  (left_head : C.whred Σ Γ A (tProd na sa sb dom cod))
  (right_head : C.whred Σ Γ B (tProd na' sa sb' dom' cod'))
  (different : cumulSpec0 typing Σ Γ Conv dom dom' (tSort sa) -> False)
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  destruct (template_retained_product_domain wfΣ hInj hNorm Γ A _ s
    parent.(type_task_left) na sa sb dom cod left_head) as [nA [left smaller_left]].
  destruct (template_retained_product_domain wfΣ hInj hNorm Γ B _ s
    parent.(type_task_right) na' sa sb' dom' cod' right_head) as [nA' [right smaller_right]].
  pose (domains := ({| type_task_left := left; type_task_right := right |} :
    template_type_task (Σ := Σ) Γ dom dom' sa)).
  assert (domain_smaller : template_task_lt
    (task_types _ _ _ _ domains) (task_types Γ A B s parent)).
  { left. change (csize left + csize right < template_type_task_size parent).
    unfold template_type_task_size. lia. }
  destruct (template_ranked_type_heads_at Γ A B s parent _ _ left_head
    (C.dn_whnf_prod Σ Γ na sa sb dom cod) right_head
    (C.dn_whnf_prod Σ Γ na' sa sb' dom' cod') earlier) as [read_left read_right].
  eapply (template_rejected_domain_comparison_progress declarations Σ (trans_local Γ) s
    (trans A) (trans B) na na' (trans dom) (trans dom') (trans cod) (trans cod')).
  - exact read_left.
  - exact read_right.
  - destruct (earlier _ domain_smaller) as [bound complete].
    exists bound. intros fuel enough. rw (template_compare_types_at_sort declarations universes fuel _ sa).
    destruct (complete fuel enough) as [answer computed].
    assert (rejected : answer = false).
    { destruct answer; [|reflexivity]. exfalso.
      pose proof (typed_left := C.deep_type_has_type Σ _ _ _ _ left).
      pose proof (typed_right := C.deep_type_has_type Σ _ _ _ _ right).
      pose proof (sorted := type_Sort Σ Γ sa (typing_wf_local typed_left) (typing_wf_sort wfΣ typed_left)).
      destruct ((proj1 (template_direct_verdict wfΣ hInj hNorm hComparison guards compatible translated
        fuel sorted typed_left typed_right computed)) eq_refl) as [converted].
      exact (different converted). }
    now subst answer.
Qed.

Theorem template_ranked_product_relevance_mismatch Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) na na' sa sa' sb sb' dom dom' cod cod'
  (left_head : C.whred Σ Γ A (tProd na sa sb dom cod))
  (right_head : C.whred Σ Γ B (tProd na' sa' sb' dom' cod'))
  (different : na.(binder_relevance) <> na'.(binder_relevance))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  destruct (template_ranked_type_heads_at Γ A B s parent _ _ left_head
    (C.dn_whnf_prod Σ Γ na sa sb dom cod) right_head
    (C.dn_whnf_prod Σ Γ na' sa' sb' dom' cod') earlier) as [read_left read_right].
  exact (template_product_relevance_mismatch_progress declarations Σ (trans_local Γ) s
    (trans A) (trans B) na na' (trans dom) (trans dom') (trans cod) (trans cod')
    different read_left read_right).
Qed.

(** This is the function branch of comparison, rather than a head-evaluation
    premise: both eta applications are selected from the operands' retained
    derivations and compared using the joint induction hypothesis. *)
Theorem template_ranked_stopped_function_comparison Γ t u A s
  (parent : template_value_task (Σ := Σ) Γ t u A s)
  (nonproof : Sort.is_sprop s = false)
  (stopped_left : C.whnf Σ Γ t) (stopped_right : C.whnf Σ Γ u)
  na sa sb dom cod (type_head : C.whred Σ Γ A (tProd na sa sb dom cod))
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) -> progress child) :
  progress (task_values Γ t u A s parent).
Proof.
  destruct (template_retained_stopped_eta wfΣ hInj hNorm Γ t A _ _ s
    parent.(value_task_left) nonproof stopped_left na sa sb dom cod type_head)
    as [nf [nB [left smaller_left]]].
  destruct (template_retained_stopped_eta wfΣ hInj hNorm Γ u A _ _ s
    parent.(value_task_right) nonproof stopped_right na sa sb dom cod type_head)
    as [ng [nB' [right smaller_right]]].
  pose (bodies := ({| value_task_left := left; value_task_right := right |} :
    template_value_task (Σ := Σ) (Γ ,, vass na sa dom)
      (tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 t) (tRel 0))
      (tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 u) (tRel 0)) cod sb)).
  assert (body_smaller : template_task_lt
    (task_values _ _ _ _ _ bodies) (task_values Γ t u A s parent)).
  { left. change (csize left + csize right < template_value_task_size parent).
    unfold template_value_task_size. lia. }
  pose proof (body_progress := earlier _ body_smaller).
  destruct (template_value_type_head_smaller Γ t u A s parent nonproof) as [head smaller].
  pose proof (sorted := C.deep_type_has_type Σ _ _ _ _
    (C.deep_normal_boundary Σ _ _ _ _ _ _ parent.(value_task_left))).
  pose proof (same_head := whnf_reduct_unique wfΣ hNorm hInj head.(head_task_red)
    head.(head_task_stop) type_head (C.dn_whnf_prod Σ Γ na sa sb dom cod)).
  pose proof (head_progress := earlier _ smaller (tSort s) sorted).
  assert (product_sorted : typing Σ Γ (tProd na sa sb dom cod) (tSort s)).
  { exact (template_retained_red_typing wfΣ hInj hNorm hComparison _ type_head _ sorted). }
  eapply (template_function_comparison_progress declarations Σ
    (trans_local Γ) (trans A) s (trans t) (trans u) na (trans dom) (trans cod)).
  - change (eventually (fun fuel => template_whnf declarations universes fuel
      (trans_local Γ) (trans A) = Some (trans (tProd na sa sb dom cod)))).
    now rw -same_head.
  - change (eventually (fun fuel => ∑ answer,
      isconv_template_direct declarations universes fuel
        (trans_local (Γ ,, vass na sa dom)) (trans cod) s
        (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0])
        (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0]) = Some answer)).
    destruct body_progress as [bound complete]. exists bound. intros fuel enough.
    destruct (complete fuel enough) as [answer computed]. exists answer.
    unfold isconv_template_direct, template_compare in computed |- *.
    rw (template_compare_relevance_only declarations universes fuel _ _ s sb _ _
      (template_product_relevance wfΣ hInj product_sorted)).
    rw -(template_trans_eta na sa sb dom cod t) -(template_trans_eta na sa sb dom cod u).
    exact computed.
Qed.
(** Head evaluation needs only comparison progress: normalization provides
    its initial certificate, and the shared order discharges every recursive
    head call and every guard nested in that certificate. *)
Theorem template_ranked_progress_from_comparisons
  (comparisons : forall Γ A s t u, typing Σ Γ A (tSort s) ->
    typing Σ Γ t A -> typing Σ Γ u A ->
    eventually (fun fuel => ∑ answer,
      isconv_template_direct declarations universes fuel (trans_local Γ)
        (trans A) s (trans t) (trans u) = Some answer)) :
  forall task, progress task.
Proof.
  intro task. induction (template_task_lt_well_founded task) as [task predecessors earlier].
  destruct task as [Γ t parent|Γ A B s parent|Γ t u A s parent].
  - exact (template_ranked_head_body wfΣ hInj hNorm hComparison guards compatible translated Γ t parent earlier).
  - destruct (eqb_template_term (trans A) (trans B)) eqn:identical.
    { apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
      exists 0. intros fuel _. exists true. cbn [template_task_progress].
      rw identical. apply template_compare_reflexive. }
    destruct (template_projection_form_dec parent.(type_task_left_form)) as [chain|other].
    { exact (template_ranked_projection_form_comparison Γ A B s parent chain earlier). }
    destruct (template_declared_application_pair parent.(type_task_left_form) parent.(type_task_right_form))
      as [[index [left_index right_index]]|].
    { exact (template_ranked_atomic_application_types Γ A B s parent index left_index right_index earlier). }
    pose proof (left := C.deep_type_has_type Σ _ _ _ _ parent.(type_task_left)).
    pose proof (right := C.deep_type_has_type Σ _ _ _ _ parent.(type_task_right)).
    apply comparisons; [|exact left|exact right].
    exact (type_Sort Σ Γ s (typing_wf_local left) (typing_wf_sort wfΣ left)).
  - destruct (Sort.is_sprop s) eqn:irrelevant.
    { destruct s; try discriminate irrelevant.
      exact (template_ranked_proof_comparison Γ t u A parent). }
    destruct (eqb_template_term (trans t) (trans u)) eqn:identical.
    { apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
      exists 0. intros fuel _. exists true. cbn [template_task_progress].
      rw identical. apply template_compare_reflexive. }
    destruct (template_projection_form_dec (value_task_left_form Γ t u A s parent)) as [chain|other].
    { exact (template_ranked_projection_value_comparison Γ t u A s parent irrelevant chain earlier). }
    destruct (template_declared_application_pair (value_task_left_form Γ t u A s parent)
      (value_task_right_form Γ t u A s parent)) as [[index [left_index right_index]]|].
    { exact (template_ranked_atomic_application_values Γ t u A s parent irrelevant index left_index right_index earlier). }
    apply comparisons.
    + exact (C.deep_type_has_type Σ _ _ _ _
        (C.deep_normal_boundary Σ _ _ _ _ _ _ parent.(value_task_left))).
    + exact (C.normal_derivation_typing Σ _ parent.(value_task_left)).
    + exact (C.normal_derivation_typing Σ _ parent.(value_task_right)).
Qed.

Theorem template_type_head_progress_from_comparisons
  (comparisons : forall Γ A s t u, typing Σ Γ A (tSort s) ->
    typing Σ Γ t A -> typing Σ Γ u A ->
    eventually (fun fuel => ∑ answer,
      isconv_template_direct declarations universes fuel (trans_local Γ)
        (trans A) s (trans t) (trans u) = Some answer)) Γ A s
  (sorted : typing Σ Γ A (tSort s)) :
  template_type_head_complete Σ declarations universes Γ A s.
Proof.
  pose (query := template_query_of_typing wfΣ hNorm Γ A s sorted).
  pose (task := ({| head_task_end := query_head query;
    head_task_red := template_query_steps query;
    head_task_stop := template_query_head_normal query |} : template_head_task (Σ := Σ) Γ A)).
  exists (query_head query). split.
  - exact (template_query_conversion query, template_query_head_normal query).
  - exact (template_ranked_progress_from_comparisons comparisons (task_head Γ A task) (tSort s) sorted).
Qed.
End RankedComparisons.
