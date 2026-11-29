(* Distributed under the terms of the MIT license. *)
(** The existing annotated PCUIC surface correspondence supplies source
    witnesses even when the input's erasure hides universe lifts. *)

From Stdlib Require Import List Arith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNScopes TemplateLNClosing
  TemplateLNContexts TemplateLNTyping TemplateLNReduction TemplateLNBinderStep
  TemplateLNHeadComparison TemplateLNBeta TemplateConversion TemplateConversionSimulations
  TemplateConversionDeltaFreeSoundness TemplateConversionPartialProofs.
From MetaRocq.PCUIC Require Import PCUICAnnotatedProjection.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfAtoms OracleWhnfStatement OracleWhnfApp.
Import ListNotations.

Module TemplateLNRootSoundness.
Module L := TemplateLN.
Module C := TemplateLNContexts.
Module B := TemplateLNBinderStep.
Module H := TemplateLNHeadComparison.
Import TemplateLNReduction TemplateConversionSimulations.TemplateConversionReduction.

Local Ltac expose_atomic_erasure e :=
  cbn in e; try discriminate e;
  try (match type of e with context [trans ?f] => destruct (trans f) end; discriminate e);
  try (match type of e with context [map trans ?args] => destruct args end; discriminate e);
  try (match goal with prim : prim_val |- _ => destruct prim as [? []]; discriminate e end).

Lemma instantiate_one_surface rho value body after :
  B.instantiate_one value body = Some after ->
  TemplateSyntaxSharing.shared_subst0 [L.close rho value] (L.close_at 1 rho body) =
  L.close rho after.
Proof.
  unfold B.instantiate_one.
  destruct (Nat.eqb (TemplateLNScopes.loose_range value) 0) eqn:closed; [|discriminate].
  intros [= <-]. apply Nat.eqb_eq in closed.
  assert (scoped : L.locally_closed value).
  { apply TemplateLNScopes.loose_range_scoped. now rewrite closed. }
  change (TemplateSyntaxSharing.shared_subst [L.close rho value] 0
    (L.close_at 1 rho body) = L.close rho (L.instantiate [value] body)).
  rewrite TemplateSyntaxSharing.shared_subst_exact.
  symmetry. now apply TemplateLNClosing.close_single_substitution.
Qed.

Lemma step_surface delta raw after :
  (match raw with L.fvar _ => False | _ => True end) ->
  B.step delta Relevant raw = Some after ->
  template_surface_step (L.close (C.assignment delta) raw) =
    Some (L.close (C.assignment delta) after).
Proof.
  destruct raw; intros surface stepped; cbn [B.step] in stepped; try discriminate;
    try contradiction.
  - cbn [L.close L.close_at template_surface_step].
    f_equal. now apply instantiate_one_surface.
  - destruct raw; cbn in stepped; try discriminate.
    destruct l as [|value rest]; [discriminate|].
    destruct (B.instantiate_one value raw2) as [head|] eqn:reduced; cbn in stepped;
      [|discriminate].
    injection stepped as <-.
    pose proof (instantiate_one_surface (C.assignment delta) _ _ _ reduced) as agrees.
    destruct rest as [|extra tail].
    + cbn [L.close L.close_at map Ast.mkApps template_surface_step]. now rewrite agrees.
    + cbn [L.close L.close_at map Ast.mkApps template_surface_step].
      change (Some (Ast.mkApps
        (TemplateSyntaxSharing.shared_subst0 [L.close (C.assignment delta) value]
          (L.close_at 1 (C.assignment delta) raw2))
        (map (L.close (C.assignment delta)) (extra :: tail))) =
        Some (Ast.mkApps (L.close (C.assignment delta) head)
          (map (L.close (C.assignment delta)) (extra :: tail)))).
      now rewrite agrees.
Qed.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma).
Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations).
Context (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma).
Context (delta : C.context) (Gamma : context)
  (realization : TemplateLNTyping.realizes Sigma delta Gamma).
Context (carrier : term) (s : sort)
  (carrier_sorted : Sigma ⨾ Gamma ⊢ carrier : tSort s)
  (carrier_relevant : Sort.is_sprop s = false).
Context (unfolds : kername -> bool).

Lemma root_local_reaches x after source :
  B.step delta Relevant (L.fvar x) = Some after ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) (L.fvar x) ->
  reaches (Σ := Sigma) Gamma source (L.close (C.assignment delta) after).
Proof.
  cbn [B.step].
  destruct (C.lookup x delta) as [[n d]|] eqn:selected; [|discriminate].
  destruct (C.binder d).(binder_relevance) eqn:relevant; [|discriminate].
  intros stored typed erased.
  destruct (annotated_stored_definition wfSigma delta Gamma x n d after
    realization selected stored relevant) as [decl [found observed]].
  destruct (C.lookup_position _ _ _ _ selected) as [position _].
  change (trans source = Ast.tRel (C.position x delta)) in erased.
  rewrite position in erased.
  eapply (reaches_lifts wfSigma hInj hNorm Gamma (Ast.tRel n)).
  - intros t plain relt shape. destruct t; try contradiction plain; expose_atomic_erasure shape.
    injection shape as ->.
    eapply (reaches_conv wfSigma); [exact (step_converted _ _ _ _ _ _ observed)|].
    rewrite <- (destination_erasure _ _ _ _ _ _ observed). apply reaches_refl.
  - exists carrier, s. repeat split; assumption.
  - exact erased.
Qed.

Lemma root_constant_reaches kn u after source :
  B.step_constant declarations unfolds delta Relevant kn u = Some after ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) (L.constant kn u) ->
  reaches (Σ := Sigma) Gamma source (L.close (C.assignment delta) after).
Proof.
  intros stepped typed erased.
  eapply (reaches_lifts wfSigma hInj hNorm Gamma (Ast.tConst kn u)).
  - intros t plain relt shape. destruct t; try contradiction plain; expose_atomic_erasure shape.
    injection shape as -> ->.
    destruct relt as [T [sort [typed_t _]]].
    pose proof (B.step_constant_sound wfSigma declarations unfolds delta Gamma Relevant kn u after T
      translated typed_t stepped) as observed.
    eapply (reaches_conv wfSigma); [exact (step_converted _ _ _ _ _ _ observed)|].
    rewrite <- (destination_erasure _ _ _ _ _ _ observed). apply reaches_refl.
  - exists carrier, s. repeat split; assumption.
  - exact erased.
Qed.

Lemma root_sound raw after source :
  B.root declarations unfolds delta Relevant raw = Some after ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) raw ->
  ∥ annotated_step (Sigma := Sigma) delta Gamma raw after source carrier ∥.
Proof.
  intros stepped typed erased.
  assert (reached : reaches (Σ := Sigma) Gamma source (L.close (C.assignment delta) after)).
  { destruct raw; cbn [B.root] in stepped;
      try solve [eapply root_local_reaches; eassumption
                |eapply root_constant_reaches; eassumption].
    all: lazymatch type of stepped with
     | B.step _ _ ?raw = Some ?value =>
         pose proof (step_surface delta raw value I stepped) as surface end;
      rewrite <- erased in surface;
      destruct (template_surface_step_sound wfSigma hInj hNorm
        typed surface) as [result [result_erased converted]];
      eapply (reaches_conv wfSigma); [exact converted|rewrite <- result_erased; apply reaches_refl]. }
  destruct (reached _ typed) as [[result [result_erased converted]]].
  constructor.
  exact {| destination := result; source_typed := typed;
    destination_typed := snd (conv_typing wfSigma Gamma _ _ _ converted);
    step_converted := converted; source_erasure := erased; destination_erasure := result_erased |}.
Qed.

End Soundness.

Section Spine.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma).
Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations).
Context (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma).
Context (delta : C.context) (Gamma : context)
  (realization : TemplateLNTyping.realizes Sigma delta Gamma).
Context (unfolds : kername -> bool).

Lemma unfoldable_head_answer head next :
  B.unfoldable_head head = true ->
  B.root declarations unfolds delta Relevant head = Some next ->
  head_answer (Σ := Sigma) Gamma (L.close (C.assignment delta) head)
    (L.close (C.assignment delta) next).
Proof.
  intros unfoldable stepped. split.
  - intros source [A [s [typed [sorted relevant]]]] erased.
    destruct (root_sound wfSigma translated hInj hNorm delta Gamma realization
      A s sorted relevant unfolds head next source stepped typed erased)
      as [[result _ _ converted _ exact_erasure]].
    eapply (reaches_conv wfSigma); [exact converted|].
    rewrite <- exact_erasure. apply reaches_refl.
  - destruct head; cbn in unfoldable; try discriminate; exact I.
Qed.

Lemma spine_root_sound carrier s
  (sorted : Sigma ⨾ Gamma ⊢ carrier : tSort s)
  (relevant : Sort.is_sprop s = false)
  raw after source :
  B.spine_root declarations unfolds delta Relevant raw = Some after ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) raw ->
  ∥ annotated_step (Sigma := Sigma) delta Gamma raw after source carrier ∥.
Proof.
  unfold B.spine_root.
  destruct (B.root declarations unfolds delta Relevant raw) as [next|] eqn:root_step.
  - intros [= <-] typed erased.
    exact (root_sound wfSigma translated hInj hNorm delta Gamma realization
      carrier s sorted relevant unfolds _ _ _ root_step typed erased).
  - destruct raw; try discriminate.
    destruct l as [|a args]; [discriminate|].
    destruct (B.unfoldable_head raw) eqn:head; [|discriminate].
    destruct (B.root declarations unfolds delta Relevant raw) as [next|] eqn:stepped;
      [|discriminate].
    intros [= <-] typed erased.
    assert (atomic : Ast.isApp (L.close (C.assignment delta) raw) = false).
    { destruct raw; cbn in head; try discriminate; reflexivity. }
    pose proof (unfoldable_head_answer raw next head stepped) as answer.
    pose proof (spine_head wfSigma hInj hNorm Gamma _ _ atomic answer source
      (map (L.close (C.assignment delta)) (a :: args))) as reached.
    assert (source_relevant : typed_relevant (Σ := Sigma) Gamma source).
    { exists carrier, s. repeat split; assumption. }
    specialize (reached source_relevant erased).
    destruct (reached carrier typed) as [[result [exact_erasure converted]]].
    constructor.
    refine {| destination := result; source_typed := typed;
      destination_typed := snd (conv_typing wfSigma Gamma _ _ _ converted);
      step_converted := converted; source_erasure := erased |}.
    exact exact_erasure.
Qed.

Lemma batch_beta_sound carrier s
  (sorted : Sigma ⨾ Gamma ⊢ carrier : tSort s)
  (relevant : Sort.is_sprop s = false)
  raw after source :
  B.batch_beta raw = Some after ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) raw ->
  ∥ annotated_step (Sigma := Sigma) delta Gamma raw after source carrier ∥.
Proof.
  destruct raw; try discriminate.
  destruct l as [|a [|b rest]]; try discriminate.
  unfold B.batch_beta.
  destruct (forallb (fun x => Nat.eqb (TemplateLNScopes.loose_range x) 0)
    (a :: b :: rest)) eqn:closed; [|discriminate].
  destruct (B.drop_lambdas (length (a :: b :: rest)) raw) as [body|] eqn:peeled;
    [|discriminate].
  intros [= <-] typed erased.
  apply forallb_Forall in closed.
  assert (values : Forall L.locally_closed (a :: b :: rest)).
  { eapply Forall_impl; [exact closed|].
    intros x names. apply Nat.eqb_eq in names.
    apply TemplateLNScopes.loose_range_scoped. now rewrite names. }
  destruct (B.drop_lambdas_shape _ _ _ peeled) as [[|[na A] binders] [size shape]];
    [discriminate|].
  subst raw.
  assert (length binders = length (b :: rest)) as lengths by (now injection size).
  set (rho := C.assignment delta) in *.
  assert (first_step : template_surface_step (trans source) =
    Some (Ast.mkApps
      (Ast.subst [L.close rho a] 0 (L.close_at 1 rho (TemplateLNBeta.lambdas binders body)))
      (map (L.close rho) (b :: rest)))).
  { rewrite erased. cbn [L.close L.close_at TemplateLNBeta.lambdas map Ast.mkApps
      template_surface_step].
    change (TemplateSyntaxSharing.shared_subst0 [L.close rho a]
      (L.close_at 1 rho (TemplateLNBeta.lambdas binders body))) with
      (TemplateSyntaxSharing.shared_subst [L.close rho a] 0
        (L.close_at 1 rho (TemplateLNBeta.lambdas binders body))).
    now rewrite TemplateSyntaxSharing.shared_subst_exact. }
  destruct (template_surface_step_sound wfSigma hInj hNorm typed first_step)
    as [middle [middle_erased first_conversion]].
  destruct (conv_typing wfSigma _ _ _ _ first_conversion) as [_ middle_typed].
  assert (middle_relevant : typed_relevant (Σ := Sigma) Gamma middle).
  { exists carrier, s. repeat split; assumption. }
  pose proof (reaches_beta_spine wfSigma hInj hNorm Gamma
    (map (L.close rho) (b :: rest)) (L.close rho a) []
    (L.close_at 1 rho (TemplateLNBeta.lambdas binders body)) middle
    eq_refl middle_relevant middle_erased) as reached.
  rewrite TemplateLNBeta.close_beta_spine in reached by assumption.
  destruct (reaches_conv wfSigma _ _ _ _ _ first_conversion reached carrier typed)
    as [[result [result_erased converted]]].
  constructor.
  exact {| destination := result; source_typed := typed;
    destination_typed := snd (conv_typing wfSigma Gamma _ _ _ converted);
    step_converted := converted; source_erasure := erased; destination_erasure := result_erased |}.
Qed.

Lemma reassociate_closes rho raw after :
  B.reassociate raw = Some after -> L.close rho raw = L.close rho after.
Proof.
  destruct raw; try discriminate.
  destruct raw; try discriminate.
  intros [= <-]. cbn [L.close L.close_at].
  now rewrite AstUtils.mkApps_app, map_app.
Qed.

Lemma projection_beta_reaches raw after source carrier s :
  Sigma ⨾ Gamma ⊢ carrier : tSort s ->
  Sort.is_sprop s = false ->
  B.projection_beta raw = Some after ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) raw ->
  reaches (Σ := Sigma) Gamma source (L.close (C.assignment delta) after).
Proof.
  intros sorted relevant selected typed erased.
  destruct raw; try discriminate.
  destruct raw; try discriminate.
  destruct raw; try discriminate.
  match type of selected with
  | B.projection_beta (L.proj _ (L.app (L.constructor _ ?index _) _)) = _ =>
      destruct index; try discriminate
  end.
  cbn [B.projection_beta] in selected.
  match type of selected with
  | (if ?decision then _ else _) = _ =>
      destruct decision eqn:family; [|discriminate]
  end.
  apply eqb_eq in family; subst.
  cbn [L.close L.close_at] in erased.
  match type of erased with
  | _ = ?projected => eapply (reaches_lifts wfSigma hInj hNorm Gamma projected)
  end.
  - intros subject plain relt shape. destruct subject; try contradiction plain; expose_atomic_erasure shape.
    injection shape as same_projection same_subject; subst.
    intros assigned checked.

    assert (received : AstUtils.decompose_app (trans subject) =
      (Ast.tConstruct p.(proj_ind) 0 t, map (L.close (C.assignment delta)) l)).
    { rewrite same_subject. destruct l; reflexivity. }
    assert (field : nth_error (map (L.close (C.assignment delta)) l)
      (p.(proj_npars) + p.(proj_arg)) = Some (L.close (C.assignment delta) after)).
    { now rewrite nth_error_map, selected. }
    destruct (TemplateDeltaFreeSource.result_projection wfSigma hNorm hInj hHeads
      _ _ _ _ _ _ _ _ _ _ checked received field)
      as [[target [exact_target [_ converted]]]].
    constructor. exists target. split; [now inversion exact_target|exact converted].
  - exists carrier, s. repeat split; assumption.
  - exact erased.
Qed.

Lemma projection_receiver_reaches carrier s p receiver next source :
  Sigma ⨾ Gamma ⊢ carrier : tSort s ->
  Sort.is_sprop s = false ->
  (forall A r t, Sigma ⨾ Gamma ⊢ A : tSort r -> Sort.is_sprop r = false ->
    Sigma ⨾ Gamma ⊢ t : A -> trans t = L.close (C.assignment delta) receiver ->
    ∥ annotated_step (Sigma := Sigma) delta Gamma receiver next t A ∥) ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) (L.proj p receiver) ->
  reaches (Σ := Sigma) Gamma source (L.close (C.assignment delta) (L.proj p next)).
Proof.
  intros sorted relevant receiver_step typed erased.
  cbn [L.close L.close_at] in erased.
  eapply (reaches_lifts wfSigma hInj hNorm Gamma
    (Ast.tProj p (L.close (C.assignment delta) receiver))).
  - intros t plain relt shape. destruct t; try contradiction plain; expose_atomic_erasure shape.
    injection shape as same_projection same_receiver; subst.
    destruct relt as [A [r [checked [sorted_A relevant_A]]]].
    destruct (annotated_projection_inversion checked)
      as [md [id [cd [pd [decl [instance_ok [receiver_typed _]]]]]]].
    assert (rel_A : is_relevant typing Sigma Gamma A).
    { exists r. split; [exact sorted_A|].
      constructor. destruct r; cbn in *; first [reflexivity | discriminate]. }
    destruct (TemplateConversionPartialEndpoint.template_projection_scrutinee_relevant
      wfSigma hInj hNorm checked rel_A receiver_typed)
      as [receiver_sort [receiver_sorted [receiver_relevance]]].
    assert (not_proof : Sort.is_sprop receiver_sort = false).
    { destruct receiver_sort; cbn in *; first [reflexivity | discriminate]. }
    destruct (receiver_step _ _ _ receiver_sorted not_proof receiver_typed same_receiver)
      as [observed].
    change (reaches (Σ := Sigma) Gamma (tProj p ui params s0 t)
      (Ast.tProj p (L.close (C.assignment delta) next))).
    apply (reaches_proj wfSigma).
    eapply (reaches_conv wfSigma); [exact (step_converted _ _ _ _ _ _ observed)|].
    rewrite <- (destination_erasure _ _ _ _ _ _ observed). apply reaches_refl.
  - exists carrier, s. repeat split; assumption.
  - exact erased.
Qed.

Lemma numeral_view_reaches carrier s raw after source :
  Sigma ⨾ Gamma ⊢ carrier : tSort s ->
  Sort.is_sprop s = false ->
  B.numeral_view raw = Some after ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) raw ->
  reaches (Σ := Sigma) Gamma source
    (L.close (C.assignment delta) after).
Proof.
  intros sorted relevant viewed typed erased.
  destruct raw as [i|x|sx|kn u|ind u|ind j u|ind value|na A T|na A body|
    na v A body|head args|p receiver]; cbn [B.numeral_view] in viewed; try discriminate.
  assert (closed_view : L.close (C.assignment delta) after = Ast.native_nat_constructor ind value).
  { unfold Ast.native_nat_constructor.
    destruct (NatLit.pred_view value); now injection viewed as <-. }
  rewrite closed_view.
  change (trans source = Ast.tNat ind value) in erased.
  eapply (reaches_lifts wfSigma hInj hNorm Gamma (Ast.tNat ind value)).
  - intros t plain relt shape. destruct t; try contradiction plain; expose_atomic_erasure shape.
    injection shape as -> ->.
    destruct relt as [T [sort [typed_t _]]].
    rewrite <- trans_nat_literal_view.
    eapply (reaches_step wfSigma hInj hHeads hNorm); [exact typed_t | apply PCUICDeepNormal.dn_nat_literal | apply reaches_refl].
  - exists carrier, s. repeat split; assumption.
  - exact erased.
Qed.
Lemma comparison_base_sound carrier s
  (sorted : Sigma ⨾ Gamma ⊢ carrier : tSort s)
  (relevant : Sort.is_sprop s = false)
  raw after source :
  B.comparison_base declarations unfolds delta raw = Some after ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) raw ->
  ∥ annotated_step (Sigma := Sigma) delta Gamma raw after source carrier ∥.
Proof.
  unfold B.comparison_base.
  destruct (B.numeral_view raw) as [view|] eqn:viewed.
  { intros [= <-] typed erased.
    destruct (numeral_view_reaches _ _ _ _ _ sorted relevant viewed typed erased
      carrier typed) as [[target [exact_target converted]]].
    constructor.
    exact {| destination := target; source_typed := typed;
      destination_typed := snd (conv_typing wfSigma Gamma _ _ _ converted);
      step_converted := converted; source_erasure := erased;
      destination_erasure := exact_target |}. }
  unfold B.comparison_nonliteral.
  destruct (B.projection_beta raw) as [field|] eqn:projected.
  { intros [= <-] typed erased.
    destruct (projection_beta_reaches _ _ _ _ _ sorted relevant projected typed erased
      carrier typed) as [[target [exact_target converted]]].
    constructor.
    exact {| destination := target; source_typed := typed;
      destination_typed := snd (conv_typing wfSigma Gamma _ _ _ converted);
      step_converted := converted; source_erasure := erased;
      destination_erasure := exact_target |}. }
  destruct (B.reassociate raw) as [joined|] eqn:reassociated.
  { intros [= <-] typed erased. constructor.
    refine {| destination := source; source_typed := typed;
      destination_typed := typed; step_converted := conv_Refl _ _ _ _ _ typed;
      source_erasure := erased |}.
    now rewrite <- (reassociate_closes _ _ _ reassociated). }
  destruct (B.batch_beta raw) as [result|] eqn:batched.
  - intros [= <-]. eapply batch_beta_sound; eassumption.
  - exact (spine_root_sound carrier s sorted relevant raw after source).
Qed.

Lemma comparison_root_sound carrier s
  (sorted : Sigma ⨾ Gamma ⊢ carrier : tSort s)
  (relevant : Sort.is_sprop s = false)
  raw after source :
  B.comparison_root declarations unfolds delta Relevant raw = Some after ->
  Sigma ⨾ Gamma ⊢ source : carrier ->
  trans source = L.close (C.assignment delta) raw ->
  ∥ annotated_step (Sigma := Sigma) delta Gamma raw after source carrier ∥.
Proof.
  revert carrier s sorted relevant after source.
  induction raw as [i|x|sort|kn u|i u|i n u|i n|na A IH_A T IH_T|
    na A IH_A body IH_body|na value IH_value A IH_A body IH_body|
    head args IH_head IH_args|p receiver IH_receiver] using L.term_induction;
    intros carrier s sorted relevant after source stepped typed erased;
    cbn [B.comparison_root] in stepped;
    match type of stepped with
    | (match B.comparison_base declarations unfolds delta ?raw with _ => _ end) = _ =>
        destruct (B.comparison_base declarations unfolds delta raw) as [target|] eqn:base;
        [injection stepped as <-; eapply comparison_base_sound; eassumption|]
    end; try discriminate.
  - destruct head as [j|y|sort'|kn' u'|j u'|j k u'|j k|na A T|
      na A body|na value A body|f ts|p receiver]; try discriminate.
    destruct args as [|first rest]; [discriminate|].
    destruct (B.comparison_root declarations unfolds delta Relevant (L.proj p receiver))
      as [next|] eqn:head_step; [|discriminate].
    injection stepped as <-.
    assert (head_answer_here : head_answer (Σ := Sigma) Gamma
      (L.close (C.assignment delta) (L.proj p receiver)) (L.close (C.assignment delta) next)).
    { split; [|exact I].
      intros t [T [r [t_typed [T_sorted T_relevant]]]] t_erased.
      destruct (IH_head T r T_sorted T_relevant next t eq_refl t_typed t_erased)
        as [observed].
      eapply (reaches_conv wfSigma); [exact (step_converted _ _ _ _ _ _ observed)|].
      rewrite <- (destination_erasure _ _ _ _ _ _ observed). apply reaches_refl. }
    pose proof (spine_head wfSigma hInj hNorm Gamma
      (L.close (C.assignment delta) (L.proj p receiver))
      (L.close (C.assignment delta) next) eq_refl head_answer_here source
      (map (L.close (C.assignment delta)) (first :: rest))) as reached.
    assert (source_relevant : typed_relevant (Σ := Sigma) Gamma source)
      by (exists carrier, s; repeat split; assumption).
    destruct (reached source_relevant erased carrier typed) as [[target [exact_target converted]]].
    constructor.
    refine {| destination := target; source_typed := typed;
      destination_typed := snd (conv_typing wfSigma Gamma _ _ _ converted);
      step_converted := converted; source_erasure := erased |}.
    exact exact_target.
  - destruct (B.comparison_root declarations unfolds delta Relevant receiver)
      as [next|] eqn:receiver_step; [|discriminate].
    injection stepped as <-.
    assert (step_receiver : forall A r t, Sigma ⨾ Gamma ⊢ A : tSort r ->
      Sort.is_sprop r = false -> Sigma ⨾ Gamma ⊢ t : A ->
      trans t = L.close (C.assignment delta) receiver ->
      ∥ annotated_step (Sigma := Sigma) delta Gamma receiver next t A ∥).
    { intros. eapply IH_receiver; try eassumption. reflexivity. }
    destruct (projection_receiver_reaches _ _ _ _ _ _
      sorted relevant step_receiver typed erased carrier typed) as [[target [exact_target converted]]].
    constructor.
    refine {| destination := target; source_typed := typed;
      destination_typed := snd (conv_typing wfSigma Gamma _ _ _ converted);
      step_converted := converted; source_erasure := erased |}.
    exact exact_target.
Qed.

Context (carrier : term) (s : sort)
  (carrier_sorted : Sigma ⨾ Gamma ⊢ carrier : tSort s)
  (carrier_relevant : Sort.is_sprop s = false).

(** Entry point for two already typed operands at a relevant carrier. *)
Theorem compare_root_sound
  (hComparison : DeclarativeComparisonInjectivity Sigma)
  fuel left right source_left source_right :
  H.compare (B.comparison_root declarations unfolds delta Relevant) fuel delta left right = Some true ->
  Sigma ⨾ Gamma ⊢ source_left : carrier ->
  Sigma ⨾ Gamma ⊢ source_right : carrier ->
  trans source_left = L.close (C.assignment delta) left ->
  trans source_right = L.close (C.assignment delta) right ->
  ∥ Sigma ⨾ Gamma ⊢ source_left ≡ source_right : carrier ∥.
Proof.
  exact (H.compare_sound wfSigma delta Gamma carrier
    (B.comparison_root declarations unfolds delta Relevant)
    (comparison_root_sound carrier s carrier_sorted carrier_relevant) hInj hHeads hNorm hComparison
    fuel left right source_left source_right).
Qed.

End Spine.
End TemplateLNRootSoundness.
