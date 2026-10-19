(* Distributed under the terms of the MIT license. *)
(** Direct comparison follows retained requests of the annotated checker.
    Origins and annotations occur only in the proof of sufficient fuel. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
  TemplateConversionCorrectness TemplateConversionCompleteness
  TemplateConversionComparisonProgress TemplateConversionApplicationProgress TemplateMetadataCompleteness TemplateFixpointCompleteness
  PCUICSafeConversionComplete PCUICConversionCongruence.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Requests.
Context {cf : checker_flags} {Σ : global_env_ext}
  (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_origin_run (p : origin_view_problem (Σ := Σ)) fuel : option bool :=
  let q := p.(origin_request) in
  match q.(problem_kind) with
  | CompareValue => isconv_template_direct declarations universes fuel
      (trans_local q.(problem_context)) (trans q.(problem_type)) q.(problem_sort)
      (trans q.(problem_left)) (trans q.(problem_right))
  | CompareNeutral => template_compare_neutral declarations universes fuel
      (trans_local q.(problem_context)) (trans q.(problem_left)) (trans q.(problem_right))
  end.

Definition template_origin_progress (p : origin_view_problem (Σ := Σ)) : Type :=
  eventually (fun fuel => ∑ answer, template_origin_run p fuel = Some answer).
End Requests.

Section Products.
Context (declarations : Ast.Env.global_declarations) (constraints : UnivConstraintSet.t).
Local Abbreviation universes := (template_constraint_universes constraints).

Lemma template_dependent_product_progress Γ S s na nb dom other cod body answer
  (relevance : na.(binder_relevance) = nb.(binder_relevance))
  (domain : eventually (fun fuel =>
    template_compare_types (template_compare_with fuel (template_compare_worker declarations universes fuel))
      Γ dom other = Some answer))
  (codomain : answer = true -> eventually (fun fuel => ∑ result,
    template_compare_types (template_compare_with fuel (template_compare_worker declarations universes fuel))
      (Ast.Env.vass na dom :: Γ) cod body = Some result)) :
  eventually (fun fuel => ∑ result, isconv_template_direct declarations universes fuel Γ
    (Ast.tSort S) s (Ast.tProd na dom cod) (Ast.tProd nb other body) = Some result).
Proof.
  apply template_comparison_worker_progress. destruct answer.
  - destruct (eventually_pair _ _ domain (codomain eq_refl)) as [bound complete].
    exists (Datatypes.S (Datatypes.S bound)). intros [|[|fuel]] enough; try lia.
    destruct (complete (Datatypes.S fuel) ltac:(lia)) as [domains [result bodies]].
    rw template_compare_worker_step.
    change (∑ result, (if eqb na.(binder_relevance) nb.(binder_relevance) then
      template_and (template_compare_types
        (template_compare_with (Datatypes.S fuel) (template_compare_worker declarations universes (Datatypes.S fuel))) Γ dom other)
        (fun _ => template_compare_types
          (template_compare_with (Datatypes.S fuel) (template_compare_worker declarations universes (Datatypes.S fuel)))
          (Ast.Env.vass na dom :: Γ) cod body) else Some false) = Some result).
    rw relevance ReflectEq.eqb_refl domains. exists result. exact bodies.
  - destruct domain as [bound complete].
    exists (Datatypes.S (Datatypes.S bound)). intros [|[|fuel]] enough; try lia.
    rw template_compare_worker_step.
    change (∑ result, (if eqb na.(binder_relevance) nb.(binder_relevance) then
      template_and (template_compare_types
        (template_compare_with (Datatypes.S fuel) (template_compare_worker declarations universes (Datatypes.S fuel))) Γ dom other)
        (fun _ => template_compare_types
          (template_compare_with (Datatypes.S fuel) (template_compare_worker declarations universes (Datatypes.S fuel)))
          (Ast.Env.vass na dom :: Γ) cod body) else Some false) = Some result).
    rw relevance ReflectEq.eqb_refl (complete (Datatypes.S fuel) ltac:(lia)).
    exists false. reflexivity.
Qed.
End Products.

Section Simulation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ))
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation progress := (template_origin_progress declarations).

(** Once progress is known, its result is the existing annotated checker's
    decision. This uses agreement on returned answers, not a termination
    premise about the direct checker. *)
Lemma template_origin_value_agreement p
  (value : p.(origin_request).(problem_kind) = CompareValue)
  (terminates : progress p) :
  eventually (fun fuel => template_origin_run declarations p fuel = Some
    (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      p.(origin_request).(problem_left_typed) p.(origin_request).(problem_right_typed)
      p.(origin_request).(problem_type_sorted)))).
Proof.
  destruct terminates as [bound complete]. exists bound. intros fuel enough.
  destruct (complete fuel enough) as [answer computed].
  unfold template_origin_run in computed |- *. rw value in computed |- *.
  pose proof (same := template_direct_certified_agreement wfΣ hInj hNorm hComparison
    guards compatible translated fuel p.(origin_request).(problem_left_typed)
    p.(origin_request).(problem_right_typed) p.(origin_request).(problem_type_sorted) computed).
  now rw -same.
Qed.

(** Use the annotated checker's original order on both sides. The common
    context can change after a domain comparison; the right certificate
    remains in its own context and is never normalized afresh. *)
Lemma template_origin_product_select (parent : origin_view_problem (Σ := Σ)) na sa sb dom cod na' sa' sb' dom' cod' S S'
  (type_shape : parent.(origin_request).(problem_type) = tSort S)
  (own_shape : parent.(request_origin).(origin_type) = tSort S')
  (left_shape : parent.(origin_request).(problem_left) = tProd na sa sb dom cod)
  (right_shape : parent.(origin_request).(problem_right) = tProd na' sa' sb' dom' cod')
  (value : parent.(origin_request).(problem_kind) = CompareValue)
  (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
  (supported : origin_forest_supported parent) q (o : view_problem_origin q)
  (left : product_request_component parent.(origin_request).(problem_context) na sa sb dom cod q)
  (right : product_origin_component parent.(request_origin).(origin_context) na' sa' sb' dom' cod' q o) :
  origin_forest_lt {| origin_request := q; request_origin := o |} parent.
Proof.
  assert (left_supported : view_problem_supported parent.(origin_request)).
  { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
  assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
  { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
  assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
  { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
  apply (origin_forest_components_lower _ parent supported).
  - unshelve eapply (retained_product_component_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      parent.(origin_request) na sa sb dom cod S value type_shape nonproof _ left_supported q left).
    rw left_shape. exact (sq (C.dn_red_refl Σ _ _)).
  - unshelve eapply (retained_product_component_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      (origin_problem parent.(request_origin)) na' sa' sb' dom' cod' S' value own_shape own_nonproof
      _ right_supported (origin_problem o)
      (product_origin_component_intrinsic _ _ _ _ _ _ q o right)).
    change (∥ C.whred Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)
      (tProd na' sa' sb' dom' cod') ∥).
    rw right_shape. exact (sq (C.dn_red_refl Σ _ _)).
Qed.
(** The bare reader uses the inferred product, which can differ from the
    application's cache. Select its actual argument certificate rather than
    the cached-domain certificate selected by the annotated driver. *)
Lemma template_origin_inferred_argument_lower (parent : view_problem (Σ := Σ))
  na sa sb dom cod f arg T name sd sc domain codomain
  (neutral : parent.(problem_kind) = CompareNeutral)
  (shape : parent.(problem_left) = tApp na sa sb dom cod f arg)
  (atomic : template_declared_head f)
  (principal : template_declared_head_type (Σ := Σ) parent.(problem_context) f T)
  (expose : C.whred Σ parent.(problem_context) T (tProd name sd sc domain codomain))
  (supported : view_problem_supported parent) q
  (component : (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
    (CompareValue, parent.(problem_context), arg, domain, sd)) :
  view_problem_retained_lt q parent.
Proof.
  destruct parent as [Γ t u U sr kind ht hu hs]. cbn in *. subst kind t.
  split; [exact supported|]. intros certificate represented.
  change (exists n A s (normal : C.deep_neutral Σ Γ (tApp na sa sb dom cod f arg) n A s),
    certificate = pack_comparison_certificate normal) in represented.
  destruct represented as [n [A [s [normal ->]]]].
  destruct (template_retained_declared_application _ normal na sa sb dom cod f arg eq_refl atomic)
    as [view smaller].
  destruct view as [name' sd' sc' domain' codomain' sort' head_form arg_form domain_form product_form
    head_cert argument_cert product_cert].
  cbn [app_certificate_head app_certificate_argument] in smaller.
  destruct (template_declared_head_trace _ head_cert atomic)
    as [T' [trace [[declared sorted] trace_size]]].
  pose proof (same_type := template_declared_head_type_unique wfΣ Γ f T' T declared principal).
  subst T'.
  pose proof (same_product := whnf_reduct_unique wfΣ hNorm hInj trace
    (C.dn_whnf_prod Σ Γ name' sd' sc' domain' codomain') expose
    (C.dn_whnf_prod Σ Γ name sd sc domain codomain)).
  injection same_product as names domainsorts codomainsorts domains codomains.
  subst name' sd' sc' domain' codomain'.
  destruct q as [qΓ qt qu qA qs qkind qht qhu qhs]. cbn in component. noconf component.
  exists (pack_comparison_certificate argument_cert). split.
  - left. exists sd, arg_form, domain_form, argument_cert. split; reflexivity.
  - change (certified_derivation_size _ argument_cert < certified_derivation_size _ normal).
    eapply Nat.le_lt_trans; [apply Nat.le_add_l|exact smaller].
Qed.

(** Both inferred domains may be different. The common request records the
    transported right typing, while its origin keeps the right argument's
    actual inferred domain and its original context. *)
Lemma template_origin_inferred_arguments_select (parent : origin_view_problem (Σ := Σ))
  na sa sb dom cod f arg nb sa' sb' dom' cod' g other
  TL nameL sdL scL domainL codomainL TR nameR sdR scR domainR codomainR
  (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
  (left_shape : parent.(origin_request).(problem_left) = tApp na sa sb dom cod f arg)
  (right_shape : parent.(origin_request).(problem_right) = tApp nb sa' sb' dom' cod' g other)
  (atomicL : template_declared_head f) (atomicR : template_declared_head g)
  (principalL : template_declared_head_type (Σ := Σ) parent.(origin_request).(problem_context) f TL)
  (principalR : template_declared_head_type (Σ := Σ) parent.(request_origin).(origin_context) g TR)
  (exposeL : C.whred Σ parent.(origin_request).(problem_context) TL (tProd nameL sdL scL domainL codomainL))
  (exposeR : C.whred Σ parent.(request_origin).(origin_context) TR (tProd nameR sdR scR domainR codomainR))
  (supported : origin_forest_supported parent) q (o : view_problem_origin q)
  (left : (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
    (CompareValue, parent.(origin_request).(problem_context), arg, domainL, sdL))
  (right : (q.(problem_kind), o.(origin_context), q.(problem_right), o.(origin_type), o.(origin_sort)) =
    (CompareValue, parent.(request_origin).(origin_context), other, domainR, sdR)) :
  origin_forest_lt {| origin_request := q; request_origin := o |} parent.
Proof.
  apply (origin_forest_components_lower _ parent supported).
  - eapply template_origin_inferred_argument_lower; try eassumption.
    destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)).
  - eapply template_origin_inferred_argument_lower with (parent := origin_problem parent.(request_origin));
      try eassumption.
    destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)).
Qed.

(** The direct product comparison skips the annotated checker's cached-sort
    checks. In the compatible branch, its two recursive comparisons are the
    same retained requests, including the transported right codomain. *)
Theorem template_origin_products_simulation (parent : origin_view_problem (Σ := Σ))
  na sa sb dom cod na' sa' sb' dom' cod' S S'
  (type_shape : parent.(origin_request).(problem_type) = tSort S)
  (own_shape : parent.(request_origin).(origin_type) = tSort S')
  (left_shape : parent.(origin_request).(problem_left) = tProd na sa sb dom cod)
  (right_shape : parent.(origin_request).(problem_right) = tProd na' sa' sb' dom' cod')
  (annots : eq_binder_annot na na')
  (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
  (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
  (value : parent.(origin_request).(problem_kind) = CompareValue)
  (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
  (supported : origin_forest_supported parent)
  (earlier : forall child, origin_forest_lt child parent -> progress child) :
  eventually (fun fuel => template_origin_run declarations parent fuel = Some
    (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_right_typed)
      parent.(origin_request).(problem_type_sorted)))).
Proof.
  apply (template_origin_value_agreement parent value).
  pose proof parent.(origin_request).(problem_left_typed) as ht. rw left_shape in ht.
  pose proof parent.(origin_request).(problem_right_typed) as hu. rw right_shape in hu.
  pose proof parent.(request_origin).(origin_right_typed) as own. rw right_shape in own.
  pose (select := template_origin_product_select parent na sa sb dom cod na' sa' sb' dom' cod' S S'
    type_shape own_shape left_shape right_shape value nonproof supported).
  pose (qD := {| problem_context := parent.(origin_request).(problem_context);
    problem_left := dom; problem_right := dom'; problem_type := tSort sa;
    problem_sort := Sort.super sa; problem_kind := CompareValue;
    problem_left_typed := prod_domain (sq wfΣ) ht;
    problem_right_typed := prod_right_domain (sq wfΣ) hu sortsA wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context ht) wsA |}).
  pose (oD := @Build_view_problem_origin cf Σ qD parent.(request_origin).(origin_context)
    (tSort sa') (Sort.super sa') (prod_domain (sq wfΣ) own)
    (sort_of_sort_typing (typing_context (prod_domain (sq wfΣ) own)) wsA')
    parent.(request_origin).(origin_contexts)).
  pose (childD := {| origin_request := qD; request_origin := oD |}).
  pose proof (domain_progress := template_origin_value_agreement childD eq_refl
    (earlier childD (select qD oD (or_introl eq_refl) (or_introl eq_refl)))).
  assert (domain_comparison : eventually (fun fuel =>
    template_compare_types (template_compare_with fuel (template_compare_worker declarations universes fuel))
      (trans_local parent.(origin_request).(problem_context)) (trans dom) (trans dom') =
    Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      qD.(problem_left_typed) qD.(problem_right_typed) qD.(problem_type_sorted))))).
  { destruct domain_progress as [bound complete]. exists bound. intros fuel enough.
    rw (template_compare_types_at_sort declarations universes fuel _ sa). exact (complete fuel enough). }
  unfold template_origin_progress, template_origin_run. rw value type_shape left_shape right_shape.
  eapply template_dependent_product_progress; [exact annots|exact domain_comparison|].
  intro accepted.
  destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    qD.(problem_left_typed) qD.(problem_right_typed) qD.(problem_type_sorted))
    as [domains|error rejected]; [|discriminate accepted].
  pose (qC := {| problem_context := parent.(origin_request).(problem_context) ,, vass na sa dom;
    problem_left := cod; problem_right := cod'; problem_type := tSort sb;
    problem_sort := Sort.super sb; problem_kind := CompareValue;
    problem_left_typed := prod_codomain (sq wfΣ) ht;
    problem_right_typed := prod_right_codomain (sq wfΣ) hu (prod_binder (sq wfΣ) ht)
      annots sortsA sortsB wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (prod_codomain (sq wfΣ) ht)) wsB |}).
  pose (oC := @Build_view_problem_origin cf Σ qC
    (parent.(request_origin).(origin_context) ,, vass na' sa' dom') (tSort sb') (Sort.super sb')
    (prod_codomain (sq wfΣ) own)
    (sort_of_sort_typing (typing_context (prod_codomain (sq wfΣ) own)) wsB')
    (origin_contexts_vass parent.(origin_request).(problem_context) parent.(request_origin).(origin_context)
      na na' sa sa' dom dom' parent.(request_origin).(origin_contexts) annots sortsA domains
      (prod_right_domain (sq wfΣ) hu sortsA wsA))).
  pose (childC := {| origin_request := qC; request_origin := oC |}).
  destruct (earlier childC (select qC oC (or_intror eq_refl) (or_intror eq_refl)))
    as [bound complete]. exists bound. intros fuel enough.
  destruct (complete fuel enough) as [answer computed]. exists answer.
  rw (template_compare_types_at_sort declarations universes fuel _ sb).
  rw - (trans_local_assumption na sa dom parent.(origin_request).(problem_context)).
  exact computed.
Qed.
End Simulation.

