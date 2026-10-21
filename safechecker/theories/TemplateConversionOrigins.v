(* Distributed under the terms of the MIT license. *)
(** Type origins and the two-context order and graph.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionOriginProgress] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionVerdicts TemplateConversionComparisonRanks TemplateMetadataCompleteness TemplateFixpointCompleteness PCUICSafeConversionComplete PCUICConversionCongruence.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.
Module TemplateConversionOriginProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Direct comparison follows retained requests of the annotated checker.
    Origins and annotations occur only in the proof of sufficient fuel. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionVerdicts.TemplateConversionCompleteness TemplateConversionComparisonRanks.TemplateConversionComparisonProgress TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateMetadataCompleteness TemplateFixpointCompleteness PCUICSafeConversionComplete PCUICConversionCongruence.
Import ssreflect ssrbool Lia.
Import Equations.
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
  (compatible : @PCUICGuardCondition.GuardCheckerCorrect cf)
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
End TemplateConversionOriginProgress.

(** * [TemplateConversionTypeOrigins] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary PCUICEquality.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require PCUICCertifiedComparisonOrder.
Module TemplateConversionTypeOrigins.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Type comparisons retain independent sorting judgments. Unlike a value
    request, they need not admit a common type before comparison accepts. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICEquality.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
Import PCUICContextConversionTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionVerdicts.TemplateConversionCompleteness TemplateConversionVerdicts.TemplateConversionPositiveSoundness TemplateConversionComparisonRanks.TemplateConversionComparisonProgress TemplateConversionOriginProgress TemplateMetadataCompleteness TemplateFixpointCompleteness PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Requests.
Context {cf : checker_flags} {Σ : global_env_ext}.

Record template_type_origin := {
  types_left : view_problem (Σ := Σ);
  types_right : view_problem (Σ := Σ);
  types_left_sort : sort;
  types_right_sort : sort;
  types_left_kind : types_left.(problem_kind) = CompareValue;
  types_right_kind : types_right.(problem_kind) = CompareValue;
  types_left_shape : types_left.(problem_type) = tSort types_left_sort;
  types_right_shape : types_right.(problem_type) = tSort types_right_sort;
  types_contexts : ∥ conv_ctx Σ types_left.(problem_context) types_right.(problem_context) ∥
}.

Inductive template_simulation_request :=
| simulation_value (p : origin_view_problem (Σ := Σ))
| simulation_types (p : template_type_origin).

Definition simulation_left (p : template_simulation_request) : view_problem (Σ := Σ) :=
  match p with simulation_value q => q.(origin_request) | simulation_types q => q.(types_left) end.
Definition simulation_right (p : template_simulation_request) : view_problem (Σ := Σ) :=
  match p with simulation_value q => origin_problem q.(request_origin) | simulation_types q => q.(types_right) end.

Definition template_simulation_represents p certificates : Prop :=
  exists left right, certificates = [left; right] /\
    view_problem_represents (simulation_left p) left /\
    view_problem_represents (simulation_right p) right.
Definition template_simulation_supported p :=
  ∥ {certificates & template_simulation_represents p certificates} ∥.
Definition template_simulation_lt := supported_retained_forest_request_lt template_simulation_represents.
Lemma template_simulation_well_founded : well_founded template_simulation_lt.
Proof. exact (supported_retained_forest_request_well_founded template_simulation_represents). Qed.

Lemma template_simulation_origin_lower child parent : origin_forest_lt child parent ->
  template_simulation_lt (simulation_value child) (simulation_value parent).
Proof. exact (fun lower => lower). Qed.

Lemma template_simulation_components_lower child parent
  (supported : template_simulation_supported parent)
  (left : view_problem_retained_lt (simulation_left child) (simulation_left parent))
  (right : view_problem_retained_lt (simulation_right child) (simulation_right parent)) :
  template_simulation_lt child parent.
Proof.
  split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
  destruct left as [_ left], right as [_ right].
  destruct (left l hl) as [l' [hl' smallerL]].
  destruct (right r hr) as [r' [hr' smallerR]].
  exists [l';r']. split; [exists l',r'; repeat split; assumption|].
  unfold comparison_forest_lt, comparison_certificate_lt in *.
  cbn [comparison_forest_size]. lia.
Qed.

Definition template_simulation_run declarations p fuel : option bool :=
  match p with
  | simulation_value q => template_origin_run declarations q fuel
  | simulation_types q => template_compare_types
      (template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel))
      (trans_local q.(types_left).(problem_context))
      (trans q.(types_left).(problem_left)) (trans q.(types_right).(problem_left))
  end.
Definition template_simulation_progress declarations p : Type :=
  eventually (fun fuel => ∑ answer, template_simulation_run declarations p fuel = Some answer).
End Requests.

Section Typing.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition template_type_self Γ A s (typed : ∥ typing Σ Γ A (tSort s) ∥) : view_problem (Σ := Σ).
Proof.
  refine {| problem_context := Γ; problem_left := A; problem_right := A;
    problem_type := tSort s; problem_sort := Sort.super s; problem_kind := CompareValue;
    problem_left_typed := typed; problem_right_typed := typed; problem_type_sorted := _ |}.
  destruct typed as [typed]. exact (sq (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
Defined.

Lemma template_type_origin_left (p : template_type_origin (Σ := Σ)) :
  ∥ typing Σ p.(types_left).(problem_context) p.(types_left).(problem_left) (tSort p.(types_left_sort)) ∥.
Proof. pose proof p.(types_left).(problem_left_typed) as typed. now rw p.(types_left_shape) in typed. Qed.
Lemma template_type_origin_right (p : template_type_origin (Σ := Σ)) :
  ∥ typing Σ p.(types_right).(problem_context) p.(types_right).(problem_left) (tSort p.(types_right_sort)) ∥.
Proof. pose proof p.(types_right).(problem_left_typed) as typed. now rw p.(types_right_shape) in typed. Qed.
Lemma template_type_origin_right_common (p : template_type_origin (Σ := Σ)) :
  ∥ typing Σ p.(types_left).(problem_context) p.(types_right).(problem_left) (tSort p.(types_right_sort)) ∥.
Proof.
  pose proof (template_type_origin_left p) as [left].
  pose proof (template_type_origin_right p) as [right].
  pose proof p.(types_contexts) as [contexts]. apply sq.
  exact (context_conversion_typing (wfΣ := wfΣ) contexts (typing_wf_local left) right).
Qed.
End Typing.

Section Decisions.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : @PCUICGuardCondition.GuardCheckerCorrect cf)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_type_origin_conversion (p : template_type_origin (Σ := Σ)) : Prop :=
  ∥ cumulSpec0 typing Σ p.(types_left).(problem_context) Conv p.(types_left).(problem_left)
    p.(types_right).(problem_left) (tSort p.(types_left_sort)) ∥.

(** This decision is used only in the simulation proof. Sort agreement makes
    the request a usual annotated comparison; disagreement refutes conversion
    by uniqueness of the right type's sort. *)
Definition template_type_origin_decide (p : template_type_origin (Σ := Σ)) :
  conversion_result (template_type_origin_conversion p).
Proof.
  pose proof (template_type_origin_left p) as left.
  pose proof (template_type_origin_right_common wfΣ p) as right.
  assert (ws : wf_sort Σ p.(types_left_sort)).
  { destruct left as [left]. exact (typing_wf_sort wfΣ left). }
  destruct (normal_sort_eqb Σ p.(types_left_sort) p.(types_right_sort)) eqn:sorts.
  - apply normal_sort_eqb_spec in sorts.
    exact (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left
      (retarget_sort (sq wfΣ) right sorts ws) (sort_of_sort_typing (typing_context left) ws)).
  - refine (ConvError (shape_rejection_error p.(types_left).(problem_left) p.(types_right).(problem_left)) _).
    intros [converted]. destruct right as [right].
    pose proof (same := sort_of_type_unique wfΣ hNorm hInj (cumul_typing wfΣ _ Conv _ _ _ converted).2 right).
    apply normal_sort_eqb_spec in same. rw sorts in same. discriminate same.
Defined.

Lemma template_type_origin_verdict p fuel answer
  (computed : template_simulation_run declarations (simulation_types p) fuel = Some answer) :
  answer = true <-> template_type_origin_conversion p.
Proof.
  pose proof (template_type_origin_left p) as [left].
  pose proof (template_type_origin_right_common wfΣ p) as [right].
  change (template_compare_types
    (template_compare_with fuel (template_compare_worker declarations universes fuel))
    (trans_local p.(types_left).(problem_context))
    (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)) = Some answer) in computed.
  rw (template_compare_types_at_sort declarations universes fuel _ p.(types_left_sort)) in computed.
  split.
  - intro accepted. subst answer.
    destruct (template_conversion_positive_sound wfΣ hInj hNorm hComparison guards compatible translated fuel)
      as [heads readers sorts terms types neutrals typed].
    exact (types _ _ _ _ _ left right computed).
  - intros [converted].
    destruct (template_conversion_complete_on_return wfΣ hInj hNorm hComparison guards compatible translated fuel)
      as [heads terms neutrals typed].
    exact (terms _ _ _ _ _ _ (type_Sort Σ _ _ (typing_wf_local left) (typing_wf_sort wfΣ left))
      left (cumul_typing wfΣ _ Conv _ _ _ converted).2 converted computed).
Qed.

Lemma template_type_origin_agreement p
  (terminates : template_simulation_progress declarations (simulation_types p)) :
  eventually (fun fuel => template_simulation_run declarations (simulation_types p) fuel =
    Some (conversion_answer (template_type_origin_decide p))).
Proof.
  destruct terminates as [bound complete]. exists bound. intros fuel enough.
  destruct (complete fuel enough) as [answer computed].
  pose proof (verdict := template_type_origin_verdict p fuel answer computed).
  destruct (template_type_origin_decide p) as [yes|error no].
  - change (template_simulation_run declarations (simulation_types p) fuel = Some true). rw - ((proj2 verdict) yes). exact computed.
  - destruct answer; [|exact computed]. exfalso. exact (no ((proj1 verdict) eq_refl)).
Qed.

Lemma template_sorted_problem_nonproof (p : view_problem (Σ := Σ)) s
  (shape : p.(problem_type) = tSort s) : Sort.is_sprop p.(problem_sort) = false.
Proof.
  pose proof p.(problem_left_typed) as [typed].
  pose proof p.(problem_type_sorted) as [sorted]. rw shape in typed, sorted.
  pose proof (canonical := type_Sort Σ _ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)).
  rw (sort_is_prop_unique wfΣ hNorm hInj sorted canonical). now destruct s.
Qed.

Lemma template_type_product_select (parent child : template_type_origin (Σ := Σ))
  na sa sb dom cod nb sa' sb' dom' cod'
  (left_shape : parent.(types_left).(problem_left) = tProd na sa sb dom cod)
  (right_shape : parent.(types_right).(problem_left) = tProd nb sa' sb' dom' cod')
  (supported : template_simulation_supported (simulation_types parent))
  (left : product_request_component parent.(types_left).(problem_context) na sa sb dom cod child.(types_left))
  (right : product_request_component parent.(types_right).(problem_context) nb sa' sb' dom' cod' child.(types_right)) :
  template_simulation_lt (simulation_types child) (simulation_types parent).
Proof.
  assert (left_supported : view_problem_supported parent.(types_left)).
  { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
  assert (right_supported : view_problem_supported parent.(types_right)).
  { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
  apply (template_simulation_components_lower _ _ supported).
  - unshelve eapply (retained_product_component_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      parent.(types_left) na sa sb dom cod parent.(types_left_sort) parent.(types_left_kind)
      parent.(types_left_shape) (template_sorted_problem_nonproof _ _ parent.(types_left_shape))
      _ left_supported child.(types_left) left).
    rw left_shape. exact (sq (C.dn_red_refl Σ _ _)).
  - unshelve eapply (retained_product_component_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      parent.(types_right) nb sa' sb' dom' cod' parent.(types_right_sort) parent.(types_right_kind)
      parent.(types_right_shape) (template_sorted_problem_nonproof _ _ parent.(types_right_shape))
      _ right_supported child.(types_right) right).
    rw right_shape. exact (sq (C.dn_red_refl Σ _ _)).
Qed.

(** No compatibility of the cached domain or codomain sorts is assumed.
    Each domain is compared at its own sorting judgment. Acceptance alone
    justifies moving the right binder for the subsequent codomain call. *)
Theorem template_type_products_simulation (parent : template_type_origin (Σ := Σ))
  na sa sb dom cod nb sa' sb' dom' cod'
  (left_shape : parent.(types_left).(problem_left) = tProd na sa sb dom cod)
  (right_shape : parent.(types_right).(problem_left) = tProd nb sa' sb' dom' cod')
  (supported : template_simulation_supported (simulation_types parent))
  (earlier : forall child, template_simulation_lt child (simulation_types parent) ->
    template_simulation_progress declarations child) :
  eventually (fun fuel => template_simulation_run declarations (simulation_types parent) fuel =
    Some (conversion_answer (template_type_origin_decide parent))).
Proof.
  apply template_type_origin_agreement.
  destruct (Classes.eq_dec na.(binder_relevance) nb.(binder_relevance)) as [annots|different].
  2: {
    unfold template_simulation_progress, template_simulation_run. rw left_shape right_shape.
    eapply (template_product_relevance_mismatch_progress declarations Σ _ Sort.type0
      (trans (tProd na sa sb dom cod)) (trans (tProd nb sa' sb' dom' cod')) na nb
      (trans dom) (trans dom') (trans cod) (trans cod') different).
    all: exists 1; intros [|fuel] enough; [lia|reflexivity]. }
  pose proof parent.(types_left).(problem_left_typed) as ht. rw left_shape in ht.
  pose proof parent.(types_right).(problem_left_typed) as hu. rw right_shape in hu.
  pose (qDL := template_type_self wfΣ _ dom sa (prod_domain (sq wfΣ) ht)).
  pose (qDR := template_type_self wfΣ _ dom' sa' (prod_domain (sq wfΣ) hu)).
  pose (domain_request := {| types_left := qDL; types_right := qDR;
    types_left_sort := sa; types_right_sort := sa'; types_left_kind := eq_refl;
    types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
    types_contexts := parent.(types_contexts) |}).
  pose (lower := template_type_product_select parent domain_request na sa sb dom cod nb sa' sb' dom' cod'
    left_shape right_shape supported (or_introl eq_refl) (or_introl eq_refl)).
  pose proof (domain_progress := template_type_origin_agreement domain_request (earlier _ lower)).
  unfold template_simulation_progress, template_simulation_run. rw left_shape right_shape.
  eapply template_dependent_product_progress; [exact annots|exact domain_progress|].
  intro accepted. destruct (template_type_origin_decide domain_request) as [domains|error rejected];
    [|discriminate accepted].
  assert (right_common : ∥ typing Σ parent.(types_left).(problem_context) dom' (tSort sa) ∥).
  { destruct domains as [converted]. exact (sq (cumul_typing wfΣ _ Conv _ _ _ converted).2). }
  assert (sortsA : compare_sort Σ Conv sa sa').
  { destruct right_common as [at_left].
    pose proof (template_type_origin_right_common wfΣ domain_request) as [at_right].
    exact (sort_of_type_unique wfΣ hNorm hInj at_left at_right). }
  pose (qCL := template_type_self wfΣ _ cod sb (prod_codomain (sq wfΣ) ht)).
  pose (qCR := template_type_self wfΣ _ cod' sb' (prod_codomain (sq wfΣ) hu)).
  pose (body_contexts := origin_contexts_vass parent.(types_left).(problem_context)
    parent.(types_right).(problem_context) na nb sa sa' dom dom' parent.(types_contexts)
    annots sortsA domains right_common).
  pose (body_request := {| types_left := qCL; types_right := qCR;
    types_left_sort := sb; types_right_sort := sb'; types_left_kind := eq_refl;
    types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
    types_contexts := body_contexts |}).
  pose (body_lower := template_type_product_select parent body_request na sa sb dom cod nb sa' sb' dom' cod'
    left_shape right_shape supported (or_intror eq_refl) (or_intror eq_refl)).
  destruct (earlier _ body_lower) as [bound complete]. exists bound. intros fuel enough.
  destruct (complete fuel enough) as [answer computed]. exists answer.
  rw - (trans_local_assumption na sa dom parent.(types_left).(problem_context)). exact computed.
Qed.
End Decisions.
End TemplateConversionTypeOrigins.

(** * [TemplateConversionTwoContextsOrder] *)
From MetaRocq.PCUIC Require PCUICAstUtils.
From MetaRocq.SafeChecker Require TemplateConversionHeadRanks.
Module TemplateConversionTwoContextsOrder.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** The two-context checker selects argument certificates independently.
    Principal-reader traces connect each inferred type to its own head
    certificate; the certified reader constructs these traces. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
Import PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionOriginProgress TemplateConversionTypeOrigins.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Readers.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_principal_reader_trace Γ f T : Prop :=
 forall n A s (cert : C.deep_neutral Σ Γ f n A s),
 exists trace : C.whred Σ Γ T A, csize trace < csize cert.

Lemma template_declared_principal_trace (wfΣ : wf Σ) Γ f T
 (atomic : template_declared_head f)
 (principal : template_declared_head_type (Σ := Σ) Γ f T) :
 template_principal_reader_trace Γ f T.
Proof.
 intros n A s cert.
 destruct (template_declared_head_trace _ cert atomic)
   as [T' [trace [[declared sorted] smaller]]].
 pose proof (same := template_declared_head_type_unique wfΣ Γ f T' T declared principal).
 subst T'. exists trace. exact smaller.
Qed.

(** Conversion to a cached let cannot supply this reader trace when the
    principal type is already a sort. This obstruction is independent of
    which context the comparator uses. *)
Lemma template_principal_sort_cannot_trace_to_let Γ f n na sa value A body B s r
 (cached : C.deep_neutral Σ Γ f n (tLetIn na sa value A body B) s) :
 ~ template_principal_reader_trace Γ f (tSort r).
Proof.
 intro principal. destruct (principal _ _ _ cached) as [trace smaller].
 pose proof (impossible := red_from_sort trace). discriminate impossible.
Qed.

Lemma template_principal_product_requires_exact_cache Γ f n na sa sb A B
 nb sc sd D E s
 (cached : C.deep_neutral Σ Γ f n (tProd nb sc sd D E) s)
 (different : tProd nb sc sd D E <> tProd na sa sb A B) :
 ~ template_principal_reader_trace Γ f (tProd na sa sb A B).
Proof.
 intro principal. destruct (principal _ _ _ cached) as [trace smaller].
 apply different. exact (red_from_value_former Γ (tProd na sa sb A B) _ eq_refl trace).
Qed.

Definition template_retained_application_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ t _ _ _ => fun cert => forall na sa sb A B f a,
     t = tApp na sa sb A B f a -> C.isFixApp f = false ->
     {view : template_application_certificates (Σ := Σ) Γ f a &
       csize view.(app_certificate_head) + csize view.(app_certificate_argument) < csize cert}
 | _ => fun _ => unit
 end cert.

(** This selection also covers a projection, a match or an application as
    the function. It does not restrict the function to a declaration head. *)
Lemma template_retained_nonfix_application j (cert : C.certified_derivation Σ j) :
 template_retained_application_statement j cert.
Proof.
 induction cert; cbn [template_retained_application_statement] in *; try exact tt.
 all: intros na0 sa0 sb0 dom cod f0 arg0 same nonfix; try discriminate same.
 - noconf same.
   pose (view := ({| app_certificate_head := cert2;
     app_certificate_argument := cert7; app_certificate_product := cert6 |} :
     template_application_certificates (Σ := Σ) Γ f a)).
   exists view. change (csize cert2 + csize cert7 <
     Datatypes.S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
 - exfalso. pose proof (heads := f_equal head same).
   change (head (mkApps (tFix mfix idx) args) =
     head (mkApp (mk_app_annot na0 sa0 sb0 dom cod arg0) f0)) in heads.
   rw head_mkApps head_tapp in heads.
   unfold C.isFixApp in nonfix. rw -heads in nonfix. discriminate nonfix.
 - destruct (IHcert1 na0 sa0 sb0 dom cod f0 arg0 same nonfix) as [view smaller].
   exists view. change (csize view.(app_certificate_head) + csize view.(app_certificate_argument) <
     Datatypes.S (csize cert1 + csize cert2)). lia.
Qed.
End Readers.

Section Descent.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Lemma template_split_inferred_argument_lower (parent : view_problem (Σ := Σ))
 na sa sb dom cod f arg T name sd sc domain codomain
 (neutral : parent.(problem_kind) = CompareNeutral)
 (shape : parent.(problem_left) = tApp na sa sb dom cod f arg)
 (nonfix : C.isFixApp f = false)
 (principal : template_principal_reader_trace (Σ := Σ) parent.(problem_context) f T)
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
 destruct (template_retained_nonfix_application _ normal na sa sb dom cod f arg eq_refl nonfix)
   as [view smaller].
 destruct view as [name' sd' sc' domain' codomain' sort' head_form arg_form domain_form product_form
   head_cert argument_cert product_cert].
 cbn [app_certificate_head app_certificate_argument] in smaller.
 destruct (principal _ _ _ head_cert) as [trace trace_size].
 pose proof (same := whnf_reduct_unique wfΣ hNorm hInj trace
   (C.dn_whnf_prod Σ Γ name' sd' sc' domain' codomain') expose
   (C.dn_whnf_prod Σ Γ name sd sc domain codomain)).
 injection same as names domainsorts codomainsorts domains codomains.
 subst name' sd' sc' domain' codomain'.
 destruct q as [qΓ qt qu qA qs qkind qht qhu qhs]. cbn in component. noconf component.
 exists (pack_comparison_certificate argument_cert). split.
 - left. exists sd, arg_form, domain_form, argument_cert. split; reflexivity.
 - change (certified_derivation_size _ argument_cert < certified_derivation_size _ normal).
   eapply Nat.le_lt_trans; [apply Nat.le_add_l|exact smaller].
Qed.

(** Each trace and product exposure belongs to its own context. No new
    normalization certificate is requested after converting the contexts. *)
Lemma template_split_arguments_select (parent : origin_view_problem (Σ := Σ))
 na sa sb dom cod f arg nb sa' sb' dom' cod' g arg'
 TL TR nl sl cl DL CL nr sr cr DR CR q (origin : view_problem_origin q)
 (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (left_shape : parent.(origin_request).(problem_left) = tApp na sa sb dom cod f arg)
 (right_shape : parent.(origin_request).(problem_right) = tApp nb sa' sb' dom' cod' g arg')
 (nonfixL : C.isFixApp f = false) (nonfixR : C.isFixApp g = false)
 (traceL : template_principal_reader_trace (Σ := Σ) parent.(origin_request).(problem_context) f TL)
 (traceR : template_principal_reader_trace (Σ := Σ) parent.(request_origin).(origin_context) g TR)
 (exposeL : C.whred Σ parent.(origin_request).(problem_context) TL (tProd nl sl cl DL CL))
 (exposeR : C.whred Σ parent.(request_origin).(origin_context) TR (tProd nr sr cr DR CR))
 (supported : origin_forest_supported parent)
 (left : (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
   (CompareValue, parent.(origin_request).(problem_context), arg, DL, sl))
 (right : (origin_problem origin).(problem_kind) = CompareValue /\
   origin.(origin_context) = parent.(request_origin).(origin_context) /\ q.(problem_right) = arg' /\
   origin.(origin_type) = DR /\ origin.(origin_sort) = sr) :
 origin_forest_lt {| origin_request := q; request_origin := origin |} parent.
Proof.
 destruct supported as [[forest [lc [rc [same [representedL representedR]]]]]].
 assert (supportedL : view_problem_supported parent.(origin_request)).
 { exact (sq (existT _ lc representedL)). }
 assert (supportedR : view_problem_supported (origin_problem parent.(request_origin))).
 { exact (sq (existT _ rc representedR)). }
 apply origin_forest_components_lower.
 - exact (sq (existT _ forest (ex_intro _ lc (ex_intro _ rc (conj same (conj representedL representedR)))))).
 - eapply template_split_inferred_argument_lower; eassumption.
 - eapply template_split_inferred_argument_lower with (parent := origin_problem parent.(request_origin)).
   + exact neutral.
   + exact right_shape.
   + exact nonfixR.
   + exact traceR.
   + exact exposeR.
   + exact supportedR.
   + destruct right as [kind [contexts [source [ty sort]]]].
     change (q.(problem_kind) = CompareValue) in kind.
     change ((q.(problem_kind), origin.(origin_context), q.(problem_right),
       origin.(origin_type), origin.(origin_sort)) =
       (CompareValue, parent.(request_origin).(origin_context), arg', DR, sr)).
     rw kind contexts source ty sort. reflexivity.
Qed.
End Descent.
End TemplateConversionTwoContextsOrder.

(** * [TemplateConversionTwoContextsGraph] *)
From MetaRocq.Template Require TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversionPartial TemplateConversionTwoContexts TemplateSyntaxEquality PartialFixpointGraph.
From Partial Require Util Partial PFix.
Module TemplateConversionTwoContextsGraph.
Arguments existT {A P}.
(** Execution rules for comparisons that retain each operand's context. *)
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateSyntaxEquality PartialFixpointGraph.
Import Util Partial PFix.
Import Equations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Execution.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_backend_and_true first next result :
 exec first (Some true) -> exec (next tt) result ->
 exec (TemplateSplit.and_then first next) result.
Proof. intros accepted rest. unfold TemplateSplit.and_then. eapply template_backend_bind; eassumption. Qed.

Lemma template_backend_and_false first next :
 exec first (Some false) -> exec (TemplateSplit.and_then first next) (Some false).
Proof.
 intro rejected. unfold TemplateSplit.and_then.
 eapply template_backend_bind; [exact rejected|constructor].
Qed.

(** The imported local evaluator still exposes its calls as effects. In
    particular, its singleton comparisons use diagonal two-context requests. *)
Lemma template_backend_import_bind {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) x result :
 exec (template_split_import tree) x -> exec (template_split_import (k x)) result ->
 exec (template_split_import (orec_bind tree k)) result.
Proof.
 induction tree as [a|P next ih|q next ih] in x |- *.
 - cbn [template_split_import orec_bind]. intros first last.
   apply orec_returns_ret_inv in first. now subst x.
 - cbn [template_split_import orec_bind]. intros first last.
   depelim first. econstructor. eapply ih; eassumption.
 - destruct q; cbn [template_split_import orec_bind]; intros first last.
   all: destruct (orec_returns_call_inv body _ _ _ first) as [value [called continued]].
   all: econstructor; [exact called|]; eapply ih; eassumption.
Qed.

Lemma template_backend_import_bind_inv {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) result :
 exec (template_split_import (orec_bind tree k)) result ->
 exists x, exec (template_split_import tree) x /\
   exec (template_split_import (k x)) result.
Proof.
 induction tree as [a|P next ih|q next ih].
 - cbn [template_split_import orec_bind]. intro last.
   exists a. split; [constructor|exact last].
 - cbn [template_split_import orec_bind]. intro execution. depelim execution.
   destruct (ih h execution) as [x [first last]].
   exists x. split; [econstructor; exact first|exact last].
 - destruct q; cbn [template_split_import orec_bind]; intro execution;
     depelim execution.
   all: destruct (ih value execution) as [x [first last]];
     exists x; split; [econstructor; eassumption|exact last].
Qed.

Lemma template_backend_import_action_bind {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) x result :
 exec (template_split_import tree) (Some x) ->
 exec (template_split_import (k x)) result ->
 exec (template_split_import (TemplatePartial.action_bind tree k)) result.
Proof. intros first last. eapply template_backend_import_bind; eassumption. Qed.

Lemma template_backend_import_action_bind_inv {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) result :
 exec (template_split_import (TemplatePartial.action_bind tree k)) result ->
 (exec (template_split_import tree) None /\ result = None) \/
 exists x, exec (template_split_import tree) (Some x) /\
   exec (template_split_import (k x)) result.
Proof.
 intro execution.
 destruct (template_backend_import_bind_inv tree _ result execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|].
   symmetry. exact (orec_returns_ret_inv body None result last).
Qed.

Lemma template_backend_import_call_inv q result :
 exec (template_split_import (o_rec q o_ret)) result ->
 graph body (split_local q) result.
Proof.
 destruct q; cbn [template_split_import]; intro execution;
 destruct (orec_returns_call_inv body _ _ _ execution) as [value [called returned]];
 apply (orec_returns_ret_inv body) in returned; subst result.
 - exact called.
 - exact called.
 - exact called.
 - apply (orec_returns_graph body (split_local (request_compare Γ A s t u))).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ called).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
 - apply (orec_returns_graph body (split_local (request_neutral Γ t u))).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ called).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
Qed.

Lemma template_backend_import_head Γ t result :
 graph body (split_local (request_whnf Γ t)) result ->
 exec (template_split_import (TemplatePartial.call_whnf Γ t)) result.
Proof. apply template_backend_call. Qed.

Lemma template_backend_import_infer Γ t result :
 graph body (split_local (request_infer Γ t)) result ->
 exec (template_split_import (TemplatePartial.infer Γ t)) result.
Proof. apply template_backend_call. Qed.

Lemma template_backend_import_sort Γ t result :
 graph body (split_local (request_sort Γ t)) result ->
 exec (template_split_import (TemplatePartial.sort_of Γ t)) result.
Proof. apply template_backend_call. Qed.

Lemma template_backend_import_compare Γ A s t u result :
 graph body (split_compare Γ A s Γ A s t u) result ->
 exec (template_split_import (TemplatePartial.compare Γ A s t u)) result.
Proof. apply template_backend_call. Qed.

Lemma template_backend_whnf_step Γ t result :
 exec (template_split_import (TemplatePartial.whnf_step declarations universes Γ t)) result ->
 graph body (split_local (request_whnf Γ t)) result.
Proof. intro ready. apply (orec_returns_graph body (split_local (request_whnf Γ t))).
 template_split_unfold backend. exact ready. Qed.

Lemma template_backend_local_compare Γ A s t u result :
 graph body (split_local (request_compare Γ A s t u)) result <->
 graph body (split_compare Γ A s Γ A s t u) result.
Proof.
 split; intro ready.
 - apply (orec_returns_graph body (split_compare Γ A s Γ A s t u)).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ ready).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
 - apply (orec_returns_graph body (split_local (request_compare Γ A s t u))).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ ready).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
Qed.

Lemma template_backend_local_neutral Γ t u result :
 graph body (split_local (request_neutral Γ t u)) result <->
 graph body (split_neutral Γ Γ t u) result.
Proof.
 split; intro ready.
 - apply (orec_returns_graph body (split_neutral Γ Γ t u)).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ ready).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
 - apply (orec_returns_graph body (split_local (request_neutral Γ t u))).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ ready).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
Qed.

Lemma template_backend_whnf_sort Γ s :
 graph body (split_local (request_whnf Γ (Ast.tSort s))) (Some (Ast.tSort s)).
Proof. apply (orec_returns_graph body (split_local (request_whnf Γ (Ast.tSort s)))). template_split_unfold backend. constructor. Qed.

Lemma template_backend_whnf_product Γ na A B :
 graph body (split_local (request_whnf Γ (Ast.tProd na A B))) (Some (Ast.tProd na A B)).
Proof. apply (orec_returns_graph body (split_local (request_whnf Γ (Ast.tProd na A B)))). template_split_unfold backend. constructor. Qed.

Lemma template_backend_list_accepts {X} (check : X -> X -> TemplateSplit.action bool) xs ys :
 Forall2 (fun x y => exec (check x y) (Some true)) xs ys ->
 exec (TemplateSplit.compare_list check xs ys) (Some true).
Proof.
 intro comparisons. induction comparisons; cbn [TemplateSplit.compare_list].
 - constructor.
 - apply template_backend_and_true; assumption.
Qed.

Lemma template_backend_telescope_assum Γ Δ values values' d e tel tel' x xs y ys answer result
 (relevance : eqb d.(TemplateBasicAst.decl_name).(binder_relevance)
   e.(TemplateBasicAst.decl_name).(binder_relevance) = true)
 (left : d.(TemplateBasicAst.decl_body) = None) (right : e.(TemplateBasicAst.decl_body) = None)
 (argument : graph body (split_compare Γ (Ast.subst0 values d.(TemplateBasicAst.decl_type))
   (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance))
   Δ (Ast.subst0 values' e.(TemplateBasicAst.decl_type))
   (template_relevance_sort e.(TemplateBasicAst.decl_name).(binder_relevance)) x y) (Some answer))
 (rest : exec (if answer then TemplateSplit.telescope Γ Δ (x::values) (y::values') tel tel' xs ys
   else TemplateSplit.pure (Some false)) result) :
 exec (TemplateSplit.telescope Γ Δ values values' (d::tel) (e::tel') (x::xs) (y::ys)) result.
Proof.
 cbn [TemplateSplit.telescope]. rw relevance left right.
 unfold TemplateSplit.and_then. eapply template_backend_bind;
   [apply template_backend_compare; exact argument|exact rest].
Qed.

Lemma template_backend_telescope_def Γ Δ values values' d e tel tel' xs ys b b' result
 (relevance : eqb d.(TemplateBasicAst.decl_name).(binder_relevance)
   e.(TemplateBasicAst.decl_name).(binder_relevance) = true)
 (left : d.(TemplateBasicAst.decl_body) = Some b) (right : e.(TemplateBasicAst.decl_body) = Some b')
 (rest : exec (TemplateSplit.telescope Γ Δ (Ast.subst0 values b :: values)
   (Ast.subst0 values' b' :: values') tel tel' xs ys) result) :
 exec (TemplateSplit.telescope Γ Δ values values' (d::tel) (e::tel') xs ys) result.
Proof. cbn [TemplateSplit.telescope]. rw relevance left right. exact rest. Qed.

(** Function eta uses the two exposed products and two extended contexts.
    Neither operand is normalized or retyped in the other context. *)
Lemma template_backend_function_eta Γ Δ A B s r t u f g na dom cod nb dom' cod' result
 (shortcut : template_partial_shortcut t u = false)
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (left : graph body (split_local (request_whnf Γ A)) (Some (Ast.tProd na dom cod)))
 (right : graph body (split_local (request_whnf Δ B)) (Some (Ast.tProd nb dom' cod')))
 (names : eqb na.(binder_relevance) nb.(binder_relevance) = true)
 (left_term : graph body (split_local (request_whnf Γ t)) (Some f))
 (right_term : graph body (split_local (request_whnf Δ u)) (Some g))
 (continued : graph body (split_compare (Ast.Env.vass na dom :: Γ) cod s
   (Ast.Env.vass nb dom' :: Δ) cod' r
   (Ast.mkApps (Ast.lift 1 0 f) [Ast.tRel 0])
   (Ast.mkApps (Ast.lift 1 0 g) [Ast.tRel 0])) result) :
 graph body (split_compare Γ A s Δ B r t u) result.
Proof.
 apply (orec_returns_graph body (split_compare Γ A s Δ B r t u)).
 template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) result).
 unfold TemplateSplit.compare_step. rw shortcut nonproof.
 eapply template_backend_bind; [apply template_backend_head; exact left|].
 eapply template_backend_bind; [apply template_backend_head; exact right|]. cbn [binder_relevance]. rw names.
 eapply template_backend_bind; [apply template_backend_head; exact left_term|].
 eapply template_backend_bind; [apply template_backend_head; exact right_term|].
 apply template_backend_compare. exact continued.
Qed.

Lemma template_backend_compare_shortcut Γ A s Δ B r t u
 (shortcut : template_partial_shortcut t u = true) :
 graph body (split_compare Γ A s Δ B r t u) (Some true).
Proof.
 apply (orec_returns_graph body (split_compare Γ A s Δ B r t u)).
 template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some true)).
 unfold TemplateSplit.compare_step. rw shortcut. constructor.
Qed.

Lemma template_backend_compare_products Γ Δ na A B nb D E result
 (shortcut : template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb D E) = false)
 (continued : exec
   (if eqb na.(binder_relevance) nb.(binder_relevance) then
     TemplateSplit.and_then (TemplateSplit.types Γ Δ A D)
       (fun _ => TemplateSplit.types (Ast.Env.vass na A :: Γ) (Ast.Env.vass nb D :: Δ) B E)
    else TemplateSplit.pure (Some false)) result) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tProd na A B) (Ast.tProd nb D E)) result.
Proof.
 apply (orec_returns_graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tProd na A B) (Ast.tProd nb D E))).
 template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.tProd na A B) (Ast.tProd nb D E)) result).
 unfold TemplateSplit.compare_step. rw shortcut.
 cbn [Sort.is_sprop Sort.super].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_product|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_product|].
 cbn [AstUtils.decompose_app]. exact continued.
Qed.

Lemma template_backend_compare_sorts Γ Δ x y
 (shortcut : template_partial_shortcut (Ast.tSort x) (Ast.tSort y) = false) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tSort x) (Ast.tSort y))
   (universes.(template_sort_compare) x y).
Proof.
 apply (orec_returns_graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tSort x) (Ast.tSort y))).
 template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.tSort x) (Ast.tSort y)) (universes.(template_sort_compare) x y)).
 unfold TemplateSplit.compare_step. rw shortcut. cbn [Sort.is_sprop Sort.super].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 constructor.
Qed.

Lemma template_backend_compare_sort_product Γ Δ x na A B (product_left : bool) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (if product_left then Ast.tProd na A B else Ast.tSort x)
   (if product_left then Ast.tSort x else Ast.tProd na A B)) (Some false).
Proof.
 destruct product_left.
 all: apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 all: template_split_unfold backend.
 all: cbn [TemplateSplit.step TemplateSplit.compare_step template_partial_shortcut
   eqb_template_term template_surface_step Sort.is_sprop Sort.super].
 all: eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 all: eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 all: eapply template_backend_bind;
   [apply template_backend_head; first [apply template_backend_whnf_product|apply template_backend_whnf_sort]|].
 all: eapply template_backend_bind;
   [apply template_backend_head; first [apply template_backend_whnf_product|apply template_backend_whnf_sort]|].
 all: apply template_backend_neutral.
 all: apply (orec_returns_graph body (split_neutral _ _ _ _));
   template_split_unfold backend; constructor.
Qed.

Lemma template_backend_products Γ Δ na A B nb D E result
 (shortcut : template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb D E) = false)
 (names : eqb na.(binder_relevance) nb.(binder_relevance) = true)
 (domains : graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) A D) (Some true))
 (codomains : graph body (split_compare (Ast.Env.vass na A :: Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.Env.vass nb D :: Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) B E) result) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tProd na A B) (Ast.tProd nb D E)) result.
Proof.
 apply template_backend_compare_products; [exact shortcut|]. rw names.
 apply template_backend_and_true; apply template_backend_compare; assumption.
Qed.


End Execution.

(** Compatibility specializations for completed environments. *)
Definition template_split_and_true declarations universes :=
  @template_backend_and_true declarations universes (template_completed_backend declarations universes).
Definition template_split_and_false declarations universes :=
  @template_backend_and_false declarations universes (template_completed_backend declarations universes).
Definition template_split_import_bind declarations universes :=
  @template_backend_import_bind declarations universes (template_completed_backend declarations universes).
Arguments template_split_import_bind _ _ {X Y}.
Definition template_split_import_bind_inv declarations universes :=
  @template_backend_import_bind_inv declarations universes (template_completed_backend declarations universes).
Arguments template_split_import_bind_inv _ _ {X Y}.
Definition template_split_import_action_bind declarations universes :=
  @template_backend_import_action_bind declarations universes (template_completed_backend declarations universes).
Arguments template_split_import_action_bind _ _ {X Y}.
Definition template_split_import_action_bind_inv declarations universes :=
  @template_backend_import_action_bind_inv declarations universes (template_completed_backend declarations universes).
Arguments template_split_import_action_bind_inv _ _ {X Y}.
Definition template_split_import_call_inv declarations universes :=
  @template_backend_import_call_inv declarations universes (template_completed_backend declarations universes).
Definition template_split_import_head declarations universes :=
  @template_backend_import_head declarations universes (template_completed_backend declarations universes).
Definition template_split_import_infer declarations universes :=
  @template_backend_import_infer declarations universes (template_completed_backend declarations universes).
Definition template_split_import_sort declarations universes :=
  @template_backend_import_sort declarations universes (template_completed_backend declarations universes).
Definition template_split_import_compare declarations universes :=
  @template_backend_import_compare declarations universes (template_completed_backend declarations universes).
Definition template_split_whnf_step declarations universes :=
  @template_backend_whnf_step declarations universes (template_completed_backend declarations universes).
Definition template_split_local_compare declarations universes :=
  @template_backend_local_compare declarations universes (template_completed_backend declarations universes).
Definition template_split_local_neutral declarations universes :=
  @template_backend_local_neutral declarations universes (template_completed_backend declarations universes).
Definition template_split_whnf_sort declarations universes :=
  @template_backend_whnf_sort declarations universes (template_completed_backend declarations universes).
Definition template_split_whnf_product declarations universes :=
  @template_backend_whnf_product declarations universes (template_completed_backend declarations universes).
Definition template_split_list_accepts declarations universes :=
  @template_backend_list_accepts declarations universes (template_completed_backend declarations universes).
Arguments template_split_list_accepts _ _ {X}.
Definition template_split_telescope_assum declarations universes :=
  @template_backend_telescope_assum declarations universes (template_completed_backend declarations universes).
Definition template_split_telescope_def declarations universes :=
  @template_backend_telescope_def declarations universes (template_completed_backend declarations universes).
Definition template_split_function_eta declarations universes :=
  @template_backend_function_eta declarations universes (template_completed_backend declarations universes).
Definition template_split_compare_shortcut declarations universes :=
  @template_backend_compare_shortcut declarations universes (template_completed_backend declarations universes).
Definition template_split_compare_products declarations universes :=
  @template_backend_compare_products declarations universes (template_completed_backend declarations universes).
Definition template_split_compare_sorts declarations universes :=
  @template_backend_compare_sorts declarations universes (template_completed_backend declarations universes).
Definition template_split_compare_sort_product declarations universes :=
  @template_backend_compare_sort_product declarations universes (template_completed_backend declarations universes).
Definition template_split_products declarations universes :=
  @template_backend_products declarations universes (template_completed_backend declarations universes).


Section Entry.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_infer_entry Γ t u A B s r agreement result
 (left : graph body (split_local (request_infer Γ t)) (Some A))
 (left_sort : graph body (split_local (request_sort Γ A)) (Some s))
 (right : graph body (split_local (request_infer Γ u)) (Some B))
 (right_sort : graph body (split_local (request_sort Γ B)) (Some r))
 (types : graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0) A B) (Some agreement))
 (continued : (if agreement then template_split_run declarations universes (split_compare Γ A s Γ B r t u)
   else p_ret (Some false)) ↦ result) :
 infer_template_conversion_split declarations universes Γ t u ↦ result.
Proof.
 unfold infer_template_conversion_split.
 eapply hasdef_bind with (w := Some A); [apply template_split_graph_value; exact left|].
 eapply hasdef_bind with (w := Some s); [apply template_split_graph_value; exact left_sort|].
 eapply hasdef_bind with (w := Some B); [apply template_split_graph_value; exact right|].
 eapply hasdef_bind with (w := Some r); [apply template_split_graph_value; exact right_sort|].
 eapply hasdef_bind with (w := Some agreement); [apply template_split_graph_value; exact types|].
 destruct agreement; exact continued.
Qed.

End Entry.
End TemplateConversionTwoContextsGraph.

Export TemplateConversionOriginProgress TemplateConversionTypeOrigins TemplateConversionTwoContextsOrder TemplateConversionTwoContextsGraph.
