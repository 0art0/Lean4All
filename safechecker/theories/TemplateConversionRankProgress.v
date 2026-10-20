(* Distributed under the terms of the MIT license. *)
(** Runtime progress rules for the shared certificate order.

    The premise [earlier] is the induction hypothesis for strictly smaller
    tasks, not a global termination assumption. In particular singleton
    guards use exactly the two certificates retained by their caller. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound
  PCUICComputationalNormalSound PCUICNormalComplete.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
  PCUICCertifiedComparisonOrder TemplateConversionRank TemplateConversionHeadOrder TemplateConversionSingletonProgress
  TemplateConversionReaderPlan TemplateConversionReaderProgress TemplateConversionHeadProgress
  TemplateConversionFixProgress TemplateConversionHeadReduction TemplateConversionEnvironment
  PCUICFixArgumentRelevance TemplateConversionSpine TemplateConversionWhnfApplication
  TemplateConversionCongruenceProgress TemplateConversionCase TemplateConversionApplication
  TemplateMetadataCompleteness TemplateFixpointCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Progress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ))
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_task_progress (task : template_task (Σ := Σ)) : Type :=
  match task with
  | task_head Γ t h => forall A, typing Σ Γ t A ->
      eventually (fun fuel => template_whnf declarations universes fuel
        (trans_local Γ) (trans t) = Some (trans h.(head_task_end)))
  | task_types Γ A B s _ =>
      eventually (fun fuel => ∑ answer,
        isconv_template_direct declarations universes fuel (trans_local Γ)
          (trans (tSort s)) (Sort.super s) (trans A) (trans B) = Some answer)
  | task_values Γ t u A s _ =>
      eventually (fun fuel => ∑ answer,
        isconv_template_direct declarations universes fuel (trans_local Γ)
          (trans A) s (trans t) (trans u) = Some answer)
  end.

(** The first two operations of a type comparison expose the operands.
    Both calls follow retained traces at a strictly smaller rank. *)
Lemma template_ranked_type_heads Γ A B s (parent : template_type_task (Σ := Σ) Γ A B s)
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) ->
    template_task_progress child) :
  ∑ left : template_head_task (Σ := Σ) Γ A,
  ∑ right : template_head_task (Σ := Σ) Γ B,
    template_task_progress (task_head Γ A left) *
    template_task_progress (task_head Γ B right).
Proof.
  destruct (template_type_left_head_smaller Γ A B s parent) as [left smaller_left].
  destruct (template_type_right_head_smaller Γ A B s parent) as [right smaller_right].
  exists left, right. split; apply earlier; assumption.
Qed.

(** Only relevance decides whether a value needs its type and subjects
    exposed. The source typing proof is passed on unchanged to each query. *)
Lemma template_ranked_value_heads Γ t u A s (parent : template_value_task (Σ := Σ) Γ t u A s)
  (nonproof : Sort.is_sprop s = false)
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) ->
    template_task_progress child) :
  (∑ head : template_head_task (Σ := Σ) Γ A, template_task_progress (task_head Γ A head)) *
  (∑ head : template_head_task (Σ := Σ) Γ t, template_task_progress (task_head Γ t head)) *
  (∑ head : template_head_task (Σ := Σ) Γ u, template_task_progress (task_head Γ u head)).
Proof.
  destruct (template_value_type_head_smaller Γ t u A s parent nonproof) as [type_head smaller_type].
  destruct (template_value_left_head_smaller Γ t u A s parent nonproof) as [left smaller_left].
  destruct (template_value_right_head_smaller Γ t u A s parent nonproof) as [right smaller_right].
  split; [split|]; eexists; apply earlier; eassumption.
Qed.

Lemma template_retained_singleton_guard Γ ci p c brs
  (d : C.irrelevant_case_data Σ Γ ci p c brs) :
  (eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel (trans_local (C.ic_context d))
      (trans (tSort d.(C.ic_sort))) (Sort.super d.(C.ic_sort))
      (trans (C.ic_left d)) (trans (C.ic_right d)) = Some answer)) ->
  eventually (fun fuel => ∑ answer,
    template_compare_with fuel (template_compare_worker declarations universes fuel)
      (trans_local (C.ic_context d))
      (Ast.tSort (singleton_plan_sort (template_certified_singleton_plan wfΣ translated d)))
      (Sort.super (singleton_plan_sort (template_certified_singleton_plan wfΣ translated d)))
      (trans (singleton_plan_left (template_certified_singleton_plan wfΣ translated d)))
      (trans (singleton_plan_right (template_certified_singleton_plan wfΣ translated d))) = Some answer).
Proof.
  intros [bound complete]. exists bound. intros fuel enough.
  destruct (complete fuel enough) as [answer computed]. exists answer.
  rw template_certified_singleton_plan_left template_certified_singleton_plan_right.
  rw (template_compare_type_sort_irrelevant declarations universes fuel _ _ d.(C.ic_sort)).
  exact computed.
Qed.

Lemma template_ranked_singleton_step Γ ci p c brs
  (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
  (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
  (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
  (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) w (rest : C.whred Σ Γ (C.ic_reduct d) w)
  (stop : C.whnf Σ Γ w)
  (earlier : forall child, template_task_lt child
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := w;
         head_task_red := C.dn_red_step Σ Γ _ _ w
           (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest;
         head_task_stop := stop |}) -> template_task_progress child) :
  template_task_progress
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := w;
         head_task_red := C.dn_red_step Σ Γ _ _ w
           (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest;
         head_task_stop := stop |}).
Proof.
  intros A typed.
  pose (plan := template_certified_singleton_plan wfΣ translated d).
  pose proof (guard_progress := earlier _
    (template_step_guard_smaller Γ ci p c brs d nl nr left right equal w rest stop)).
  pose proof (reduct_progress := earlier _
    (template_head_reduct_smaller Γ _ _ w
      (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest stop)).
  apply (template_certified_singleton_iota_progress wfΣ hInj hNorm hComparison
    guards compatible translated d plan left right equal (trans w)).
  - exact (template_retained_singleton_guard Γ ci p c brs d guard_progress).
  - apply (reduct_progress A).
    exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed
      (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal)).
Qed.

Lemma template_ranked_singleton_stop Γ ci p c brs
  (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
  (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
  (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
  (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
  (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs))
  (earlier : forall child, template_task_lt child
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := tCase ci p c brs; head_task_red := red;
         head_task_stop := C.dn_whnf_ne Σ Γ _
           (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) |}) ->
    template_task_progress child) :
  template_task_progress
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := tCase ci p c brs; head_task_red := red;
         head_task_stop := C.dn_whnf_ne Σ Γ _
           (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) |}).
Proof.
  intros A typed.
  pose (plan := template_certified_singleton_plan wfΣ translated d).
  pose proof (guard_progress := earlier _
    (template_stuck_guard_smaller Γ ci p c brs d nl nr left right different red)).
  apply (template_certified_singleton_stuck_progress wfΣ hInj hNorm hComparison
    guards compatible translated d plan left right different).
  exact (template_retained_singleton_guard Γ ci p c brs d guard_progress).
Qed.

(** An endpoint only invokes guards contained in its neutral certificate.
    Their bounds are local to that certificate, including underneath a
    relevant match, a projection, and a blocked recursive argument. *)
Definition template_endpoint_guard_budget bound : Type :=
  forall Γ A B s (task : template_type_task (Σ := Σ) Γ A B s),
    template_type_task_size task < bound -> template_task_progress (task_types Γ A B s task).

Lemma template_endpoint_guard_budget_weaken small large : small <= large ->
  template_endpoint_guard_budget large -> template_endpoint_guard_budget small.
Proof. intros bounded ready Γ A B s task smaller. apply ready. lia. Qed.

Definition template_ranked_neutral_endpoint_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whne Γ t => fun cert =>
      template_endpoint_guard_budget (S (S (csize cert))) ->
      forall T, typing Σ Γ t T ->
      template_neutral_endpoint_progress (declarations := declarations) universes Γ t
  | _ => fun _ => unit
  end cert.

Theorem template_ranked_neutral_endpoint j (cert : C.certified_derivation Σ j) :
  template_ranked_neutral_endpoint_statement j cert.
Proof.
 induction cert; cbn [template_ranked_neutral_endpoint_statement] in *; try exact tt.
 - intros ready T typed. clear ready. apply template_neutral_endpoint_spine. intro args.
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   exact (template_assumption_spine_eventually (declarations := declarations) universes Γ i decl args selected empty).
 - intros ready T typed. apply template_neutral_endpoint_spine. intro args.
   exact (template_axiom_spine_eventually wfΣ translated universes Γ c u decl args d e).
 - intros ready T typed.
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   destruct (IHcert child_ready _ function) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   cbn [trans]. rw AstUtils.mkApps_app. exact (spine e (trans a :: args)).
 - intros ready U typed.
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   destruct (IHcert child_ready T t) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_relevant_case_spine_eventually wfΣ translated universes Γ ci p c brs mdecl idecl args
     d e cert bare).
 - intros ready T typed.
   pose (plan := template_certified_singleton_plan wfΣ translated d).
   pose (guard_task := ({| type_task_left := cert1; type_task_right := cert2 |} :
     template_type_task (Σ := Σ) (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort))).
   assert (smaller : template_type_task_size guard_task <
     S (S (S (csize cert1 + csize cert2)))).
   { change (csize cert1 + csize cert2 < S (S (S (csize cert1 + csize cert2)))). lia. }
   pose proof (compared := template_retained_singleton_guard Γ ci p c brs d
     (ready _ _ _ _ guard_task smaller)).
   pose proof (bare := template_certified_singleton_stuck_progress wfΣ hInj hNorm hComparison
     guards compatible translated d plan cert1 cert2 e compared).
   apply template_neutral_endpoint_spine. intro args.
   apply template_ordinary_spine_eventually; try reflexivity. exact bare.
 - intros ready T typed. clear ready. apply template_neutral_endpoint_spine. intro args. subst brs.
   exact (template_empty_case_spine_eventually wfΣ translated universes Γ ci p c mdecl idecl args d e e0).
 - intros ready T typed.
   destruct (annotated_projection_inversion typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   destruct (IHcert child_ready _ scrutinee) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_projection_spine_eventually (Σ := Σ) (declarations := declarations)
     universes Γ p u pars s c args cert bare).
 - intros ready T typed.
   change (template_neutral_endpoint_progress (declarations := declarations) universes Γ (mkApps (tFix mfix idx) [])).
   apply template_fix_endpoint_spine.
   change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (tFix mfix idx)) = Some (trans (tFix mfix idx)))).
   exists 1. intros [|fuel] enough; [lia|reflexivity].
 - intros ready T typed. apply template_fix_endpoint_spine.
   exact (template_short_fix_eventually (declarations := declarations) universes Γ mfix idx args narg fn e e0).
 - intros ready T typed.
   change (template_endpoint_guard_budget (S (S (S (csize cert))))) in ready.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj typed e selected argument sorted).
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   apply template_fix_endpoint_spine.
   destruct (relevance_of_sort annot.(aa_sdom)).
   + exact (template_stuck_fix_eventually universes Γ mfix idx args narg fn annot
       e selected cert relevance (IHcert child_ready _ argument).1).
   + exact (template_irrelevant_fix_eventually universes Γ mfix idx args narg fn annot
       e selected relevance).
 - intros ready T typed. apply template_fix_endpoint_spine.
   exact (template_typed_irrelevant_fix_progress wfΣ hInj universes Γ mfix idx args T narg fn a Targ
     typed e e0 t i).
Qed.

Theorem template_ranked_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
  (earlier : forall child, template_task_lt child
    (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
      head_task_stop := normal |}) -> template_task_progress child) :
  template_task_progress
    (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
      head_task_stop := normal |}).
Proof.
  intros A typed. unfold C.whnf in normal. depelim normal.
  all: try solve [exists 1; intros [|fuel] enough; [lia|reflexivity]].
  - assert (ready : template_endpoint_guard_budget (S (S (csize normal)))).
    { intros Δ X Y s task smaller. apply earlier. left.
      change (template_type_task_size task < S (S (csize normal))). exact smaller. }
    exact (template_ranked_neutral_endpoint _ normal ready _ typed).1.
  - exists 2. intros [|[|fuel]] enough; try lia.
    exact (template_whnf_inductive universes fuel Γ i u args).
  - exists 2. intros [|[|fuel]] enough; try lia.
    exact (template_whnf_constructor universes fuel Γ i k u args).
  - exists 2. intros [|[|fuel]] enough; try lia.
    apply template_whnf_cofix_spine.
Qed.

Definition template_retained_red_typing_statement j : Type :=
  match j with
  | C.nj_red Γ t u => forall A, typing Σ Γ t A -> typing Σ Γ u A
  | _ => unit
  end.

Lemma template_retained_red_typing j (red : C.certified_derivation Σ j) :
  template_retained_red_typing_statement j.
Proof.
  induction red; cbn [template_retained_red_typing_statement] in *; try exact tt.
  - intros A typed. exact typed.
  - intros A typed. apply IHred2.
    exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed red1).
Qed.

(** A context that forces a child can reuse the child's retained endpoint
    and the caller's reduction tail. [context_equal] is an equation for the
    concrete evaluator context; it contains no definedness assumption. *)
Lemma template_ranked_head_context_progress Γ t T (F : term -> term)
  (typed_child : typing Σ Γ t T)
  (parent : template_head_task (Σ := Σ) Γ (F t))
  (inner : template_head_task (Σ := Σ) Γ t)
  (inner_smaller : template_task_lt (task_head Γ t inner) (task_head Γ (F t) parent))
  (prefix : C.whred Σ Γ (F t) (F inner.(head_task_end)))
  (reduces : 0 < template_red_length prefix)
  (context_equal :
    template_head_eventually_equal declarations universes (trans_local Γ)
      (trans t) (trans inner.(head_task_end)) ->
    template_head_eventually_equal declarations universes (trans_local Γ)
      (trans (F t)) (trans (F inner.(head_task_end))))
  (earlier : forall child, template_task_lt child (task_head Γ (F t) parent) ->
    template_task_progress child) :
  template_task_progress (task_head Γ (F t) parent).
Proof.
  intros A typed.
  pose proof (child_ready := earlier _ inner_smaller T typed_child).
  pose proof (endpoint_smaller := template_head_endpoint_smaller Γ t inner _ inner_smaller).
  pose proof (endpoint_typed := template_retained_red_typing _ inner.(head_task_red) T typed_child).
  pose proof (endpoint_ready := earlier _ endpoint_smaller T endpoint_typed).
  pose proof (same := template_head_eventually_equal_value declarations universes (trans_local Γ)
    _ _ (trans inner.(head_task_end)) child_ready endpoint_ready).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ _ _ prefix reduces parent)
    as [residual [endpoint residual_smaller]].
  pose proof (residual_typed := template_retained_red_typing _ prefix A typed).
  pose proof (continued := earlier _ residual_smaller A residual_typed).
  rw endpoint in continued.
  exact (template_head_eventually_equal_progress declarations universes (trans_local Γ)
    _ _ (trans parent.(head_task_end)) (context_equal same) continued).
Qed.

(** When the function of a flattened application reduces, evaluate it and
    continue with the caller's retained tail. The normalized function may
    itself have a spine, including a short or blocked fixpoint spine. *)
Theorem template_ranked_reducing_application_head Γ h args
  (not_app : isApp h = false) (nonempty : args <> [])
  (parent : template_head_task (Σ := Σ) Γ (mkApps h args))
  (inner : template_head_task (Σ := Σ) Γ h)
  (inner_smaller : template_task_lt (task_head Γ h inner) (task_head Γ (mkApps h args) parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ (mkApps h args) parent) ->
    template_task_progress child) :
  template_task_progress (task_head Γ (mkApps h args) parent).
Proof.
  intros A typed.
  destruct (template_mkApps_components_typed typed) as [[F head_typed] arguments_typed].
  pose proof (head_ready := earlier _ inner_smaller F head_typed).
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun f => mkApps f args) (fun f g step => template_head_step_mkApps Γ f g args step))
    as [prefix same_length].
  destruct (template_head_after_prefix wfΣ hNorm hInj _ prefix parent)
    as [residual [[endpoint bounded] strict]].
  assert (smaller : template_head_task_size residual < template_head_task_size parent).
  { apply strict. now rw same_length. }
  pose proof (residual_typed := template_retained_red_typing _ prefix A typed).
  assert (residual_lower : template_task_lt
    (task_head Γ _ residual) (task_head Γ (mkApps h args) parent)) by (now left).
  pose proof (continued := earlier _ residual_lower A residual_typed).
  rw endpoint in continued.
  destruct (decompose_app inner.(head_task_end)) as [g pre] eqn:decomposed.
  pose proof (rebuilt := decompose_app_inv decomposed).
  pose proof (g_atom := decompose_app_notApp _ _ _ decomposed).
  assert (flattened : mkApps inner.(head_task_end) args = mkApps g (pre ++ args)).
  { rw rebuilt -mkApps_app. reflexivity. }
  pose (flat_task := template_head_task_transport flattened residual).
  destruct (template_spine_head_bound Γ g (pre ++ args) flat_task) as [atom_task atom_bounded].
  pose proof (same_size := template_head_task_transport_size (Γ := Γ) flattened residual).
  fold flat_task in same_size.
  assert (atom_smaller : template_task_lt
    (task_head Γ g atom_task) (task_head Γ (mkApps h args) parent)).
  { left. change (template_head_task_size atom_task < template_head_task_size parent). lia. }
  assert (flat_typed : typing Σ Γ (mkApps g (pre ++ args)) A) by (now rw -flattened).
  destruct (template_mkApps_components_typed flat_typed) as [[G atom_typed] _].
  assert (atom_normal : C.whnf Σ Γ g).
  { apply (template_certified_spine_head_whnf Γ g pre).
    rw -rebuilt. exact inner.(head_task_stop). }
  pose proof (atom_endpoint := PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
    atom_task.(head_task_red) atom_task.(head_task_stop) (C.dn_red_refl Σ Γ g) atom_normal).
  pose proof (atom_ready := earlier _ atom_smaller G atom_typed).
  rw atom_endpoint in atom_ready.
  assert (source_atom : Ast.isApp (trans h) = false).
  { rw (template_origin_trans h not_app)
      (template_application_spine_no_prefix wfΣ hInj nonempty typed).
    cbn [map Ast.mkApps]. exact (template_origin_head_not_app h not_app). }
  assert (full_nonempty : pre ++ args <> []).
  { intro empty. apply app_eq_nil in empty as [_ empty]. contradiction. }
  assert (target_atom : Ast.isApp (trans g) = false).
  { rw (template_origin_trans g g_atom)
      (template_application_spine_no_prefix wfΣ hInj full_nonempty flat_typed).
    cbn [map Ast.mkApps]. exact (template_origin_head_not_app g g_atom). }
  assert (raw_nonempty : map (fun a => trans a.(aa_arg)) args <> []).
  { destruct args; [contradiction|discriminate]. }
  rw rebuilt trans_mkApps in head_ready.
  rw flattened trans_mkApps map_app in continued.
  change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (mkApps h args)) = Some (trans parent.(head_task_end)))).
  rw trans_mkApps.
  exact (template_flat_application_progress declarations universes (trans_local Γ)
    (trans h) (trans g) (map (fun a => trans a.(aa_arg)) pre)
    (map (fun a => trans a.(aa_arg)) args) (trans parent.(head_task_end))
    source_atom target_atom raw_nonempty head_ready atom_ready continued).
Qed.

Theorem template_ranked_reducing_projection Γ p u pars s c T
  (typed_child : typing Σ Γ c T)
  (parent : template_head_task (Σ := Σ) Γ (tProj p u pars s c))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) :
  template_task_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun c => tProj p u pars s c) (fun x y step => C.dn_step_proj Σ Γ p u pars s x y step))
    as [prefix same_length].
  eapply (template_ranked_head_context_progress Γ c T (fun c => tProj p u pars s c)
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intro equal.
    exact (template_head_eventually_equal_projection declarations universes (trans_local Γ)
      p (trans c) (trans inner.(head_task_end)) equal []).
  - exact earlier.
Qed.

Theorem template_ranked_reducing_case Γ ci p c brs T md id
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) (typed_child : typing Σ Γ c T)
  (parent : template_head_task (Σ := Σ) Γ (tCase ci p c brs))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) :
  template_task_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun c => typing Σ Γ c T) (fun c => tCase ci p c brs) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed step)
    (fun x y typed step => C.dn_step_case Σ Γ ci p x y brs T md id declared relevant typed step))
    as [prefix same_length].
  eapply (template_ranked_head_context_progress Γ c T (fun c => tCase ci p c brs)
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intro equal.
    destruct (template_declared_inductive wfΣ translated declared)
      as [rawmd [rawid [[block body] lookup]]].
    assert (raw_relevant : rawid.(Ast.Env.ind_relevance) = Relevant).
    { now rw (template_translated_relevance _ _ _ _ _ _ body). }
    exact (template_head_eventually_equal_relevant_case declarations universes (trans_local Γ)
      ci (template_erased_predicate p) (trans c) (trans inner.(head_task_end))
      (map template_erased_branch brs) rawmd rawid lookup raw_relevant equal []).
  - exact earlier.
Qed.

Theorem template_ranked_reducing_fix_argument Γ ds idx pre a suffix fn Targ
  (unfolded : unfold_fix ds idx = Some (#|pre|, fn))
  (typed_child : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tFix ds idx) (pre ++ a :: suffix)))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) :
  template_task_progress (task_head Γ _ parent).
Proof.
  pose (F := fun x => mkApps (tFix ds idx) (pre ++ template_replace_argument a x :: suffix)).
  destruct a as [na sa sb dom cod arg]. cbn in typed_child, inner, inner_smaller, reduces.
  change (typing Σ Γ arg Targ) in typed_child.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun x => typing Σ Γ x Targ) F typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed step)
    (fun x y typed step => C.dn_fix_arg Σ Γ ds idx pre
      (mk_app_annot na sa sb dom cod x) suffix y #|pre| fn Targ
      unfolded eq_refl typed relevant step)) as [prefix same_length].
  intros A typed.
  assert (context_equal :
    template_head_eventually_equal declarations universes (trans_local Γ)
      (trans arg) (trans inner.(head_task_end)) ->
    template_head_eventually_equal declarations universes (trans_local Γ)
      (trans (F arg)) (trans (F inner.(head_task_end)))).
  { exact (template_fix_argument_eventually_equal wfΣ hInj universes Γ ds idx pre
      (mk_app_annot na sa sb dom cod arg) suffix inner.(head_task_end) fn A Targ
      typed unfolded typed_child relevant). }
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_ranked_head_context_progress Γ arg Targ F typed_child parent inner
    inner_smaller prefix prefix_reduces context_equal earlier A typed).
Qed.

(** Cancel one certified source step, keeping the caller's actual endpoint
    and tail. This works even when the step's typing evidence was obtained
    independently of the caller's certificate. *)
Lemma template_ranked_step_continuation Γ t u (step : C.whred1 Σ Γ t u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_task_progress child)
  A (typed : typing Σ Γ t A) :
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans u) = Some (trans parent.(head_task_end))).
Proof.
  pose (prefix := C.dn_red_step Σ Γ t u u step (C.dn_red_refl Σ Γ u)).
  assert (reduces : 0 < template_red_length prefix) by (change (0 < 1); lia).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ t u prefix reduces parent)
    as [residual [endpoint smaller]].
  pose proof (reduct_typed := template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed step).
  pose proof (ready := earlier _ smaller A reduct_typed). now rw endpoint in ready.
Qed.

Lemma template_ranked_primitive_step Γ t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_task_progress child) :
  template_task_progress (task_head Γ t parent).
Proof.
  intros A typed.
  exact (template_head_contractions_eventually wfΣ translated universes
    (template_head_next Σ Γ t u u contraction (template_head_done Σ Γ u)) _
    (template_ranked_step_continuation Γ t u step parent earlier A typed)).
Qed.

Lemma template_ranked_atom_step_spine Γ t u (step : C.whred1 Σ Γ t u) args
  (atom : isApp t = false) (nonempty : args <> [])
  (parent : template_head_task (Σ := Σ) Γ (mkApps t args))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) :
  template_task_progress (task_head Γ _ parent).
Proof.
  destruct (template_spine_head_smaller Γ t args nonempty parent) as [inner smaller].
  exact (template_ranked_reducing_application_head Γ t args atom nonempty parent inner smaller
    (template_head_task_reduces wfΣ hNorm hInj Γ t u step inner) earlier).
Qed.

Lemma template_ranked_head_transport Γ t u (same : t = u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_task_progress child) :
  (forall child, template_task_lt child (task_head Γ u (template_head_task_transport same parent)) ->
    template_task_progress child) *
  (template_task_progress (task_head Γ u (template_head_task_transport same parent)) ->
    template_task_progress (task_head Γ t parent)).
Proof. destruct same. split; [exact earlier|exact (fun ready => ready)]. Qed.

Lemma template_ranked_atom_primitive_spine Γ t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u) (atom : isApp t = false) outer
  (parent : template_head_task (Σ := Σ) Γ (mkApps t outer))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) :
  template_task_progress (task_head Γ _ parent).
Proof.
  destruct outer as [|a outer].
  - exact (template_ranked_primitive_step Γ t u step contraction parent earlier).
  - exact (template_ranked_atom_step_spine Γ t u step (a :: outer) atom
      ltac:(discriminate) parent earlier).
Qed.

Definition template_ranked_step_statement j (step : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Γ t u => fun step => forall outer
      (parent : template_head_task (Σ := Σ) Γ (mkApps t outer)),
      csize step < template_head_task_size parent ->
      (forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) ->
      template_task_progress (task_head Γ _ parent)
  | _ => fun _ => unit
  end step.

Local Ltac ranked_primitive_spine source_step outer parent earlier :=
  lazymatch type of source_step with
  | C.certified_derivation ?env (C.nj_step ?ctx ?src ?dst) =>
      let primitive := fresh "primitive" in
      assert (primitive : template_head_contraction env ctx src dst) by (econstructor; eassumption);
      exact (template_ranked_atom_primitive_spine ctx src dst source_step primitive eq_refl outer parent earlier)
  end.

Theorem template_ranked_head_step j (cert : C.certified_derivation Σ j) :
  template_ranked_step_statement j cert.
Proof.
  induction cert; cbn [template_ranked_step_statement] in *; try exact tt.
  all: intros outer parent bounded earlier.
  all: lazymatch type of bounded with
    | certified_derivation_size _ ?step < _ => pose (source_step := step)
    end.
  - intros X typed.
    pose proof (next := template_ranked_step_continuation Γ _ _
      (template_head_step_mkApps Γ _ _ outer source_step) parent earlier X typed).
    exact (template_beta_spine_eventually (declarations := declarations) universes Γ
      na' sA' sB' A' B' b (mk_app_annot na sA sB A B a) outer (trans parent.(head_task_end)) next).
  - ranked_primitive_spine source_step outer parent earlier.
  - assert (selected : ∑ decl, (nth_error Γ i = Some decl) * (decl.(decl_body) = Some body)).
    { clear -e. destruct (nth_error Γ i) as [decl|] eqn:found; [|discriminate e].
      cbn in e. injection e as defined. exists decl. exact (eq_refl, defined). }
    destruct selected as [decl [found defined]]. ranked_primitive_spine source_step outer parent earlier.
  - ranked_primitive_spine source_step outer parent earlier.
  - destruct outer as [|a outer].
    + intros X typed.
      exact (template_typed_iota_eventually wfΣ hInj translated (trans parent.(head_task_end))
        d e e0 e1 typed (template_ranked_step_continuation Γ _ _ source_step parent earlier X typed)).
    + exact (template_ranked_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
  - destruct outer as [|a outer].
    + intros X typed.
      pose (plan := template_certified_singleton_plan wfΣ translated d).
      pose (guard_task := ({| type_task_left := cert1; type_task_right := cert2 |} :
        template_type_task (Σ := Σ) (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort))).
      assert (guard_lower : template_task_lt (task_types _ _ _ _ guard_task)
        (task_head Γ _ parent)).
      { left. change (csize cert1 + csize cert2 < template_head_task_size parent).
        change (S (csize cert1 + csize cert2) < template_head_task_size parent) in bounded. lia. }
      apply (template_certified_singleton_iota_progress wfΣ hInj hNorm hComparison
        guards compatible translated d plan cert1 cert2 e (trans parent.(head_task_end))).
      * exact (template_retained_singleton_guard Γ ci p c brs d (earlier _ guard_lower)).
      * exact (template_ranked_step_continuation Γ _ _ source_step parent earlier X typed).
    + exact (template_ranked_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
  - ranked_primitive_spine source_step outer parent earlier.
  - ranked_primitive_spine source_step outer parent earlier.
  - intros X typed.
    pose proof (next := template_ranked_step_continuation Γ _ _
      (template_head_step_mkApps Γ _ _ outer source_step) parent earlier X typed).
    pose (value := trans parent.(head_task_end)).
    change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (trans (mkApps (mkApps fn args) outer)) = Some value)) in next.
    change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (trans (mkApps (mkApps (tFix mfix idx) args) outer)) = Some value)).
    rw -mkApps_app in next.
    rewrite <- mkApps_app.
    assert (typed_flat : typing Σ Γ (mkApps (tFix mfix idx) (args ++ outer)) X).
    { rw mkApps_app. exact typed. }
    assert (inside : narg < #|args|) by (apply nth_error_Some; rw e1; discriminate).
    assert (selected : nth_error (args ++ outer) narg = Some a).
    { rw nth_error_app1; assumption. }
    assert (constructor : isConstruct_app a.(aa_arg) = true).
    { pose proof e0 as selected_constructor. unfold is_constructor in selected_constructor.
      now rw nth_error_map e1 in selected_constructor. }
    exact (template_typed_constructor_fix_progress wfΣ hInj universes Γ mfix idx (args ++ outer)
      X narg fn a Targ value typed_flat e selected constructor t0 i next).
  - subst narg.
    assert (flattened : mkApps (mkApps (tFix mfix idx) (pre ++ a :: suffix)) outer =
      mkApps (tFix mfix idx) (pre ++ a :: (suffix ++ outer))).
    { rw -mkApps_app -app_assoc. reflexivity. }
    pose (flat_parent := template_head_task_transport flattened parent).
    destruct (template_ranked_head_transport Γ _ _ flattened parent earlier) as [flat_earlier readback].
    apply readback.
    destruct (template_fix_argument_smaller wfΣ hInj hNorm hComparison a e eq_refl
      (Targ; (t, i)) flat_parent) as [inner smaller].
    exact (template_ranked_reducing_fix_argument Γ mfix idx pre a (suffix ++ outer) fn Targ
      e t i flat_parent inner smaller
      (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier).
  - apply (IHcert (mk_app_annot na sA sB A B a :: outer) parent).
    + change (S (csize cert) < template_head_task_size parent) in bounded.
      change (csize cert < template_head_task_size parent). lia.
    + exact earlier.
  - destruct outer as [|a outer].
    + destruct (template_case_scrutinee_smaller wfΣ d e parent) as [inner smaller].
      exact (template_ranked_reducing_case Γ ci p c brs T mdecl idecl d e t parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier).
    + exact (template_ranked_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
  - destruct outer as [|a outer].
    + intros X typed.
      destruct (annotated_projection_inversion typed)
        as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
      destruct (template_projection_scrutinee_smaller parent) as [inner smaller].
      exact (template_ranked_reducing_projection Γ p u pars s c _ scrutinee parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier X typed).
    + exact (template_ranked_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
Qed.

(** The head part of the joint induction covers every certified reduction
    constructor. Only the comparison part of that induction remains to be
    supplied. *)
Theorem template_ranked_head_body Γ t (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_task_progress child) :
  template_task_progress (task_head Γ t parent).
Proof.
  destruct parent as [w red stop]. unfold C.whred in red. depelim red.
  - exact (template_ranked_whnf_endpoint Γ t stop earlier).
  - pose proof (step_progress := template_ranked_head_step _ red1).
    cbn [template_ranked_step_statement] in step_progress.
    apply (step_progress [] {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ t u w red1 red2; head_task_stop := stop |}); [|exact earlier].
    change (csize red1 < S (csize red1 + csize red2) + csize stop). lia.
Qed.

End Progress.
