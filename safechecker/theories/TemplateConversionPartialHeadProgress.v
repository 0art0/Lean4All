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
  TemplateMetadataCompleteness TemplateFixpointCompleteness
 TemplateConversionRankProgress TemplateConversionPartial TemplateConversionPartialGraph
 TemplateConversionPartialCongruence TemplateConversionPartialEndpoint TemplateConversionPartialOrder
 TemplateConversionPartialReduction TemplateConversionPartialSimulation TemplateConversionPartialIota TemplateConversionPartialSingleton
 PartialFixpointGraph TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Progress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation universes := (template_constraint_universes Σ).
Context `{model : template_local_model declarations universes}.

(** The head evaluator makes head tasks and singleton type comparisons.
    Value comparison requests belong to the comparison part of the induction. *)
Definition template_partial_head_call_progress (task : template_task (Σ := Σ)) : Prop :=
 match task with
 | task_head Γ t h => forall A, typing Σ Γ t A ->
   template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans h.(head_task_end)))
 | task_types Γ A B s h =>
   template_local_call (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans A) (trans B))
     (Some (normal_form_eqb Σ h.(type_task_left_form) h.(type_task_right_form)))
 | task_values _ _ _ _ _ _ => True
 end.

Lemma template_partial_head_context_progress Γ t T (F : term -> term)
  (typed_child : typing Σ Γ t T)
  (parent : template_head_task (Σ := Σ) Γ (F t))
  (inner : template_head_task (Σ := Σ) Γ t)
  (inner_smaller : template_task_lt (task_head Γ t inner) (task_head Γ (F t) parent))
  (prefix : C.whred Σ Γ (F t) (F inner.(head_task_end)))
  (reduces : 0 < template_red_length prefix)
  (context_equal :
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans t) (trans inner.(head_task_end)) ->
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans (F t)) (trans (F inner.(head_task_end))))
  (earlier : forall child, template_task_lt child (task_head Γ (F t) parent) ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ (F t) parent).
Proof.
  intros A typed.
  pose proof (child_ready := earlier _ inner_smaller T typed_child).
  pose proof (endpoint_smaller := template_head_endpoint_smaller Γ t inner _ inner_smaller).
  pose proof (endpoint_typed := template_retained_red_typing wfΣ hInj hNorm hComparison _ inner.(head_task_red) T typed_child).
  pose proof (endpoint_ready := earlier _ endpoint_smaller T endpoint_typed).
  pose proof (same := template_generic_head_equal_value declarations universes (trans_local Γ)
    _ _ (trans inner.(head_task_end)) child_ready endpoint_ready).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ _ _ prefix reduces parent)
    as [residual [endpoint residual_smaller]].
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hNorm hComparison _ prefix A typed).
  pose proof (continued := earlier _ residual_smaller A residual_typed).
  rw endpoint in continued.
  exact (template_generic_head_equal_progress declarations universes (trans_local Γ)
    _ _ (trans parent.(head_task_end)) (context_equal same) continued).
Qed.

(** When the function of a flattened application reduces, evaluate it and
    continue with the caller's retained tail. The normalized function may
    itself have a spine, including a short or blocked fixpoint spine. *)
Theorem template_partial_reducing_application_head Γ h args
  (not_app : isApp h = false) (nonempty : args <> [])
  (parent : template_head_task (Σ := Σ) Γ (mkApps h args))
  (inner : template_head_task (Σ := Σ) Γ h)
  (inner_smaller : template_task_lt (task_head Γ h inner) (task_head Γ (mkApps h args) parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ (mkApps h args) parent) ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ (mkApps h args) parent).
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
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hNorm hComparison _ prefix A typed).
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
  change (template_local_call (request_whnf (trans_local Γ) (trans (mkApps h args)))
    (Some (trans parent.(head_task_end)))).
  rw trans_mkApps.
  exact (template_generic_flat_application declarations universes (trans_local Γ)
    (trans h) (trans g) (map (fun a => trans a.(aa_arg)) pre)
    (map (fun a => trans a.(aa_arg)) args) (Some (trans parent.(head_task_end)))
    source_atom target_atom raw_nonempty head_ready atom_ready continued).
Qed.

Theorem template_partial_reducing_projection Γ p u pars s c T
  (typed_child : typing Σ Γ c T)
  (parent : template_head_task (Σ := Σ) Γ (tProj p u pars s c))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun c => tProj p u pars s c) (fun x y step => C.dn_step_proj Σ Γ p u pars s x y step))
    as [prefix same_length].
  eapply (template_partial_head_context_progress Γ c T (fun c => tProj p u pars s c)
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intro equal.
    exact (template_generic_head_equal_projection declarations universes (trans_local Γ)
      p (trans c) (trans inner.(head_task_end)) equal).
  - exact earlier.
Qed.

Theorem template_partial_reducing_case Γ ci p c brs T md id
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) (typed_child : typing Σ Γ c T)
  (parent : template_head_task (Σ := Σ) Γ (tCase ci p c brs))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun c => typing Σ Γ c T) (fun c => tCase ci p c brs) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed step)
    (fun x y typed step => C.dn_step_case Σ Γ ci p x y brs T md id declared relevant typed step))
    as [prefix same_length].
  eapply (template_partial_head_context_progress Γ c T (fun c => tCase ci p c brs)
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intro equal.
    destruct (template_declared_inductive wfΣ translated declared)
      as [rawmd [rawid [[block body] lookup]]].
    assert (raw_relevant : rawid.(Ast.Env.ind_relevance) = Relevant).
    { now rw (template_translated_relevance _ _ _ _ _ _ body). }
    exact (template_generic_head_equal_case declarations universes (trans_local Γ)
      ci (template_erased_predicate p) (trans c) (trans inner.(head_task_end))
      (map template_erased_branch brs) rawmd rawid lookup raw_relevant equal).
  - exact earlier.
Qed.


Lemma template_partial_fix_argument_equal Γ ds idx pre a suffix a' fn T Targ
 (typed : typing Σ Γ (mkApps (tFix ds idx) (pre ++ a :: suffix)) T)
 (unfolded : unfold_fix ds idx = Some (#|pre|,fn))
 (left : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) :
 template_generic_head_equal declarations universes (trans_local Γ) (trans a.(aa_arg)) (trans a') ->
 template_generic_head_equal declarations universes (trans_local Γ)
   (trans (mkApps (tFix ds idx) (pre ++ a :: suffix)))
   (trans (mkApps (tFix ds idx) (pre ++ template_replace_argument a a' :: suffix))).
Proof.
 intro equal.
 assert (selected : nth_error (pre ++ a :: suffix) #|pre| = Some a).
 { clear. induction pre; cbn; auto. }
 pose proof (relevance := template_typed_fix_relevance wfΣ hInj typed unfolded selected left relevant).
 rw !trans_mkApps !map_app.
 change (template_generic_head_equal declarations universes (trans_local Γ)
   (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a.(aa_arg) :: map (fun a => trans a.(aa_arg)) suffix))
   (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a' :: map (fun a => trans a.(aa_arg)) suffix))).
 eapply template_generic_head_equal_fix_argument; [|exact relevance|exact equal].
 now rw trans_unfold_fix unfolded /= length_map.
Qed.

Theorem template_partial_reducing_fix_argument Γ ds idx pre a suffix fn Targ
  (unfolded : unfold_fix ds idx = Some (#|pre|, fn))
  (typed_child : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tFix ds idx) (pre ++ a :: suffix)))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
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
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans arg) (trans inner.(head_task_end)) ->
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans (F arg)) (trans (F inner.(head_task_end)))).
  { exact (template_partial_fix_argument_equal Γ ds idx pre
      (mk_app_annot na sa sb dom cod arg) suffix inner.(head_task_end) fn A Targ
      typed unfolded typed_child relevant). }
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_partial_head_context_progress Γ arg Targ F typed_child parent inner
    inner_smaller prefix prefix_reduces context_equal earlier A typed).
Qed.


Lemma template_partial_step_continuation Γ t u (step : C.whred1 Σ Γ t u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child)
  A (typed : typing Σ Γ t A) :
  template_local_call (request_whnf (trans_local Γ) (trans u))
    (Some (trans parent.(head_task_end))).
Proof.
  pose (prefix := C.dn_red_step Σ Γ t u u step (C.dn_red_refl Σ Γ u)).
  assert (reduces : 0 < template_red_length prefix) by (change (0 < 1); lia).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ t u prefix reduces parent)
    as [residual [endpoint smaller]].
  pose proof (reduct_typed := template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed step).
  pose proof (ready := earlier _ smaller A reduct_typed). now rw endpoint in ready.
Qed.

Lemma template_partial_primitive_step Γ t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ t parent).
Proof.
  intros A typed.
  exact (template_partial_contraction_prefix wfΣ translated universes Γ t u contraction _
    (template_partial_step_continuation Γ t u step parent earlier A typed)).
Qed.

Lemma template_partial_atom_step_spine Γ t u (step : C.whred1 Σ Γ t u) args
  (atom : isApp t = false) (nonempty : args <> [])
  (parent : template_head_task (Σ := Σ) Γ (mkApps t args))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_spine_head_smaller Γ t args nonempty parent) as [inner smaller].
  exact (template_partial_reducing_application_head Γ t args atom nonempty parent inner smaller
    (template_head_task_reduces wfΣ hNorm hInj Γ t u step inner) earlier).
Qed.

Lemma template_partial_head_transport Γ t u (same : t = u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child) :
  (forall child, template_task_lt child (task_head Γ u (template_head_task_transport same parent)) ->
    template_partial_head_call_progress child) *
  (template_partial_head_call_progress (task_head Γ u (template_head_task_transport same parent)) ->
    template_partial_head_call_progress (task_head Γ t parent)).
Proof. destruct same. split; [exact earlier|exact (fun ready => ready)]. Qed.

Lemma template_partial_atom_primitive_spine Γ t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u) (atom : isApp t = false) outer
  (parent : template_head_task (Σ := Σ) Γ (mkApps t outer))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct outer as [|a outer].
  - exact (template_partial_primitive_step Γ t u step contraction parent earlier).
  - exact (template_partial_atom_step_spine Γ t u step (a :: outer) atom
      ltac:(discriminate) parent earlier).
Qed.

Definition template_partial_step_statement j (step : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Γ t u => fun step => forall outer
      (parent : template_head_task (Σ := Σ) Γ (mkApps t outer)),
      csize step < template_head_task_size parent ->
      (forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) ->
      template_partial_head_call_progress (task_head Γ _ parent)
  | _ => fun _ => unit
  end step.

Local Ltac partial_primitive_spine source_step outer parent earlier :=
  lazymatch type of source_step with
  | C.certified_derivation ?env (C.nj_step ?ctx ?src ?dst) =>
      let primitive := fresh "primitive" in
      assert (primitive : template_head_contraction env ctx src dst) by (econstructor; eassumption);
      exact (template_partial_atom_primitive_spine ctx src dst source_step primitive eq_refl outer parent earlier)
  end.


Lemma template_partial_constructor_fix Γ ds idx args X narg fn a Targ result
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) X)
 (unfolded : unfold_fix ds idx = Some (narg,fn))
 (selected : nth_error args narg = Some a)
 (constructor : isConstruct_app a.(aa_arg) = true)
 (argument : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
 (continued : template_local_call (request_whnf (trans_local Γ) (trans (mkApps fn args))) result) :
 template_local_call (request_whnf (trans_local Γ) (trans (mkApps (tFix ds idx) args))) result.
Proof.
 pose proof (relevance := template_typed_fix_relevance wfΣ hInj typed unfolded selected argument relevant).
 assert (shape : ∑ ind k inst fields, a.(aa_arg) = tConstruct ind k inst fields).
 { clear -constructor. destruct a.(aa_arg); cbn in constructor; try discriminate.
   do 4 eexists. reflexivity. }
 destruct shape as [ind [k [inst [fields shape]]]].
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 pose proof (split_args := template_spine_selected_split _ _ _ raw_selected).
 rw trans_mkApps. rw trans_mkApps in continued.
 assert (nonempty : args <> []).
 { intro empty. subst args. destruct narg; discriminate selected. }
 destruct args as [|first args]; [contradiction|].
 eapply template_generic_whnf_application with (prefix := []).
 - apply template_generic_whnf_leaf. exact I.
 - reflexivity.
 - eapply template_generic_application_fix with (arg := trans a.(aa_arg))
     (arg' := trans a.(aa_arg)) (ind := ind) (k := k) (inst := inst)
     (fields := map trans fields).
   + now rw trans_unfold_fix unfolded.
   + exact raw_selected.
   + exact relevance.
   + rw shape. apply template_partial_simulate_constructor.
   + rw shape. cbn [trans]. apply AstUtils.decompose_app_mkApps. reflexivity.
   + rw -split_args. exact continued.
Qed.


Theorem template_partial_head_step j (cert : C.certified_derivation Σ j) :
  template_partial_step_statement j cert.
Proof.
  induction cert; cbn [template_partial_step_statement] in *; try exact tt.
  all: intros outer parent bounded earlier.
  all: lazymatch type of bounded with
    | certified_derivation_size _ ?step < _ => pose (source_step := step)
    end.
  - intros X typed.
    pose proof (next := template_partial_step_continuation Γ _ _
      (template_head_step_mkApps Γ _ _ outer source_step) parent earlier X typed).
    exact (template_partial_simulate_beta declarations universes Γ
      na sA sB A B na' sA' sB' A' B' b a outer _ next).
  - partial_primitive_spine source_step outer parent earlier.
  - assert (selected : ∑ decl, (nth_error Γ i = Some decl) * (decl.(decl_body) = Some body)).
    { clear -e. destruct (nth_error Γ i) as [decl|] eqn:found; [|discriminate e].
      cbn in e. injection e as defined. exists decl. exact (eq_refl, defined). }
    destruct selected as [decl [found defined]]. partial_primitive_spine source_step outer parent earlier.
  - partial_primitive_spine source_step outer parent earlier.
  - destruct outer as [|a outer].
    + intros X typed.
      exact (template_partial_typed_iota wfΣ translated universes (Some (trans parent.(head_task_end)))
        d e e0 e1 typed (template_iota_instance_agreement wfΣ hInj typed)
        (template_partial_step_continuation Γ _ _ source_step parent earlier X typed)).
    + exact (template_partial_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
  - destruct outer as [|a outer].
    + intros X typed.
      pose (guard_task := ({| type_task_left := cert1; type_task_right := cert2 |} :
        template_type_task (Σ := Σ) (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort))).
      assert (guard_lower : template_task_lt (task_types _ _ _ _ guard_task)
        (task_head Γ _ parent)).
      { left. change (csize cert1 + csize cert2 < template_head_task_size parent).
        change (S (csize cert1 + csize cert2) < template_head_task_size parent) in bounded. lia. }
      replace (Some (trans parent.(head_task_end))) with
        (if constructor_fields_are_proofs d.(C.ic_cdecl) && true
         then Some (trans parent.(head_task_end)) else Some (trans (tCase ci p c brs)))
        by (rw (normal_case_guard_fields _ _ _ _ e); reflexivity).
      apply (template_partial_certified_singleton wfΣ translated Γ ci p c brs d true
        (trans parent.(head_task_end))).
      * pose proof (compared := earlier _ guard_lower).
        change (template_local_call (request_compare (trans_local (C.ic_context d))
          (Ast.tSort Sort.type0) (Sort.super Sort.type0)
          (trans (C.ic_left d)) (trans (C.ic_right d))) (Some (normal_form_eqb Σ nl nr))) in compared.
        now rw (normal_case_guard_comparison _ _ _ _ e) in compared.
      * intro accepted. exact (template_partial_step_continuation Γ _ _ source_step parent earlier X typed).
    + exact (template_partial_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
  - partial_primitive_spine source_step outer parent earlier.
  - partial_primitive_spine source_step outer parent earlier.
  - intros X typed.
    pose proof (next := template_partial_step_continuation Γ _ _
      (template_head_step_mkApps Γ _ _ outer source_step) parent earlier X typed).
    pose (value := trans parent.(head_task_end)).
    change (template_local_call (request_whnf (trans_local Γ)
      (trans (mkApps (mkApps fn args) outer))) (Some value)) in next.
    change (template_local_call (request_whnf (trans_local Γ)
      (trans (mkApps (mkApps (tFix mfix idx) args) outer))) (Some value)).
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
    exact (template_partial_constructor_fix Γ mfix idx (args ++ outer)
      X narg fn a Targ (Some value) typed_flat e selected constructor t0 i next).
  - subst narg.
    assert (flattened : mkApps (mkApps (tFix mfix idx) (pre ++ a :: suffix)) outer =
      mkApps (tFix mfix idx) (pre ++ a :: (suffix ++ outer))).
    { rw -mkApps_app -app_assoc. reflexivity. }
    pose (flat_parent := template_head_task_transport flattened parent).
    destruct (template_partial_head_transport Γ _ _ flattened parent earlier) as [flat_earlier readback].
    apply readback.
    destruct (template_fix_argument_smaller wfΣ hInj hNorm hComparison a e eq_refl
      (Targ; (t, i)) flat_parent) as [inner smaller].
    exact (template_partial_reducing_fix_argument Γ mfix idx pre a (suffix ++ outer) fn Targ
      e t i flat_parent inner smaller
      (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier).
  - apply (IHcert (mk_app_annot na sA sB A B a :: outer) parent).
    + change (S (csize cert) < template_head_task_size parent) in bounded.
      change (csize cert < template_head_task_size parent). lia.
    + exact earlier.
  - destruct outer as [|a outer].
    + destruct (template_case_scrutinee_smaller wfΣ d e parent) as [inner smaller].
      exact (template_partial_reducing_case Γ ci p c brs T mdecl idecl d e t parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier).
    + exact (template_partial_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
  - destruct outer as [|a outer].
    + intros X typed.
      destruct (annotated_projection_inversion typed)
        as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
      destruct (template_projection_scrutinee_smaller parent) as [inner smaller].
      exact (template_partial_reducing_projection Γ p u pars s c _ scrutinee parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier X typed).
    + exact (template_partial_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
Qed.


Lemma template_partial_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
 (earlier : forall child, template_task_lt child
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}) -> template_partial_head_call_progress child) :
 template_partial_head_call_progress
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}).
Proof.
 intros T typed.
 eapply (template_partial_certified_whnf_endpoint wfΣ hInj translated Γ t normal); [|exact typed].
 intros Δ A B n m r left right lower.
 pose (guard_task := ({| type_task_left := left; type_task_right := right |} :
   template_type_task (Σ := Σ) Δ A B r)).
 apply (earlier (task_types Δ A B r guard_task)).
 left. exact lower.
Qed.

Theorem template_partial_head_body Γ t (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ t parent).
Proof.
  destruct parent as [w red stop]. unfold C.whred in red. depelim red.
  - exact (template_partial_whnf_endpoint Γ t stop earlier).
  - pose proof (step_progress := template_partial_head_step _ red1).
    cbn [template_partial_step_statement] in step_progress.
    apply (step_progress [] {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ t u w red1 red2; head_task_stop := stop |}); [|exact earlier].
    change (csize red1 < S (csize red1 + csize red2) + csize stop). lia.
Qed.


(** Head evaluation is discharged by the shared accessibility hypothesis.
    The hypothesis for each child is selected in the caller's own forest. *)
Theorem template_partial_head_body_shared Γ t (parent : template_head_task (Σ := Σ) Γ t)
 (earlier : forall child,
   template_partial_obligation_lt (partial_evaluation child)
     (partial_evaluation (task_head Γ t parent)) -> template_partial_head_call_progress child) :
 template_partial_head_call_progress (task_head Γ t parent).
Proof.
 apply template_partial_head_body. intros child lower.
 exact (earlier child (template_partial_evaluation_lower child _ lower)).
Qed.


Corollary template_partial_head_body_terminates Γ t
 (parent : template_head_task (Σ := Σ) Γ t)
 (earlier : forall child, template_task_lt child (task_head Γ t parent) ->
   template_partial_head_call_progress child) A (typed : typing Σ Γ t A) :
 template_local_run (request_whnf (trans_local Γ) (trans t))
   ↦ Some (trans parent.(head_task_end)).
Proof.
 apply template_local_graph_value.
 exact (template_partial_head_body Γ t parent earlier A typed).
Qed.

End Progress.
