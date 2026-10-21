(* Distributed under the terms of the MIT license. *)
(** Head evaluation and comparisons use one accessibility order. Comparisons
    retain their operands' independent contexts and sorts. Evaluation retains
    its reduction and stopping certificates; syntax breaks ties when a frame
    forces a subterm without decreasing certificate size. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder
 PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionRank TemplateConversionTypeOrigins
 TemplateConversionComparisonProgress.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Order.
Context {cf : checker_flags} {Σ : global_env_ext}.

Inductive template_partial_obligation :=
| partial_comparison (p : template_simulation_request (Σ := Σ))
| partial_evaluation (p : template_task (Σ := Σ))
| partial_neutral (Γ : context) (t u : term)
| partial_neutral_between (Γ Δ : context) (t u : term).

(** Neutral congruence can compare scrutinees with different inferred types.
    No common-type premise is required by the executable neutral request. *)
Definition template_partial_neutral_between_represents Γ Δ t u certificates : Prop :=
 exists n m A B s r
   (left : C.deep_neutral Σ Γ t n A s) (right : C.deep_neutral Σ Δ u m B r),
   certificates = [pack_comparison_certificate left; pack_comparison_certificate right].

Definition template_partial_neutral_represents Γ t u certificates : Prop :=
 template_partial_neutral_between_represents Γ Γ t u certificates.

Definition template_task_forest (p : template_task (Σ := Σ)) :=
 match p with
 | task_head _ _ h => [pack_comparison_certificate h.(head_task_red);
                        pack_comparison_certificate h.(head_task_stop)]
 | task_types _ _ _ _ h => [pack_comparison_certificate h.(type_task_left);
                             pack_comparison_certificate h.(type_task_right)]
 | task_values _ _ _ _ _ h => [pack_comparison_certificate h.(value_task_left);
                                pack_comparison_certificate h.(value_task_right)]
 end.

Lemma template_task_forest_size p :
 comparison_forest_size (template_task_forest p) = template_task_certificate p.
Proof.
 destruct p; cbv beta iota zeta delta [template_task_forest comparison_forest_size
   comparison_certificate_size pack_comparison_certificate template_task_certificate
   template_head_task_size template_type_task_size template_value_task_size
   head_task_red head_task_stop type_task_left type_task_right value_task_left
   value_task_right projT1 projT2]; lia.
Qed.

Definition template_partial_evidence := (list (@comparison_certificate cf Σ) * nat)%type.
Definition template_partial_evidence_lt (child parent : template_partial_evidence) :=
 comparison_forest_size child.1 < comparison_forest_size parent.1 \/
 (comparison_forest_size child.1 = comparison_forest_size parent.1 /\ child.2 < parent.2).

Lemma template_partial_evidence_well_founded : well_founded template_partial_evidence_lt.
Proof.
 assert (ranked : forall certificate syntax evidence,
   comparison_forest_size evidence.1 = certificate -> evidence.2 = syntax ->
   Acc template_partial_evidence_lt evidence).
 { intro certificate. induction certificate as [certificate before_certificate] using lt_wf_ind.
   intro syntax. induction syntax as [syntax before_syntax] using lt_wf_ind.
   intros evidence same_certificate same_syntax. constructor.
   intros child [less|[equal less]].
   - exact (before_certificate (comparison_forest_size child.1) ltac:(lia) child.2 child eq_refl eq_refl).
   - exact (before_syntax child.2 ltac:(lia) child ltac:(lia) eq_refl). }
 intro evidence. exact (ranked _ _ evidence eq_refl eq_refl).
Qed.

Definition template_partial_represents p (evidence : template_partial_evidence) : Prop :=
 match p with
 | partial_comparison q => template_simulation_represents q evidence.1 /\ evidence.2 = 0
 | partial_evaluation q => evidence = (template_task_forest q, template_task_syntax q)
 | partial_neutral Γ t u => template_partial_neutral_represents Γ t u evidence.1 /\ evidence.2 = 0
 | partial_neutral_between Γ Δ t u => template_partial_neutral_between_represents Γ Δ t u evidence.1 /\ evidence.2 = 0
 end.
Definition template_partial_obligation_lt :=
 supported_measured_request_lt template_partial_represents template_partial_evidence_lt.

Theorem template_partial_obligation_well_founded :
 well_founded template_partial_obligation_lt.
Proof.
 exact (supported_measured_request_well_founded template_partial_represents
   template_partial_evidence_lt template_partial_evidence_well_founded).
Qed.

(** The shared induction selects residual evidence separately for each call.
    In particular, a head query selected from a comparison may use the trace
    inside that comparison's certificate, rather than one fixed in advance. *)
Theorem template_partial_simulation_induction (P : template_partial_obligation -> Prop)
 (step : forall parent evidence, template_partial_represents parent evidence ->
   (forall child residual, template_partial_represents child residual ->
      template_partial_evidence_lt residual evidence -> P child) -> P parent) :
 forall parent, ∥ { evidence & template_partial_represents parent evidence } ∥ -> P parent.
Proof.
 assert (progress : forall evidence parent, template_partial_represents parent evidence -> P parent).
 { intro evidence. induction (template_partial_evidence_well_founded evidence)
     as [evidence accessible earlier].
   intros parent represented. apply (step parent evidence represented).
   intros child residual selected lower. exact (earlier residual lower child selected). }
 intros parent [[evidence represented]]. exact (progress evidence parent represented).
Qed.

Lemma template_partial_earlier_calls (P : template_partial_obligation -> Prop)
 parent evidence (represented : template_partial_represents parent evidence)
 (earlier : forall child residual, template_partial_represents child residual ->
   template_partial_evidence_lt residual evidence -> P child) :
 forall child, template_partial_obligation_lt child parent -> P child.
Proof.
 intros child [_ selected].
 destruct (selected evidence represented) as [residual [represented' lower]].
 exact (earlier child residual represented' lower).
Qed.

Lemma template_partial_problem_head (p : view_problem (Σ := Σ)) certificate
 (kind : p.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate) :
 exists head : template_head_task (Σ := Σ) p.(problem_context) p.(problem_left),
   template_head_task_size head < comparison_certificate_size certificate.
Proof.
 unfold view_problem_represents in represented. rw kind in represented.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [shape [n [normal ->]]]]].
 - destruct (template_retained_value_heads _ normal (eq_trans relevance nonproof))
     as [_ [head lower]]. exists head. exact lower.
 - destruct (template_retained_type_head _ normal) as [head lower]. exists head. exact lower.
Qed.

Lemma template_partial_left_head_select parent forest
 (represented : template_simulation_represents parent forest)
 (kind : (simulation_left parent).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop (simulation_left parent).(problem_sort) = false) :
 exists head : template_head_task (Σ := Σ) (simulation_left parent).(problem_context)
     (simulation_left parent).(problem_left),
 let child := task_head _ _ head in
 template_partial_evidence_lt (template_task_forest child, template_task_syntax child) (forest, 0).
Proof.
 destruct represented as [left [right [-> [hl hr]]]].
 destruct (template_partial_problem_head (simulation_left parent) left kind nonproof hl)
   as [head lower]. exists head. left. cbn [fst]. rw template_task_forest_size.
 change (template_head_task_size head <
   comparison_certificate_size left + (comparison_certificate_size right + 0)). lia.
Qed.

Lemma template_partial_right_head_select parent forest
 (represented : template_simulation_represents parent forest)
 (kind : (simulation_right parent).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop (simulation_right parent).(problem_sort) = false) :
 exists head : template_head_task (Σ := Σ) (simulation_right parent).(problem_context)
     (simulation_right parent).(problem_left),
 let child := task_head _ _ head in
 template_partial_evidence_lt (template_task_forest child, template_task_syntax child) (forest, 0).
Proof.
 destruct represented as [left [right [-> [hl hr]]]].
 destruct (template_partial_problem_head (simulation_right parent) right kind nonproof hr)
   as [head lower]. exists head. left. cbn [fst]. rw template_task_forest_size.
 change (template_head_task_size head <
   comparison_certificate_size left + (comparison_certificate_size right + 0)). lia.
Qed.

Lemma template_partial_evaluation_lower child parent : template_task_lt child parent ->
 template_partial_obligation_lt (partial_evaluation child) (partial_evaluation parent).
Proof.
 intro lower. split.
 - exact (sq (existT _ (template_task_forest parent, template_task_syntax parent) eq_refl)).
 - intros evidence ->. exists (template_task_forest child, template_task_syntax child).
   split; [reflexivity|]. unfold template_partial_evidence_lt. cbn.
   rw !template_task_forest_size. exact lower.
Qed.

Lemma template_partial_comparison_lower child parent : template_simulation_lt child parent ->
 template_partial_obligation_lt (partial_comparison child) (partial_comparison parent).
Proof.
 intros [supported selected]. split.
 - destruct supported as [[forest represented]].
   exact (sq (existT _ (forest, 0) (conj represented eq_refl))).
 - intros [forest syntax] represented.
   change (template_simulation_represents parent forest /\ syntax = 0) in represented.
   destruct represented as [represented ->].
   destruct (selected forest represented) as [residual [represented' lower]].
   exists (residual, 0). split; [exact (conj represented' eq_refl)|].
   left. exact lower.
Qed.

Lemma template_partial_neutral_projection_lower Γ p u pars s c q v args r d
 (supported : ∥ {certificates & template_partial_neutral_represents Γ
   (tProj p u pars s c) (tProj q v args r d) certificates} ∥) :
 template_partial_obligation_lt (partial_neutral Γ c d)
   (partial_neutral Γ (tProj p u pars s c) (tProj q v args r d)).
Proof.
 split.
 - destruct supported as [[certificates represented]].
   exact (sq (existT _ (certificates, 0) (conj represented eq_refl))).
 - intros [certificates syntax] represented.
   change (template_partial_neutral_represents Γ (tProj p u pars s c)
     (tProj q v args r d) certificates /\ syntax = 0) in represented.
   destruct represented as [represented ->].
   destruct represented as [n [m [A [B [sc [sd [left [right ->]]]]]]]].
   destruct (template_retained_projection _ left p u pars s c eq_refl)
     as [nc [Tc [src [left_child smaller_left]]]].
   destruct (template_retained_projection _ right q v args r d eq_refl)
     as [nd [Td [srd [right_child smaller_right]]]].
   exists ([pack_comparison_certificate left_child; pack_comparison_certificate right_child], 0).
   split.
   + split; [|reflexivity]. exists nc, nd, Tc, Td, src, srd, left_child, right_child.
     reflexivity.
   + left. change (certified_derivation_size _ left_child +
       (certified_derivation_size _ right_child + 0) <
       certified_derivation_size _ left + (certified_derivation_size _ right + 0)). lia.
Qed.
Lemma template_partial_neutral_between_projection_lower Γ Δ p u pars s c q v args r d
 (supported : ∥ {certificates & template_partial_neutral_between_represents Γ Δ
   (tProj p u pars s c) (tProj q v args r d) certificates} ∥) :
 template_partial_obligation_lt (partial_neutral_between Γ Δ c d)
   (partial_neutral_between Γ Δ (tProj p u pars s c) (tProj q v args r d)).
Proof.
 split.
 - destruct supported as [[certificates represented]].
   exact (sq (existT _ (certificates, 0) (conj represented eq_refl))).
 - intros [certificates syntax] represented.
   change (template_partial_neutral_between_represents Γ Δ (tProj p u pars s c)
     (tProj q v args r d) certificates /\ syntax = 0) in represented.
   destruct represented as [represented ->].
   destruct represented as [n [m [A [B [sc [sd [left [right ->]]]]]]]].
   destruct (template_retained_projection _ left p u pars s c eq_refl)
     as [nc [Tc [src [left_child smaller_left]]]].
   destruct (template_retained_projection _ right q v args r d eq_refl)
     as [nd [Td [srd [right_child smaller_right]]]].
   exists ([pack_comparison_certificate left_child; pack_comparison_certificate right_child], 0).
   split.
   + split; [|reflexivity]. exists nc, nd, Tc, Td, src, srd, left_child, right_child.
     reflexivity.
   + left. change (certified_derivation_size _ left_child +
       (certified_derivation_size _ right_child + 0) <
       certified_derivation_size _ left + (certified_derivation_size _ right + 0)). lia.
Qed.
End Order.

Section Guards.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A guard compares two independently sorted types. The common context does
    not require their sorts to agree before the comparison has accepted. *)
Definition template_partial_guard_origin Γ A B s r
 (left : ∥ typing Σ Γ A (tSort s) ∥) (right : ∥ typing Σ Γ B (tSort r) ∥) :
 template_type_origin (Σ := Σ).
Proof.
 refine {| types_left := template_type_self wfΣ Γ A s left;
   types_right := template_type_self wfΣ Γ B r right;
   types_left_sort := s; types_right_sort := r;
   types_left_kind := eq_refl; types_right_kind := eq_refl;
   types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := _ |}.
 destruct left as [typed]. exact (sq (cumul_ctx_pb_refl (typing_wf_local typed))).
Defined.

Lemma template_partial_guard_represents Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 template_simulation_represents
   (simulation_types (template_partial_guard_origin Γ A B s r
     (sq (C.deep_type_has_type Σ Γ A n s left)) (sq (C.deep_type_has_type Σ Γ B m r right))))
   [pack_comparison_certificate left; pack_comparison_certificate right].
Proof.
 exists (pack_comparison_certificate left), (pack_comparison_certificate right).
 split; [reflexivity|]. split.
 - right. exists s. split; [reflexivity|]. exists n, left. reflexivity.
 - right. exists r. split; [reflexivity|]. exists m, right. reflexivity.
Qed.

Lemma template_partial_guard_lower Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r)
 (parent : template_task (Σ := Σ))
 (lower : certified_derivation_size _ left + certified_derivation_size _ right <
   template_task_certificate parent) :
 template_partial_obligation_lt
   (partial_comparison (simulation_types (template_partial_guard_origin Γ A B s r
     (sq (C.deep_type_has_type Σ Γ A n s left)) (sq (C.deep_type_has_type Σ Γ B m r right)))))
   (partial_evaluation parent).
Proof.
 split.
 - exact (sq (existT _ (template_task_forest parent, template_task_syntax parent) eq_refl)).
 - intros evidence ->.
   exists ([pack_comparison_certificate left; pack_comparison_certificate right], 0).
   split.
   + split; [apply template_partial_guard_represents|reflexivity].
   + left. cbn [fst]. rw template_task_forest_size.
     change (certified_derivation_size _ left +
       (certified_derivation_size _ right + 0) < template_task_certificate parent). lia.
Qed.

(** Both outcomes of singleton reduction call the comparison part of this
    same order. Its operands are selected from the retained step or stop. *)
Lemma template_partial_step_guard_lower Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) w (rest : C.whred Σ Γ (C.ic_reduct d) w)
 (stop : C.whnf Σ Γ w) :
 template_partial_obligation_lt
   (partial_comparison (simulation_types (template_partial_guard_origin
     (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort) d.(C.ic_sort)
     (sq (C.deep_type_has_type Σ _ _ _ _ left)) (sq (C.deep_type_has_type Σ _ _ _ _ right)))))
   (partial_evaluation (task_head Γ (tCase ci p c brs)
     {| head_task_end := w; head_task_red := C.dn_red_step Σ Γ _ _ w
       (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest; head_task_stop := stop |})).
Proof.
 apply template_partial_guard_lower.
 change (certified_derivation_size _ left + certified_derivation_size _ right <
   S (S (certified_derivation_size _ left + certified_derivation_size _ right) +
     certified_derivation_size _ rest) + certified_derivation_size _ stop). lia.
Qed.

Lemma template_partial_stuck_guard_lower Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
 (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs)) :
 template_partial_obligation_lt
   (partial_comparison (simulation_types (template_partial_guard_origin
     (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort) d.(C.ic_sort)
     (sq (C.deep_type_has_type Σ _ _ _ _ left)) (sq (C.deep_type_has_type Σ _ _ _ _ right)))))
   (partial_evaluation (task_head Γ (tCase ci p c brs)
     {| head_task_end := tCase ci p c brs; head_task_red := red;
        head_task_stop := C.dn_whnf_ne Σ Γ _
          (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) |})).
Proof.
 apply template_partial_guard_lower.
 change (certified_derivation_size _ left + certified_derivation_size _ right <
   certified_derivation_size _ red +
     S (S (certified_derivation_size _ left + certified_derivation_size _ right))). lia.
Qed.
End Guards.
