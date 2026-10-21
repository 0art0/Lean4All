(* Distributed under the terms of the MIT license. *)
(** The partial checker's order, graph, simulation and progress.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionPartialOrder] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require PCUICCertifiedComparisonOrder PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionHeadRanks TemplateConversionOrigins TemplateConversionComparisonRanks.
From Stdlib Require ssreflect Lia.
Module TemplateConversionPartialOrder.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Head evaluation and comparisons use one accessibility order. Comparisons
    retain their operands' independent contexts and sorts. Evaluation retains
    its reduction and stopping certificates; syntax breaks ties when a frame
    forces a subterm without decreasing certificate size. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
Import PCUICNormalCertificate PCUICNormalSound.
Import PCUICContextConversionTyp.
Import PCUICCertifiedComparisonOrder PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionComparisonRanks.TemplateConversionComparisonProgress.
Import ssreflect Lia.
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
End TemplateConversionPartialOrder.

(** * [TemplateConversionPartialGraph] *)
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial PartialFixpointGraph TemplateConversionVerdicts.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Partial Require Partial PFix.
From Equations Require Equations.
Module TemplateConversionPartialGraph.
Arguments existT {A P}.
(** Compositional execution rules for the direct partial Template checker. *)
Import TemplateConversion TemplateConversionPartial PartialFixpointGraph TemplateConversionVerdicts.TemplateConversionLocalModel.
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import Partial PFix.
Import Equations.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Graph.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).

Lemma template_generic_call q result :
 template_local_call q result -> exec (o_rec q o_ret) result.
Proof. intro called. eapply template_local_rec; [exact called|template_local_constructor]. Qed.

Lemma template_generic_call_inv q result :
 exec (o_rec q o_ret) result -> template_local_call q result.
Proof.
 intro execution.
 destruct (template_local_rec_inv q o_ret result execution) as [value [called returned]].
 apply (template_local_ret_inv) in returned. subst result. exact called.
Qed.

Lemma template_generic_head Γ t result :
 template_local_call (request_whnf Γ t) result ->
 exec (TemplatePartial.call_whnf Γ t) result.
Proof. exact (template_generic_call (request_whnf Γ t) result). Qed.

Lemma template_generic_head_inv Γ t result :
 exec (TemplatePartial.call_whnf Γ t) result -> template_local_call (request_whnf Γ t) result.
Proof. exact (template_generic_call_inv (request_whnf Γ t) result). Qed.

Lemma template_generic_infer Γ t result :
 template_local_call (request_infer Γ t) result -> exec (TemplatePartial.infer Γ t) result.
Proof. exact (template_generic_call (request_infer Γ t) result). Qed.

Lemma template_generic_sort Γ t result :
 template_local_call (request_sort Γ t) result -> exec (TemplatePartial.sort_of Γ t) result.
Proof. exact (template_generic_call (request_sort Γ t) result). Qed.

Lemma template_generic_compare Γ A s t u result :
 template_local_call (request_compare Γ A s t u) result -> exec (TemplatePartial.compare Γ A s t u) result.
Proof. exact (template_generic_call (request_compare Γ A s t u) result). Qed.

Lemma template_generic_neutral Γ t u result :
 template_local_call (request_neutral Γ t u) result -> exec (TemplatePartial.neutral Γ t u) result.
Proof. exact (template_generic_call (request_neutral Γ t u) result). Qed.

Lemma template_generic_step_execution q result (local : template_local_request q = true) :
 template_local_call q result <-> exec (TemplatePartial.step Σ universes q) result.
Proof. apply template_local_step. exact local. Qed.

Lemma template_generic_bind {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) x result :
 exec tree (Some x) -> exec (k x) result ->
 exec (TemplatePartial.action_bind tree k) result.
Proof.
 intros first last. unfold TemplatePartial.action_bind.
 eapply template_local_bind; [exact first|exact last].
Qed.

Lemma template_generic_bind_none {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) :
 exec tree None -> exec (TemplatePartial.action_bind tree k) None.
Proof.
 intro first. unfold TemplatePartial.action_bind.
 eapply template_local_bind; [exact first|template_local_constructor].
Qed.

Lemma template_generic_bind_inv {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) result :
 exec (TemplatePartial.action_bind tree k) result ->
 (exec tree None /\ result = None) \/
 exists x, exec tree (Some x) /\ exec (k x) result.
Proof.
 intro execution.
 destruct (template_local_bind_inv tree _ result execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|].
   symmetry. exact (template_local_ret_inv None result last).
Qed.

Lemma template_generic_and_true first next result :
 exec first (Some true) -> exec (next tt) result ->
 exec (TemplatePartial.action_and first next) result.
Proof.
 intros accepted rest. unfold TemplatePartial.action_and.
 eapply template_generic_bind; [exact accepted|exact rest].
Qed.

Lemma template_generic_and_false first next :
 exec first (Some false) -> exec (TemplatePartial.action_and first next) (Some false).
Proof.
 intro rejected. unfold TemplatePartial.action_and.
 eapply template_generic_bind; [exact rejected|template_local_constructor].
Qed.

Lemma template_generic_and_none first next :
 exec first None -> exec (TemplatePartial.action_and first next) None.
Proof. intro failed. apply template_generic_bind_none. exact failed. Qed.

Lemma template_generic_list_accepts {X} (compare : X -> X -> TemplatePartial.action bool) xs ys :
 Forall2 (fun x y => exec (compare x y) (Some true)) xs ys ->
 exec (TemplatePartial.p_compare_list compare xs ys) (Some true).
Proof.
 intro comparisons. induction comparisons; cbn [TemplatePartial.p_compare_list].
 - template_local_constructor.
 - apply template_generic_and_true; assumption.
Qed.

Lemma template_generic_list_progress {X} (compare : X -> X -> TemplatePartial.action bool) xs ys :
 Forall2 (fun x y => exists answer, exec (compare x y) (Some answer)) xs ys ->
 exists answer, exec (TemplatePartial.p_compare_list compare xs ys) (Some answer).
Proof.
 intro comparisons. induction comparisons as [|x y xs ys [answer first] rest ih].
 - exists true. template_local_constructor.
 - cbn [TemplatePartial.p_compare_list]. destruct answer.
   + destruct ih as [last complete]. exists last.
     apply template_generic_and_true; assumption.
   + exists false. apply template_generic_and_false. exact first.
Qed.

Lemma template_generic_whnf_cast Γ t kind A result :
 template_local_call (request_whnf Γ t) result ->
 template_local_call (request_whnf Γ (Ast.tCast t kind A)) result.
Proof.
 intro child. template_local_execution.
 change (exec (TemplatePartial.call_whnf Γ t) result).
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_let Γ na value A t result :
 template_local_call (request_whnf Γ (Ast.subst0 [value] t)) result ->
 template_local_call (request_whnf Γ (Ast.tLetIn na value A t)) result.
Proof.
 intro child. template_local_execution.
 change (exec (TemplatePartial.call_whnf Γ (Ast.subst0 [value] t)) result).
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_application Γ f args head prefix h result :
 template_local_call (request_whnf Γ f) (Some h) ->
 AstUtils.decompose_app h = (head, prefix) ->
 exec (TemplatePartial.p_application_step Γ head (prefix ++ args)) result ->
 template_local_call (request_whnf Γ (Ast.tApp f args)) result.
Proof.
 intros exposed decomposed continued. template_local_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tApp f args)) result).
 cbn [TemplatePartial.whnf_step].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 rw decomposed. exact continued.
Qed.

Lemma template_generic_whnf_projection Γ pr c c' result :
 template_local_call (request_whnf Γ c) (Some c') ->
 exec (TemplatePartial.p_projection_step Γ pr c') result ->
 template_local_call (request_whnf Γ (Ast.tProj pr c)) result.
Proof.
 intros exposed continued. template_local_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj pr c)) result).
 cbn [TemplatePartial.whnf_step].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|exact continued].
Qed.

Lemma template_generic_application_beta Γ na A t a args result :
 template_local_call (request_whnf Γ (Ast.mkApps (Ast.subst0 [a] t) args)) result ->
 exec (TemplatePartial.p_application_step Γ (Ast.tLambda na A t) (a :: args)) result.
Proof. apply template_generic_head. Qed.

Lemma template_generic_projection_constructor Γ pr ind k inst args c result :
 eqb ind pr.(proj_ind) = true ->
 nth_error args (pr.(proj_npars) + pr.(proj_arg)) = Some c ->
 template_local_call (request_whnf Γ c) result ->
 exec (TemplatePartial.p_projection_step Γ pr (Ast.mkApps (Ast.tConstruct ind k inst) args)) result.
Proof.
 intros same field child. unfold TemplatePartial.p_projection_step.
 rw decompose_app_mkApps //= same field.
 apply template_generic_head. exact child.
Qed.
End Graph.

(** The original checker instantiates the same local execution rules. *)
Section Graph.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_partial_call q result :
 graph body q result -> exec (o_rec q o_ret) result.
Proof. intros; eapply (template_generic_call Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_call_inv q result :
 exec (o_rec q o_ret) result -> graph body q result.
Proof. intros; eapply (template_generic_call_inv Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_head Γ t result :
 graph body (request_whnf Γ t) result ->
 exec (TemplatePartial.call_whnf Γ t) result.
Proof. intros; eapply (template_generic_head Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_head_inv Γ t result :
 exec (TemplatePartial.call_whnf Γ t) result -> graph body (request_whnf Γ t) result.
Proof. intros; eapply (template_generic_head_inv Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_infer Γ t result :
 graph body (request_infer Γ t) result -> exec (TemplatePartial.infer Γ t) result.
Proof. intros; eapply (template_generic_infer Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_sort Γ t result :
 graph body (request_sort Γ t) result -> exec (TemplatePartial.sort_of Γ t) result.
Proof. intros; eapply (template_generic_sort Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_compare Γ A s t u result :
 graph body (request_compare Γ A s t u) result -> exec (TemplatePartial.compare Γ A s t u) result.
Proof. intros; eapply (template_generic_compare Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_neutral Γ t u result :
 graph body (request_neutral Γ t u) result -> exec (TemplatePartial.neutral Γ t u) result.
Proof. intros; eapply (template_generic_neutral Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_step_execution q result :
 graph body q result <-> exec (body q) result.
Proof. split; [apply orec_graph_returns|apply orec_returns_graph]. Qed.

Lemma template_partial_bind {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) x result :
 exec tree (Some x) -> exec (k x) result ->
 exec (TemplatePartial.action_bind tree k) result.
Proof. intros; eapply (template_generic_bind Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_bind_none {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) :
 exec tree None -> exec (TemplatePartial.action_bind tree k) None.
Proof. intros; eapply (template_generic_bind_none Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_bind_inv {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) result :
 exec (TemplatePartial.action_bind tree k) result ->
 (exec tree None /\ result = None) \/
 exists x, exec tree (Some x) /\ exec (k x) result.
Proof. intros; eapply (template_generic_bind_inv Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_and_true first next result :
 exec first (Some true) -> exec (next tt) result ->
 exec (TemplatePartial.action_and first next) result.
Proof. intros; eapply (template_generic_and_true Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_and_false first next :
 exec first (Some false) -> exec (TemplatePartial.action_and first next) (Some false).
Proof. intros; eapply (template_generic_and_false Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_and_none first next :
 exec first None -> exec (TemplatePartial.action_and first next) None.
Proof. intros; eapply (template_generic_and_none Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_list_accepts {X} (compare : X -> X -> TemplatePartial.action bool) xs ys :
 Forall2 (fun x y => exec (compare x y) (Some true)) xs ys ->
 exec (TemplatePartial.p_compare_list compare xs ys) (Some true).
Proof. intros; eapply (template_generic_list_accepts Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_list_progress {X} (compare : X -> X -> TemplatePartial.action bool) xs ys :
 Forall2 (fun x y => exists answer, exec (compare x y) (Some answer)) xs ys ->
 exists answer, exec (TemplatePartial.p_compare_list compare xs ys) (Some answer).
Proof. intros; eapply (template_generic_list_progress Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_cast Γ t kind A result :
 graph body (request_whnf Γ t) result ->
 graph body (request_whnf Γ (Ast.tCast t kind A)) result.
Proof. intros; eapply (template_generic_whnf_cast Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_let Γ na value A t result :
 graph body (request_whnf Γ (Ast.subst0 [value] t)) result ->
 graph body (request_whnf Γ (Ast.tLetIn na value A t)) result.
Proof. intros; eapply (template_generic_whnf_let Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_application Γ f args head prefix h result :
 graph body (request_whnf Γ f) (Some h) ->
 AstUtils.decompose_app h = (head, prefix) ->
 exec (TemplatePartial.p_application_step Γ head (prefix ++ args)) result ->
 graph body (request_whnf Γ (Ast.tApp f args)) result.
Proof. intros; eapply (template_generic_whnf_application Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_projection Γ pr c c' result :
 graph body (request_whnf Γ c) (Some c') ->
 exec (TemplatePartial.p_projection_step Γ pr c') result ->
 graph body (request_whnf Γ (Ast.tProj pr c)) result.
Proof. intros; eapply (template_generic_whnf_projection Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_beta Γ na A t a args result :
 graph body (request_whnf Γ (Ast.mkApps (Ast.subst0 [a] t) args)) result ->
 exec (TemplatePartial.p_application_step Γ (Ast.tLambda na A t) (a :: args)) result.
Proof. intros; eapply (template_generic_application_beta Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_projection_constructor Γ pr ind k inst args c result :
 eqb ind pr.(proj_ind) = true ->
 nth_error args (pr.(proj_npars) + pr.(proj_arg)) = Some c ->
 graph body (request_whnf Γ c) result ->
 exec (TemplatePartial.p_projection_step Γ pr (Ast.mkApps (Ast.tConstruct ind k inst) args)) result.
Proof. intros; eapply (template_generic_projection_constructor Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.
End Graph.
End TemplateConversionPartialGraph.

(** * [TemplateConversionPartialInference] *)
Module TemplateConversionPartialInference.
Arguments existT {A P}.
(** Type reading over flattened applications. Successful prefixes retain
    their actual intermediate type, and concatenate without shared fuel. *)
Import TemplateConversion TemplateConversionPartial PartialFixpointGraph TemplateConversionPartialGraph
  TemplateConversionVerdicts.TemplateConversionLocalModel.
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import Partial PFix.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module T := Ast.
Module E := Ast.Env.

Section Inference.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).
Local Abbreviation apply_type := (TemplatePartial.p_apply_type TemplatePartial.call_whnf).

Lemma template_generic_apply_type_nil Γ A : exec (apply_type Γ A []) (Some A).
Proof. template_local_constructor. Qed.

Lemma template_generic_apply_type_cons Γ A na dom cod arg args (result : option T.term) :
 template_local_call (request_whnf Γ A) (Some (T.tProd na dom cod)) ->
 exec (apply_type Γ (T.subst0 [arg] cod) args) result ->
 exec (apply_type Γ A (arg :: args)) result.
Proof.
 intros exposed rest. cbn [TemplatePartial.p_apply_type].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|exact rest].
Qed.

Lemma template_generic_apply_type_append Γ A args rest U V :
 exec (apply_type Γ A args) (Some U) ->
 exec (apply_type Γ U rest) (Some V) ->
 exec (apply_type Γ A (args ++ rest)) (Some V).
Proof.
 induction args as [|arg args ih] in A, U |- *; intros prefix suffix.
 - apply (template_local_ret_inv) in prefix. injection prefix as ->. exact suffix.
 - cbn [TemplatePartial.p_apply_type] in prefix |- *.
   destruct (template_generic_bind_inv Σ universes _ _ _ prefix)
     as [[failed impossible]|[head [exposed tail]]]; [discriminate impossible|].
   destruct head; try (apply (template_local_ret_inv) in tail; discriminate tail).
   eapply template_generic_bind; [exact exposed|].
   eapply ih; eassumption.
Qed.

Lemma template_generic_apply_type_append_inv Γ A args rest V :
 exec (apply_type Γ A (args ++ rest)) (Some V) ->
 exists U, exec (apply_type Γ A args) (Some U) /\ exec (apply_type Γ U rest) (Some V).
Proof.
 induction args as [|arg args ih] in A |- *; intro execution.
 - exists A. split; [template_local_constructor|exact execution].
 - cbn [TemplatePartial.p_apply_type] in execution.
   destruct (template_generic_bind_inv Σ universes _ _ _ execution)
     as [[failed impossible]|[head [exposed tail]]]; [discriminate impossible|].
   destruct head; try (apply (template_local_ret_inv) in tail; discriminate tail).
   destruct (ih _ tail) as [U [first last]]. exists U. split; [|exact last].
   cbn [TemplatePartial.p_apply_type]. eapply template_generic_bind; eassumption.
Qed.

Lemma template_generic_infer_application Γ f args A (result : option T.term) :
 template_local_call (request_infer Γ f) (Some A) ->
 exec (apply_type Γ A args) result ->
 template_local_call (request_infer Γ (T.tApp f args)) result.
Proof.
 intros inferred applied.
 apply (template_local_returns_graph (request_infer Γ (T.tApp f args)) eq_refl).
 change (exec (TemplatePartial.p_infer_step Σ TemplatePartial.call_whnf TemplatePartial.sort_of
   TemplatePartial.infer Γ (T.tApp f args)) result).
 cbn [TemplatePartial.p_infer_step].
 eapply template_generic_bind; [apply template_generic_infer; exact inferred|exact applied].
Qed.

Lemma template_generic_infer_application_inv Γ f args T :
 template_local_call (request_infer Γ (Ast.tApp f args)) (Some T) ->
 exists A, template_local_call (request_infer Γ f) (Some A) /\ exec (apply_type Γ A args) (Some T).
Proof.
 intro execution. template_local_unfold execution.
 change (exec (TemplatePartial.p_infer_step Σ TemplatePartial.call_whnf TemplatePartial.sort_of
   TemplatePartial.infer Γ (Ast.tApp f args)) (Some T)) in execution.
 cbn [TemplatePartial.p_infer_step] in execution.
 destruct (template_generic_bind_inv Σ universes _ _ _ execution)
   as [[failed impossible]|[A [inferred rest]]]; [discriminate impossible|].
 exists A. split; [|exact rest].
 exact (template_generic_call_inv Σ universes (request_infer Γ f) _ inferred).
Qed.

(** The input may already be an application. In that case its stored spine
    is extended, while the reader reuses the inferred incoming head type. *)
Lemma template_generic_infer_mkApp Γ f arg A na dom cod :
 template_local_call (request_infer Γ f) (Some A) ->
 template_local_call (request_whnf Γ A) (Some (T.tProd na dom cod)) ->
 template_local_call (request_infer Γ (T.mkApps f [arg])) (Some (T.subst0 [arg] cod)).
Proof.
 intros inferred exposed.
 assert (last : exec (apply_type Γ A [arg]) (Some (T.subst0 [arg] cod))).
 { apply template_generic_apply_type_cons with (na := na) (dom := dom) (cod := cod); [exact exposed|template_local_constructor]. }
 destruct f; try solve [eapply template_generic_infer_application; eassumption].
 destruct (template_generic_infer_application_inv _ _ _ _ inferred) as [initial [head prefix]].
 eapply template_generic_infer_application; [exact head|].
 eapply template_generic_apply_type_append; [exact prefix|exact last].
Qed.

(** Flattening a pending spine preserves its principal intermediate type. *)
Lemma template_generic_infer_mkApps Γ f args A R :
 template_local_call (request_infer Γ f) (Some A) ->
 exec (apply_type Γ A args) (Some R) ->
 template_local_call (request_infer Γ (T.mkApps f args)) (Some R).
Proof.
 intros inferred applied. destruct args as [|arg args].
 - apply (template_local_ret_inv) in applied. injection applied as <-.
   now rw AstUtils.mkApps_nil.
 - destruct f; try solve [eapply template_generic_infer_application; eassumption].
   destruct (template_generic_infer_application_inv _ _ _ _ inferred)
     as [initial [head prefix]].
   eapply template_generic_infer_application; [exact head|].
   eapply template_generic_apply_type_append; [exact prefix|exact applied].
Qed.
End Inference.

(** Specialization to the original evaluator. *)
Section Inference.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).
Local Abbreviation apply_type := (TemplatePartial.p_apply_type TemplatePartial.call_whnf).

Lemma template_partial_apply_type_nil Γ A : exec (apply_type Γ A []) (Some A).
Proof. intros; eapply (template_generic_apply_type_nil Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_apply_type_cons Γ A na dom cod arg args (result : option T.term) :
 graph body (request_whnf Γ A) (Some (T.tProd na dom cod)) ->
 exec (apply_type Γ (T.subst0 [arg] cod) args) result ->
 exec (apply_type Γ A (arg :: args)) result.
Proof. intros; eapply (template_generic_apply_type_cons Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_apply_type_append Γ A args rest U V :
 exec (apply_type Γ A args) (Some U) ->
 exec (apply_type Γ U rest) (Some V) ->
 exec (apply_type Γ A (args ++ rest)) (Some V).
Proof. intros; eapply (template_generic_apply_type_append Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_apply_type_append_inv Γ A args rest V :
 exec (apply_type Γ A (args ++ rest)) (Some V) ->
 exists U, exec (apply_type Γ A args) (Some U) /\ exec (apply_type Γ U rest) (Some V).
Proof. intros; eapply (template_generic_apply_type_append_inv Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_infer_application Γ f args A (result : option T.term) :
 graph body (request_infer Γ f) (Some A) ->
 exec (apply_type Γ A args) result ->
 graph body (request_infer Γ (T.tApp f args)) result.
Proof. intros; eapply (template_generic_infer_application Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_infer_application_inv Γ f args T :
 graph body (request_infer Γ (Ast.tApp f args)) (Some T) ->
 exists A, graph body (request_infer Γ f) (Some A) /\ exec (apply_type Γ A args) (Some T).
Proof. intros; eapply (template_generic_infer_application_inv Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

(** The input may already be an application. In that case its stored spine
    is extended, while the reader reuses the inferred incoming head type. *)
Lemma template_partial_infer_mkApp Γ f arg A na dom cod :
 graph body (request_infer Γ f) (Some A) ->
 graph body (request_whnf Γ A) (Some (T.tProd na dom cod)) ->
 graph body (request_infer Γ (T.mkApps f [arg])) (Some (T.subst0 [arg] cod)).
Proof. intros; eapply (template_generic_infer_mkApp Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

(** Flattening a pending spine preserves its principal intermediate type. *)
Lemma template_partial_infer_mkApps Γ f args A R :
 graph body (request_infer Γ f) (Some A) ->
 exec (apply_type Γ A args) (Some R) ->
 graph body (request_infer Γ (T.mkApps f args)) (Some R).
Proof. intros; eapply (template_generic_infer_mkApps Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.
End Inference.
End TemplateConversionPartialInference.

(** * [TemplateConversionPartialReduction] *)
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
Module TemplateConversionPartialReduction.
Arguments existT {A P}.
(** Operational graph rules for weak-head reduction. A rule carries only
    the recursive executions it actually uses; rejected guards and blocked
    eliminations require no execution of their continuations. *)
Import TemplateConversion TemplateConversionPartial TemplateSyntaxEquality PartialFixpointGraph TemplateConversionPartialGraph.
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.
Local Ltac partial_execution := template_local_execution.

Section Reduction.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).

Lemma template_generic_whnf_leaf Γ t :
 (match t with
  | T.tRel _ | T.tConst _ _ | T.tApp _ _ | T.tCase _ _ _ _ | T.tProj _ _
  | T.tLetIn _ _ _ _ | T.tCast _ _ _ => False
  | _ => True end) ->
 template_local_call (request_whnf Γ t) (Some t).
Proof.
 intro leaf. partial_execution.
 destruct t; try contradiction; template_local_constructor.
Qed.

Lemma template_generic_whnf_atomic_spine Γ head args :
 (match head with T.tInd _ _ | T.tConstruct _ _ _ | T.tCoFix _ _ => True | _ => False end) ->
 template_local_call (request_whnf Γ (T.mkApps head args)) (Some (T.mkApps head args)).
Proof.
 intro atom. destruct head; try contradiction; destruct args as [|arg args];
   try (apply template_generic_whnf_leaf; exact I).
 all: partial_execution; cbn [TemplatePartial.step TemplatePartial.whnf_step T.mkApps].
 all: eapply template_generic_bind;
   [apply template_generic_head, template_generic_whnf_leaf; exact I|template_local_constructor].
Qed.

Lemma template_generic_whnf_assumption Γ k d :
 nth_error Γ k = Some d -> d.(B.decl_body) = None ->
 template_local_call (request_whnf Γ (T.tRel k)) (Some (T.tRel k)).
Proof.
 intros selected assumption. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tRel k)) (Some (T.tRel k))).
 cbn [TemplatePartial.whnf_step]. rw selected assumption. template_local_constructor.
Qed.

Lemma template_generic_whnf_definition Γ k d value (result : option T.term) :
 nth_error Γ k = Some d -> d.(B.decl_body) = Some value ->
 template_local_call (request_whnf Γ (T.lift (S k) 0 value)) result ->
 template_local_call (request_whnf Γ (T.tRel k)) result.
Proof.
 intros selected defined child. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tRel k)) result).
 cbn [TemplatePartial.whnf_step]. rw selected defined.
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_constant Γ kn inst cb value (result : option T.term) :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = Some value ->
 template_local_call (request_whnf Γ (subst_instance inst value)) result ->
 template_local_call (request_whnf Γ (T.tConst kn inst)) result.
Proof.
 intros declared defined child. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tConst kn inst)) result).
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared defined. apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_axiom Γ kn inst cb :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = None ->
 template_local_call (request_whnf Γ (T.tConst kn inst)) (Some (T.tConst kn inst)).
Proof.
 intros declared axiom. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tConst kn inst)) (Some (T.tConst kn inst))).
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared axiom. template_local_constructor.
Qed.

Lemma template_generic_application_blocked Γ f args :
 (match f,args with
  | T.tLambda _ _ _,_ :: _ | T.tFix _ _,_ => False
  | _,_ => True end) ->
 exec (TemplatePartial.p_application_step Γ f args) (Some (T.mkApps f args)).
Proof.
 intro blocked. destruct f; try contradiction; try template_local_constructor.
 destruct args; [template_local_constructor|contradiction].
Qed.

Lemma template_generic_application_fix_irrelevant Γ ds idx args rarg value arg :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg ->
 template_fix_relevance ds idx = Some Irrelevant ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof.
 intros unfolded selected relevance.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded selected relevance. template_local_constructor.
Qed.

Lemma template_generic_application_fix_short Γ ds idx args rarg value :
 template_unfold false ds idx = Some (rarg,value) -> nth_error args rarg = None ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof.
 intros unfolded short.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded short. template_local_constructor.
Qed.

Lemma template_generic_application_fix Γ ds idx args rarg value arg arg' ind k inst fields (result : option T.term) :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg -> template_fix_relevance ds idx = Some Relevant ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 AstUtils.decompose_app arg' = (T.tConstruct ind k inst,fields) ->
 template_local_call (request_whnf Γ
   (T.mkApps value (firstn rarg args ++ arg' :: skipn (S rarg) args))) result ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args) result.
Proof.
 intros unfolded selected relevance argument constructor child.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded selected relevance.
 eapply template_generic_bind; [apply template_generic_head; exact argument|].
 rw constructor. apply template_generic_head. exact child.
Qed.

Lemma template_generic_application_fix_stuck Γ ds idx args rarg value arg arg' head fields :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg -> template_fix_relevance ds idx = Some Relevant ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 AstUtils.decompose_app arg' = (head,fields) ->
 (match head with T.tConstruct _ _ _ => False | _ => True end) ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) (firstn rarg args ++ arg' :: skipn (S rarg) args))).
Proof.
 intros unfolded selected relevance argument decomposed stuck.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded selected relevance.
 eapply template_generic_bind; [apply template_generic_head; exact argument|].
 rw decomposed. destruct head; try contradiction; template_local_constructor.
Qed.

Lemma template_generic_projection_cofix Γ pr ds idx args rarg value (result : option T.term) :
 template_unfold true ds idx = Some (rarg,value) ->
 template_local_call (request_whnf Γ (T.tProj pr (T.mkApps value args))) result ->
 exec (TemplatePartial.p_projection_step Γ pr (T.mkApps (T.tCoFix ds idx) args)) result.
Proof.
 intros unfolded child. unfold TemplatePartial.p_projection_step.
 rw decompose_app_mkApps //=.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded. apply template_generic_head. exact child.
Qed.

Lemma template_generic_projection_stuck Γ pr c head args :
 AstUtils.decompose_app c = (head,args) ->
 (match head with T.tConstruct _ _ _ | T.tCoFix _ _ => False | _ => True end) ->
 exec (TemplatePartial.p_projection_step Γ pr c) (Some (T.tProj pr c)).
Proof.
 intros decomposed stuck. unfold TemplatePartial.p_projection_step. rw decomposed.
 destruct head; try contradiction; template_local_constructor.
Qed.
Local Abbreviation case_step :=
 (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare).

Lemma template_generic_whnf_case Γ ci p c brs (result : option T.term) :
 exec (case_step Γ ci p c brs) result ->
 template_local_call (request_whnf Γ (T.tCase ci p c brs)) result.
Proof. intro execution. partial_execution. exact execution. Qed.

Lemma template_generic_case_stuck Γ ci p c brs md id c' head args :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Relevant ->
 template_local_call (request_whnf Γ c) (Some c') ->
 AstUtils.decompose_app c' = (head,args) ->
 (match head with T.tConstruct _ _ _ | T.tCoFix _ _ => False | _ => True end) ->
 exec (case_step Γ ci p c brs) (Some (T.tCase ci p c' brs)).
Proof.
 intros declared relevance scrutinee decomposed stuck.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared relevance.
 eapply template_generic_bind; [apply template_generic_head; exact scrutinee|].
 rw decomposed. destruct head; try contradiction; template_local_constructor.
Qed.

Lemma template_generic_case_iota Γ ci p c brs md id c' ind k inst args br cd fields values
 (result : option T.term) :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Relevant ->
 template_local_call (request_whnf Γ c) (Some c') ->
 AstUtils.decompose_app c' = (T.tConstruct ind k inst,args) ->
 eqb ind ci.(ci_ind) = true ->
 universes.(template_instance_compare) inst p.(T.puinst) = Some true ->
 nth_error brs k = Some br -> nth_error id.(E.ind_ctors) k = Some cd ->
 template_fields_context ci.(ci_ind) p.(T.puinst) md cd p.(T.pparams) br.(T.bcontext) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) args) = Some values ->
 template_local_call (request_whnf Γ (T.subst0 values br.(T.bbody))) result ->
 exec (case_step Γ ci p c brs) result.
Proof.
 intros declared relevance scrutinee decomposed same instances branch constructor fields_ready values_ready child.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared relevance.
 eapply template_generic_bind; [apply template_generic_head; exact scrutinee|].
 rw decomposed same.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw instances branch constructor fields_ready values_ready.
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_case_irrelevant Γ ci p c brs md id :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Irrelevant ->
 (match id.(E.ind_ctors),brs,id.(E.ind_kelim) with
  | [_],[_],IntoAny => False | _,_,_ => True end) ->
 exec (case_step Γ ci p c brs) (Some (T.tCase ci p c brs)).
Proof.
 intros declared relevance other. unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared relevance.
 destruct (E.ind_ctors id) as [|cd [|cd' ctors]];
   destruct brs as [|br [|br' branches]]; try template_local_constructor.
 destruct (E.ind_kelim id); try template_local_constructor; contradiction.
Qed.

(** The guard and its continuation are independent recursive executions.
    In particular, rejecting the guard does not evaluate the scrutinee. *)
Lemma template_generic_case_singleton Γ ci p c md id cd br indices result_type fields branch_type
 guard (result : option T.term) :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Irrelevant ->
 id.(E.ind_ctors) = [cd] -> id.(E.ind_kelim) = IntoAny -> p.(T.pinvert) = Some indices ->
 template_motive_application ci md id p indices c = Some result_type ->
 template_branch_application ci md id p cd 0 br.(T.bcontext) = Some (fields,branch_type) ->
 template_local_call (request_compare (fields ++ Γ) (T.tSort Sort.type0) (Sort.super Sort.type0)
   (T.lift (List.length fields) 0 result_type) branch_type) (Some guard) ->
 exec (if template_constructor_fields_are_proofs cd && guard then
   TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c [br] cd br fields
   else TemplatePartial.lift_option (Some (T.tCase ci p c [br]))) result ->
 exec (case_step Γ ci p c [br]) result.
Proof.
 intros declared relevance constructors elimination indices_ready motive branch compared continued.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared relevance constructors elimination indices_ready motive branch.
 eapply template_generic_bind.
 - apply template_generic_compare. exact compared.
 - exact continued.
Qed.

Lemma template_generic_singleton_finish Γ ci p c brs cd br fields values
 (result : option T.term) :
 template_context_values fields
   (List.rev (template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args))
     (List.length fields) fields)) = Some values ->
 eqb_template_term (T.subst0 values br.(T.bbody)) (T.tCase ci p c brs) = false ->
 template_local_call (request_whnf Γ (T.subst0 values br.(T.bbody))) result ->
 exec (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c brs cd br fields) result.
Proof.
 intros values_ready different child. unfold TemplatePartial.p_singleton_finish.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw values_ready different. apply template_generic_head. exact child.
Qed.

Lemma template_generic_singleton_self Γ ci p c brs cd br fields values :
 template_context_values fields
   (List.rev (template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args))
     (List.length fields) fields)) = Some values ->
 eqb_template_term (T.subst0 values br.(T.bbody)) (T.tCase ci p c brs) = true ->
 exec (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c brs cd br fields)
   (Some (T.tCase ci p c brs)).
Proof.
 intros values_ready same. unfold TemplatePartial.p_singleton_finish.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw values_ready same. template_local_constructor.
Qed.
End Reduction.

(** The original checker instantiates the same local execution rules. *)
Section Reduction.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_partial_whnf_leaf Γ t :
 (match t with
  | T.tRel _ | T.tConst _ _ | T.tApp _ _ | T.tCase _ _ _ _ | T.tProj _ _
  | T.tLetIn _ _ _ _ | T.tCast _ _ _ => False
  | _ => True end) ->
 graph body (request_whnf Γ t) (Some t).
Proof. intros; eapply (template_generic_whnf_leaf Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_atomic_spine Γ head args :
 (match head with T.tInd _ _ | T.tConstruct _ _ _ | T.tCoFix _ _ => True | _ => False end) ->
 graph body (request_whnf Γ (T.mkApps head args)) (Some (T.mkApps head args)).
Proof. intros; eapply (template_generic_whnf_atomic_spine Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_assumption Γ k d :
 nth_error Γ k = Some d -> d.(B.decl_body) = None ->
 graph body (request_whnf Γ (T.tRel k)) (Some (T.tRel k)).
Proof. intros; eapply (template_generic_whnf_assumption Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_definition Γ k d value (result : option T.term) :
 nth_error Γ k = Some d -> d.(B.decl_body) = Some value ->
 graph body (request_whnf Γ (T.lift (S k) 0 value)) result ->
 graph body (request_whnf Γ (T.tRel k)) result.
Proof. intros; eapply (template_generic_whnf_definition Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_constant Γ kn inst cb value (result : option T.term) :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = Some value ->
 graph body (request_whnf Γ (subst_instance inst value)) result ->
 graph body (request_whnf Γ (T.tConst kn inst)) result.
Proof. intros; eapply (template_generic_whnf_constant Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_whnf_axiom Γ kn inst cb :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = None ->
 graph body (request_whnf Γ (T.tConst kn inst)) (Some (T.tConst kn inst)).
Proof. intros; eapply (template_generic_whnf_axiom Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_blocked Γ f args :
 (match f,args with
  | T.tLambda _ _ _,_ :: _ | T.tFix _ _,_ => False
  | _,_ => True end) ->
 exec (TemplatePartial.p_application_step Γ f args) (Some (T.mkApps f args)).
Proof. intros; eapply (template_generic_application_blocked Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_fix_irrelevant Γ ds idx args rarg value arg :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg ->
 template_fix_relevance ds idx = Some Irrelevant ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof. intros; eapply (template_generic_application_fix_irrelevant Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_fix_short Γ ds idx args rarg value :
 template_unfold false ds idx = Some (rarg,value) -> nth_error args rarg = None ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof. intros; eapply (template_generic_application_fix_short Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_fix Γ ds idx args rarg value arg arg' ind k inst fields (result : option T.term) :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg -> template_fix_relevance ds idx = Some Relevant ->
 graph body (request_whnf Γ arg) (Some arg') ->
 AstUtils.decompose_app arg' = (T.tConstruct ind k inst,fields) ->
 graph body (request_whnf Γ
   (T.mkApps value (firstn rarg args ++ arg' :: skipn (S rarg) args))) result ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args) result.
Proof. intros; eapply (template_generic_application_fix Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_application_fix_stuck Γ ds idx args rarg value arg arg' head fields :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg -> template_fix_relevance ds idx = Some Relevant ->
 graph body (request_whnf Γ arg) (Some arg') ->
 AstUtils.decompose_app arg' = (head,fields) ->
 (match head with T.tConstruct _ _ _ => False | _ => True end) ->
 exec (TemplatePartial.p_application_step Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) (firstn rarg args ++ arg' :: skipn (S rarg) args))).
Proof. intros; eapply (template_generic_application_fix_stuck Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_projection_cofix Γ pr ds idx args rarg value (result : option T.term) :
 template_unfold true ds idx = Some (rarg,value) ->
 graph body (request_whnf Γ (T.tProj pr (T.mkApps value args))) result ->
 exec (TemplatePartial.p_projection_step Γ pr (T.mkApps (T.tCoFix ds idx) args)) result.
Proof. intros; eapply (template_generic_projection_cofix Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_projection_stuck Γ pr c head args :
 AstUtils.decompose_app c = (head,args) ->
 (match head with T.tConstruct _ _ _ | T.tCoFix _ _ => False | _ => True end) ->
 exec (TemplatePartial.p_projection_step Γ pr c) (Some (T.tProj pr c)).
Proof. intros; eapply (template_generic_projection_stuck Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.
Local Abbreviation case_step :=
 (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare).

Lemma template_partial_whnf_case Γ ci p c brs (result : option T.term) :
 exec (case_step Γ ci p c brs) result ->
 graph body (request_whnf Γ (T.tCase ci p c brs)) result.
Proof. intros; eapply (template_generic_whnf_case Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_case_stuck Γ ci p c brs md id c' head args :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Relevant ->
 graph body (request_whnf Γ c) (Some c') ->
 AstUtils.decompose_app c' = (head,args) ->
 (match head with T.tConstruct _ _ _ | T.tCoFix _ _ => False | _ => True end) ->
 exec (case_step Γ ci p c brs) (Some (T.tCase ci p c' brs)).
Proof. intros; eapply (template_generic_case_stuck Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_case_iota Γ ci p c brs md id c' ind k inst args br cd fields values
 (result : option T.term) :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Relevant ->
 graph body (request_whnf Γ c) (Some c') ->
 AstUtils.decompose_app c' = (T.tConstruct ind k inst,args) ->
 eqb ind ci.(ci_ind) = true ->
 universes.(template_instance_compare) inst p.(T.puinst) = Some true ->
 nth_error brs k = Some br -> nth_error id.(E.ind_ctors) k = Some cd ->
 template_fields_context ci.(ci_ind) p.(T.puinst) md cd p.(T.pparams) br.(T.bcontext) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) args) = Some values ->
 graph body (request_whnf Γ (T.subst0 values br.(T.bbody))) result ->
 exec (case_step Γ ci p c brs) result.
Proof. intros; eapply (template_generic_case_iota Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_case_irrelevant Γ ci p c brs md id :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Irrelevant ->
 (match id.(E.ind_ctors),brs,id.(E.ind_kelim) with
  | [_],[_],IntoAny => False | _,_,_ => True end) ->
 exec (case_step Γ ci p c brs) (Some (T.tCase ci p c brs)).
Proof. intros; eapply (template_generic_case_irrelevant Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

(** The guard and its continuation are independent recursive executions.
    In particular, rejecting the guard does not evaluate the scrutinee. *)
Lemma template_partial_case_singleton Γ ci p c md id cd br indices result_type fields branch_type
 guard (result : option T.term) :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Irrelevant ->
 id.(E.ind_ctors) = [cd] -> id.(E.ind_kelim) = IntoAny -> p.(T.pinvert) = Some indices ->
 template_motive_application ci md id p indices c = Some result_type ->
 template_branch_application ci md id p cd 0 br.(T.bcontext) = Some (fields,branch_type) ->
 graph body (request_compare (fields ++ Γ) (T.tSort Sort.type0) (Sort.super Sort.type0)
   (T.lift (List.length fields) 0 result_type) branch_type) (Some guard) ->
 exec (if template_constructor_fields_are_proofs cd && guard then
   TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c [br] cd br fields
   else TemplatePartial.lift_option (Some (T.tCase ci p c [br]))) result ->
 exec (case_step Γ ci p c [br]) result.
Proof. intros; eapply (template_generic_case_singleton Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_singleton_finish Γ ci p c brs cd br fields values
 (result : option T.term) :
 template_context_values fields
   (List.rev (template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args))
     (List.length fields) fields)) = Some values ->
 eqb_template_term (T.subst0 values br.(T.bbody)) (T.tCase ci p c brs) = false ->
 graph body (request_whnf Γ (T.subst0 values br.(T.bbody))) result ->
 exec (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c brs cd br fields) result.
Proof. intros; eapply (template_generic_singleton_finish Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_singleton_self Γ ci p c brs cd br fields values :
 template_context_values fields
   (List.rev (template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args))
     (List.length fields) fields)) = Some values ->
 eqb_template_term (T.subst0 values br.(T.bbody)) (T.tCase ci p c brs) = true ->
 exec (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ ci p c brs cd br fields)
   (Some (T.tCase ci p c brs)).
Proof. intros; eapply (template_generic_singleton_self Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.
End Reduction.
End TemplateConversionPartialReduction.

(** * [TemplateConversionPartialPrefixes] *)
Module TemplateConversionPartialPrefixes.
Arguments existT {A P}.
(** Weak-head execution prefixes compose through pending continuations.
    These statements concern actual partial call graphs, including defined
    failures, and require no simultaneous bounds for their executions. *)
Import TemplateConversion TemplateConversionPartial PartialFixpointGraph TemplateConversionPartialGraph TemplateConversionPartialReduction.
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Prefixes.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).

Definition template_generic_prefix Γ t u : Prop :=
 forall result, template_local_call (request_whnf Γ u) result -> template_local_call (request_whnf Γ t) result.

Lemma template_generic_prefix_refl Γ t : template_generic_prefix Γ t t.
Proof. intros result execution. exact execution. Qed.

Lemma template_generic_prefix_trans Γ t u v :
 template_generic_prefix Γ t u -> template_generic_prefix Γ u v -> template_generic_prefix Γ t v.
Proof. intros first second result execution. apply first, second. exact execution. Qed.

Lemma template_generic_prefix_bind {X} Γ t u
 (k : Ast.term -> TemplatePartial.action X) result :
 template_generic_prefix Γ t u ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ u) k) result ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ t) k) result.
Proof.
 intros prefix execution.
 destruct (template_generic_bind_inv Σ universes _ _ _ execution) as [[failed ->]|[value [first last]]].
 - apply template_generic_bind_none, template_generic_head, prefix.
   apply template_generic_head_inv. exact failed.
 - eapply template_generic_bind; [apply template_generic_head, prefix|exact last].
   apply template_generic_head_inv. exact first.
Qed.

(** A prefix transfers both definedness and the computed value. This is the
    partial-function refinement used by a certified normalization trace. *)
Theorem template_generic_prefix_refines Γ t u :
 template_generic_prefix Γ t u ->
 template_local_run (request_whnf Γ u) ≲
 template_local_run (request_whnf Γ t).
Proof.
 intro prefix. split.
 - intro target.
   pose proof (execution := template_local_run_graph (request_whnf Γ u) target).
   destruct (template_local_graph_value _ _ (prefix _ execution)) as [source value]. exact source.
 - intros target source.
   eapply (template_local_functional (request_whnf Γ t)).
   + apply prefix. exact (template_local_run_graph _ target).
   + exact (template_local_run_graph _ source).
Qed.

Lemma template_generic_prefix_beta Γ na A t arg args :
 template_generic_prefix Γ
   (Ast.mkApps (Ast.mkApps (Ast.tLambda na A t) [arg]) args)
   (Ast.mkApps (Ast.subst0 [arg] t) args).
Proof.
 intros result child. rw AstUtils.mkApps_app /=.
 eapply template_generic_whnf_application
   with (h := Ast.tLambda na A t) (head := Ast.tLambda na A t) (prefix := []).
 - apply template_generic_whnf_leaf. exact I.
 - reflexivity.
 - apply template_generic_application_beta. exact child.
Qed.

Lemma template_generic_prefix_cast Γ t kind A :
 template_generic_prefix Γ (Ast.tCast t kind A) t.
Proof. intros result child. apply template_generic_whnf_cast. exact child. Qed.

Lemma template_generic_prefix_let Γ na value A t :
 template_generic_prefix Γ (Ast.tLetIn na value A t) (Ast.subst0 [value] t).
Proof. intros result child. apply template_generic_whnf_let. exact child. Qed.

Lemma template_generic_prefix_application Γ f g args :
 template_generic_prefix Γ f g ->
 template_generic_prefix Γ (Ast.tApp f args) (Ast.tApp g args).
Proof.
 intros prefix result execution.
 template_local_unfold execution.
 apply (template_local_returns_graph (request_whnf Γ (Ast.tApp f args)) eq_refl).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tApp f args)) result).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tApp g args)) result) in execution.
 cbn [TemplatePartial.whnf_step] in execution |- *.
 eapply template_generic_prefix_bind; [exact prefix|exact execution].
Qed.

Lemma template_generic_prefix_projection Γ p t u :
 template_generic_prefix Γ t u ->
 template_generic_prefix Γ (Ast.tProj p t) (Ast.tProj p u).
Proof.
 intros prefix result execution.
 template_local_unfold execution.
 apply (template_local_returns_graph (request_whnf Γ (Ast.tProj p t)) eq_refl).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj p t)) result).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj p u)) result) in execution.
 cbn [TemplatePartial.whnf_step] in execution |- *.
 eapply template_generic_prefix_bind; [exact prefix|exact execution].
Qed.

Lemma template_generic_prefix_relevant_case Γ ci p t u brs md id :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(Ast.Env.ind_relevance) = Relevant ->
 template_generic_prefix Γ t u ->
 template_generic_prefix Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof.
 intros declared relevant prefix result execution.
 template_local_unfold execution.
 apply (template_local_returns_graph (request_whnf Γ (Ast.tCase ci p t brs)) eq_refl).
 change (exec (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare Γ ci p t brs) result).
 change (exec (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare Γ ci p u brs) result) in execution.
 unfold TemplatePartial.p_case_step in execution |- *.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution |- *.
 rw declared relevant in execution |- *.
 eapply template_generic_prefix_bind; [exact prefix|exact execution].
Qed.
End Prefixes.

(** The original checker instantiates the same local execution rules. *)
Section Prefixes.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

Definition template_partial_prefix Γ t u : Prop :=
 forall result, graph body (request_whnf Γ u) result -> graph body (request_whnf Γ t) result.

Lemma template_partial_prefix_refl Γ t : template_partial_prefix Γ t t.
Proof. intros; eapply (template_generic_prefix_refl Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_trans Γ t u v :
 template_partial_prefix Γ t u -> template_partial_prefix Γ u v -> template_partial_prefix Γ t v.
Proof. intros; eapply (template_generic_prefix_trans Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_bind {X} Γ t u
 (k : Ast.term -> TemplatePartial.action X) result :
 template_partial_prefix Γ t u ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ u) k) result ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ t) k) result.
Proof. intros; eapply (template_generic_prefix_bind Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

(** A prefix transfers both definedness and the computed value. This is the
    partial-function refinement used by a certified normalization trace. *)
Theorem template_partial_prefix_refines Γ t u :
 template_partial_prefix Γ t u ->
 template_partial_run Σ universes (request_whnf Γ u) ≲
 template_partial_run Σ universes (request_whnf Γ t).
Proof. intros; eapply (template_generic_prefix_refines Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_beta Γ na A t arg args :
 template_partial_prefix Γ
   (Ast.mkApps (Ast.mkApps (Ast.tLambda na A t) [arg]) args)
   (Ast.mkApps (Ast.subst0 [arg] t) args).
Proof. intros; eapply (template_generic_prefix_beta Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_cast Γ t kind A :
 template_partial_prefix Γ (Ast.tCast t kind A) t.
Proof. intros; eapply (template_generic_prefix_cast Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_let Γ na value A t :
 template_partial_prefix Γ (Ast.tLetIn na value A t) (Ast.subst0 [value] t).
Proof. intros; eapply (template_generic_prefix_let Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_application Γ f g args :
 template_partial_prefix Γ f g ->
 template_partial_prefix Γ (Ast.tApp f args) (Ast.tApp g args).
Proof. intros; eapply (template_generic_prefix_application Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_projection Γ p t u :
 template_partial_prefix Γ t u ->
 template_partial_prefix Γ (Ast.tProj p t) (Ast.tProj p u).
Proof. intros; eapply (template_generic_prefix_projection Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_relevant_case Γ ci p t u brs md id :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(Ast.Env.ind_relevance) = Relevant ->
 template_partial_prefix Γ t u ->
 template_partial_prefix Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof. intros; eapply (template_generic_prefix_relevant_case Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.
End Prefixes.
End TemplateConversionPartialPrefixes.

(** * [TemplateConversionPartialSimulation] *)
From MetaRocq.PCUIC Require PCUICAstUtils PCUICLiftSubst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
Module TemplateConversionPartialSimulation.
Arguments existT {A P}.
(** Certified source reductions supply execution prefixes of the direct
    partial checker. All annotations occur only in these proof statements. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst.
Import PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation PartialFixpointGraph TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialPrefixes TemplateConversionFoundations.TemplateConversionHeadReduction.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section LocalSimulation.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_simulate_beta Γ na sa sb A B na' sa' sb' A' B' t arg args :
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (mkApps (tApp na sa sb A B (tLambda na' sa' sb' A' B' t) arg) args))
   (trans (mkApps (subst0 [arg] t) args)).
Proof.
 rw !trans_mkApps trans_subst /=.
 apply template_generic_prefix_beta.
Qed.

Lemma template_partial_simulate_zeta Γ na sa value A t B :
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tLetIn na sa value A t B)) (trans (subst0 [value] t)).
Proof. rw trans_subst /=. apply template_generic_prefix_let. Qed.

Lemma template_partial_simulate_rel Γ i value :
 option_map decl_body (nth_error Γ i) = Some (Some value) ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tRel i)) (trans (lift (S i) 0 value)).
Proof.
 intro found. destruct (nth_error Γ i) as [d|] eqn:selected; [|discriminate].
 cbn in found. injection found as defined.
 intros result execution. rw trans_lift in execution.
 eapply template_generic_whnf_definition with (d := trans_decl d).
 - unfold trans_local. rw nth_error_map selected. reflexivity.
 - unfold trans_decl. cbn. rw defined. reflexivity.
 - exact execution.
Qed.

Lemma template_partial_simulate_ind Γ ind inst args :
 template_local_call
   (request_whnf (trans_local Γ) (trans (tInd ind inst args)))
   (Some (trans (tInd ind inst args))).
Proof. apply template_generic_whnf_atomic_spine. exact I. Qed.

Lemma template_partial_simulate_constructor Γ ind k inst args :
 template_local_call
   (request_whnf (trans_local Γ) (trans (tConstruct ind k inst args)))
   (Some (trans (tConstruct ind k inst args))).
Proof. apply template_generic_whnf_atomic_spine. exact I. Qed.

Lemma template_partial_simulate_cofix Γ ds idx args :
 template_local_call
   (request_whnf (trans_local Γ) (trans (mkApps (tCoFix ds idx) args)))
   (Some (trans (mkApps (tCoFix ds idx) args))).
Proof. rw !trans_mkApps /=. apply template_generic_whnf_atomic_spine. exact I. Qed.
Lemma template_partial_simulate_projection Γ p u pars s args inst arg :
 nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args))) (trans arg).
Proof.
 intros field result child.
 eapply template_generic_whnf_projection
   with (c' := trans (tConstruct p.(proj_ind) 0 inst args)).
 - apply template_partial_simulate_constructor.
 - apply template_generic_projection_constructor with (c := trans arg).
   + apply ReflectEq.eqb_refl.
   + rw nth_error_map field. reflexivity.
   + exact child.
Qed.

Lemma template_partial_simulate_cofix_projection Γ p u pars s ds idx args rarg value :
 unfold_cofix ds idx = Some (rarg,value) ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tProj p u pars s (mkApps (tCoFix ds idx) args)))
   (trans (tProj p u pars s (mkApps value args))).
Proof.
 intros unfolded result child.
 eapply template_generic_whnf_projection
   with (c' := trans (mkApps (tCoFix ds idx) args)).
 - apply template_partial_simulate_cofix.
 - rw trans_mkApps /=.
   eapply template_generic_projection_cofix with (value := trans value).
   + rw trans_unfold_cofix unfolded. reflexivity.
   + rw /= trans_mkApps in child. exact child.
Qed.

Lemma template_partial_simulate_projection_congruence Γ p u pars s c c' :
 template_generic_prefix declarations universes (trans_local Γ) (trans c) (trans c') ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tProj p u pars s c)) (trans (tProj p u pars s c')).
Proof. apply template_generic_prefix_projection. Qed.

(** Reading a neutral declaration returns its actual type, including the
    lift associated with its de Bruijn index; it needs no normalization. *)
Lemma template_partial_infer_source_rel Γ i d :
 nth_error Γ i = Some d ->
 template_local_call
   (request_infer (trans_local Γ) (trans (tRel i)))
   (Some (trans (lift (S i) 0 d.(decl_type)))).
Proof.
 intro found. apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tRel i))) eq_refl).
 change (template_local_exec
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tRel i)))
   (Some (trans (lift (S i) 0 d.(decl_type))))).
 cbn [TemplatePartial.p_infer_step trans].
 rw /trans_local nth_error_map found /= /trans_decl /= trans_lift.
 template_local_constructor.
Qed.
End LocalSimulation.


Section Delta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_simulate_delta Γ kn cb value inst :
 declared_constant Σ kn cb -> cb.(cst_body) = Some value ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tConst kn inst)) (trans (subst_instance inst value)).
Proof.
 intros declared defined result execution. rw trans_subst_instance in execution.
 eapply template_generic_whnf_constant with (cb := trans_constant_body cb).
 - exact (template_declared_constant wfΣ translated kn cb declared).
 - unfold trans_constant_body. cbn. rw defined. reflexivity.
 - exact execution.
Qed.
Lemma template_partial_infer_source_constant Γ kn cb inst :
 declared_constant Σ kn cb ->
 template_local_call
   (request_infer (trans_local Γ) (trans (tConst kn inst)))
   (Some (trans (subst_instance inst cb.(cst_type)))).
Proof.
 intro declared. apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tConst kn inst))) eq_refl).
 change (template_local_exec
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tConst kn inst)))
   (Some (trans (subst_instance inst cb.(cst_type))))).
 cbn [TemplatePartial.p_infer_step trans TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (template_declared_constant wfΣ translated kn cb declared).
 rw trans_subst_instance. template_local_constructor.
Qed.

Lemma template_partial_simulate_case_congruence Γ ci p c c' brs md id :
 declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
 template_generic_prefix declarations universes (trans_local Γ) (trans c) (trans c') ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci p c' brs)).
Proof.
 intros declared relevant prefix.
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block raw] lookup]]].
 apply template_generic_prefix_relevant_case with (md := rawmd) (id := rawid).
 - exact lookup.
 - rw (template_translated_relevance _ _ _ _ _ _ raw). exact relevant.
 - exact prefix.
Qed.

(** Compose the primitive contractions without allocating a common fuel
    budget. Congruence and singleton steps use their own retained requests. *)
Theorem template_partial_contraction_prefix Γ t u
 (step : template_head_contraction Σ Γ t u) :
 template_generic_prefix declarations universes (trans_local Γ) (trans t) (trans u).
Proof.
 destruct step.
 - apply template_partial_simulate_rel.
   rw e. cbn. now rw e0.
 - exact (template_partial_simulate_delta Γ _ _ _ _ d e).
 - apply template_partial_simulate_zeta.
 - exact (template_partial_simulate_beta declarations universes Γ
     na sa sb A B na' sa' sb' A' B' body a []).
 - eapply template_partial_simulate_cofix_projection. exact e.
 - apply template_partial_simulate_projection. exact e.
Qed.

Theorem template_partial_contractions_prefix Γ t u
 (trace : template_head_contractions Σ Γ t u) :
 template_generic_prefix declarations universes (trans_local Γ) (trans t) (trans u).
Proof.
 induction trace.
 - apply template_generic_prefix_refl.
 - eapply template_generic_prefix_trans; [apply template_partial_contraction_prefix; exact t0|exact IHtrace].
Qed.
End Delta.
End TemplateConversionPartialSimulation.

(** * [TemplateConversionPartialReader] *)
From MetaRocq.PCUIC Require PCUICGlobalEnv.
Module TemplateConversionPartialReader.
Arguments existT {A P}.
(** A declaration-headed neutral spine reads its actual inferred type.
    Every product exposure is a smaller retained head task. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv.
Import PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation PCUICCertifiedComparisonOrder TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialInference TemplateConversionPartialSimulation.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Reader.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let body := TemplatePartial.step declarations universes.

Lemma template_partial_declared_head_reader Γ f T
 (declared : template_declared_head_type (Σ := Σ) Γ f T) :
 graph body (request_infer (trans_local Γ) (trans f)) (Some (trans T)).
Proof.
 destruct declared.
 - apply (template_partial_infer_source_rel declarations universes (model := template_partial_local_model declarations universes)). exact e.
 - exact (template_partial_infer_source_constant wfΣ translated universes (model := template_partial_local_model declarations universes) Γ kn cb inst d).
Qed.

Definition template_partial_declared_spine_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ f _ A s => fun cert => forall parent : template_task (Σ := Σ),
     csize cert <= template_task_certificate parent ->
     (forall Δ T (query : template_head_task (Σ := Σ) Δ T),
       template_task_lt (task_head Δ T query) parent ->
       forall u, typing Σ Δ T (tSort u) ->
       graph body (request_whnf (trans_local Δ) (trans T)) (Some (trans query.(head_task_end)))) ->
     template_declared_spine f ->
     ∑ T, ∑ red : C.whred Σ Γ T A,
       (typing Σ Γ T (tSort s) * (csize red < csize cert)) *
       graph body (request_infer (trans_local Γ) (trans f)) (Some (trans T))
 | _ => fun _ => unit
 end cert.

Theorem template_partial_declared_spine_reader j (cert : C.certified_derivation Σ j) :
 template_partial_declared_spine_statement j cert.
Proof.
 induction cert; cbn [template_partial_declared_spine_statement] in *; try exact tt.
 all: intros parent bounded earlier spine; cbn [template_declared_spine] in spine; try contradiction.
 - exists (lift0 (S i) decl.(decl_type)), (C.dn_red_refl Σ Γ _).
   split; [split; [exact t|]|].
   + change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
   + exact (template_partial_declared_head_reader Γ _ _ (declared_head_rel Γ i decl e)).
 - exists decl.(cst_type)@[u], (C.dn_red_refl Σ Γ _).
   split; [split; [exact t0|]|].
   + change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
   + exact (template_partial_declared_head_reader Γ _ _ (declared_head_const Γ _ u decl d)).
 - assert (smaller : csize cert2 < template_task_certificate parent).
   { eapply Nat.lt_le_trans; [|exact bounded].
     change (csize cert2 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
       csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia. }
   destruct (IHcert2 parent (Nat.lt_le_incl _ _ smaller) earlier spine)
     as [T [trace [[sorted trace_smaller] read]]].
   pose (query := ({| head_task_end := tProd na' sA' sB' A' B'; head_task_red := trace;
     head_task_stop := C.dn_whnf_prod Σ Γ na' sA' sB' A' B' |} : template_head_task (Σ := Σ) Γ T)).
   assert (query_smaller : template_task_lt (task_head Γ T query) parent).
   { left. change (csize trace + 1 < template_task_certificate parent). lia. }
   pose proof (exposed := earlier Γ T query query_smaller _ sorted).
   exists (subst0 [a] B'), (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
   + change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
       csize cert4 + csize cert5 + csize cert6 + csize cert7)).
     pose proof (certified_derivation_size_positive _ cert1). lia.
   + rw trans_subst /=.
     eapply template_partial_infer_mkApp; [exact read|exact exposed].
 - exfalso. pose proof (atomic := template_declared_spine_head _ spine).
   rw head_mkApps in atomic. exact atomic.
 - assert (smaller : csize cert1 <= template_task_certificate parent).
   { eapply Nat.le_trans; [|exact bounded]. change (csize cert1 <= S (csize cert1 + csize cert2)). lia. }
   destruct (IHcert1 parent smaller earlier spine) as [T [prefix [[sorted lower] read]]].
   unfold C.deep_red_type in cert2. depelim cert2.
   destruct (template_compose_red_size _ prefix _ cert2_1) as [combined combined_size].
   exists T, combined. split; [split; [exact sorted|]|exact read].
   change (csize combined < S (csize cert1 + S (csize cert2_1 + csize cert2_2))). lia.
Qed.
End Reader.
End TemplateConversionPartialReader.

(** * [TemplateConversionPartialProgress] *)
Module TemplateConversionPartialProgress.
Arguments existT {A P}.
(** Local termination steps for the direct partial checker. Each premise
    describes a recursive call, with no common execution budget. *)
Import TemplateConversion TemplateConversionPartial TemplateSyntaxEquality PartialFixpointGraph TemplateConversionPartialGraph TemplateConversionPartialReduction.
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import Partial PFix.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Progress.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.

Lemma template_partial_compare_shortcut Γ A s t u :
 template_partial_shortcut t u = true ->
 graph body (request_compare Γ A s t u) (Some true).
Proof.
 intro same. unfold graph, body.
 cbn [TemplatePartial.step TemplatePartial.action_bind TemplatePartial.syntax orec_bind].
 rw same. exact (@ret_graph _ _ _ (request_compare Γ A s t u) (Some true)).
Qed.

Lemma template_partial_compare_refl Γ A s t :
 graph body (request_compare Γ A s t t) (Some true).
Proof.
 apply template_partial_compare_shortcut.
 assert (same : eqb_template_term t t = true).
 { destruct (eqb_template_term_spec t t); congruence. }
 destruct t; cbn [template_partial_shortcut]; try rw same; reflexivity.
Qed.

Lemma template_partial_compare_irrelevant Γ A s t u :
 Sort.is_sprop s = true ->
 graph body (request_compare Γ A s t u) (Some true).
Proof.
 intro irrelevant. unfold graph, body.
 cbn [TemplatePartial.step TemplatePartial.action_bind TemplatePartial.syntax orec_bind].
 rw irrelevant. destruct (template_partial_shortcut t u);
   exact (@ret_graph _ _ _ (request_compare Γ A s t u) (Some true)).
Qed.

(** Eta recurses on the original subjects, under a new binder. In
    particular, no normalization of either subject is a premise here. *)
Lemma template_partial_compare_function Γ A s t u na dom cod answer :
 template_partial_shortcut t u = false ->
 Sort.is_sprop s = false ->
 graph body (request_whnf Γ A) (Some (Ast.tProd na dom cod)) ->
 graph body (request_compare (Ast.Env.vass na dom :: Γ) cod s
   (Ast.mkApps (Ast.lift 1 0 t) [Ast.tRel 0])
   (Ast.mkApps (Ast.lift 1 0 u) [Ast.tRel 0])) answer ->
 graph body (request_compare Γ A s t u) answer.
Proof.
 intros syntax relevant typehead child.
 unfold graph, body.
 cbn [TemplatePartial.step TemplatePartial.action_bind TemplatePartial.syntax orec_bind].
 rw syntax relevant. unfold TemplatePartial.p_compare_step.
 cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
 eapply (@rec_graph template_request template_response (TemplatePartial.step Σ universes) (request_compare Γ A s t u) (request_whnf Γ A) _ (Some (Ast.tProd na dom cod))).
 - exact typehead.
 - cbn [TemplatePartial.action_bind orec_bind].
   eapply (@rec_graph template_request template_response (TemplatePartial.step Σ universes) (request_compare Γ A s t u)
     (request_compare (Ast.Env.vass na dom :: Γ) cod s
       (Ast.mkApps (Ast.lift 1 0 t) [Ast.tRel 0])
       (Ast.mkApps (Ast.lift 1 0 u) [Ast.tRel 0])) _ answer).
   + exact child.
   + exact (@ret_graph _ _ _ (request_compare Γ A s t u) answer).
Qed.
Lemma template_partial_sort_progress Γ A T s :
 graph body (request_infer Γ A) (Some T) ->
 graph body (request_whnf Γ T) (Some (Ast.tSort s)) ->
 graph body (request_sort Γ A) (Some s).
Proof.
 intros inferred reduced. unfold graph, body.
 cbn [TemplatePartial.step TemplatePartial.action_bind TemplatePartial.infer orec_bind].
 eapply (@rec_graph template_request template_response (TemplatePartial.step Σ universes)
   (request_sort Γ A) (request_infer Γ A) _ (Some T)).
 - exact inferred.
 - cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
   eapply (@rec_graph template_request template_response (TemplatePartial.step Σ universes)
     (request_sort Γ A) (request_whnf Γ T) _ (Some (Ast.tSort s))).
   + exact reduced.
   + exact (@ret_graph _ _ _ (request_sort Γ A) (Some s)).
Qed.
Lemma template_partial_compare_products Γ na A B nb A' B' (result : option bool) :
 template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb A' B') = false ->
 orec_returns body
   (if eqb na.(binder_relevance) nb.(binder_relevance) then
     TemplatePartial.action_and
       (TemplatePartial.p_compare_types TemplatePartial.compare Γ A A')
       (fun _ => TemplatePartial.p_compare_types TemplatePartial.compare (Ast.Env.vass na A :: Γ) B B')
    else o_ret (Some false)) result ->
 graph body (request_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.tProd na A B) (Ast.tProd nb A' B')) result.
Proof.
 intros shortcut continued.
 apply (orec_returns_graph body (request_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.tProd na A B) (Ast.tProd nb A' B'))).
 change (orec_returns body
   (if template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb A' B') then o_ret (Some true)
    else TemplatePartial.p_compare_step Σ universes TemplatePartial.call_whnf TemplatePartial.compare
      TemplatePartial.neutral Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
      (Ast.tProd na A B) (Ast.tProd nb A' B')) result).
 rw shortcut.
 unfold TemplatePartial.p_compare_step.
 eapply template_partial_bind; [apply template_partial_head, template_partial_whnf_leaf; exact I|].
 eapply template_partial_bind; [apply template_partial_head, template_partial_whnf_leaf; exact I|].
 eapply template_partial_bind; [apply template_partial_head, template_partial_whnf_leaf; exact I|].
 exact continued.
Qed.
End Progress.
End TemplateConversionPartialProgress.

(** * [TemplateConversionPartialReaderProgress] *)
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp PCUICCases PCUICInduction PCUICSize PCUICAnnotatedProjection PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require TemplateConversionSimulations.
From Stdlib Require ssrbool.
Module TemplateConversionPartialReaderProgress.
Arguments existT {A P}.
(** Primitive inference graph rules. Projection inference uses the actual
    scrutinee instance and parameters rather than the stored annotations. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp PCUICCases PCUICGlobalEnv PCUICInduction PCUICSize PCUICAnnotatedProjection PCUICAlphaAdmissible.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialProgress TemplateConversionPartialInference TemplateConversionPartialSimulation PartialFixpointGraph.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** These forms read only syntax and declarations. In particular translated
    cases retain their indices and never infer the type of their scrutinee. *)
Definition template_partial_immediate_reader (t : Ast.term) : Prop :=
 match t with
 | Ast.tRel _ | Ast.tSort _ | Ast.tCast _ _ _ | Ast.tConst _ _ | Ast.tInd _ _
 | Ast.tConstruct _ _ _ | Ast.tFix _ _ | Ast.tCoFix _ _ => True
 | Ast.tCase _ p _ _ => exists indices, p.(Ast.pinvert) = Some indices
 | _ => False
 end.

Section Immediate.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Lemma template_partial_immediate_inference Γ t A fuel
 (immediate : template_partial_immediate_reader t)
 (computed : template_infer declarations universes fuel Γ t = Some A) :
 graph body (request_infer Γ t) (Some A).
Proof.
 destruct fuel as [|fuel]; [discriminate computed|].
 apply (orec_returns_graph body (request_infer Γ t)).
 change (orec_returns body
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer Γ t) (Some A)).
 destruct t; cbn [template_partial_immediate_reader] in immediate; try contradiction.
 all: try match type of immediate with ex _ => destruct immediate as [indices indices_ready] end.
 all: cbn [template_infer template_infer_step] in computed.
 all: cbn [TemplatePartial.p_infer_step TemplatePartial.action_bind
   TemplatePartial.lift_option orec_bind].
 all: try (rw indices_ready in computed |- *).
 all: repeat match type of computed with
   | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate computed
   end.
 all: try (rw computed; constructor).
 all: try (injection computed as <-); constructor.
Qed.
End Immediate.

Section Specifications.
Context {cf : checker_flags} (Σ : global_env_ext)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Definition template_partial_reader_complete Γ t : Type :=
 {X : term & typing Σ Γ t X *
   graph body (request_infer (trans_local Γ) (trans t)) (Some (trans X))}.
End Specifications.

Section SourceOperations.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Lemma template_partial_reader_immediate Γ t
 (immediate : template_partial_immediate_reader (trans t))
 (reader : template_reader_complete Σ declarations universes Γ t) :
 template_partial_reader_complete Σ declarations universes Γ t.
Proof.
 destruct reader as [X [typed [bound complete]]]. exists X. split; [exact typed|].
 exact (template_partial_immediate_inference declarations universes _ _ _ bound immediate
   (complete bound (Nat.le_refl bound))).
Qed.

Lemma template_partial_infer_projection Γ p u pars s c X md id cd pd v args
 (declared : declared_projection Σ p md id cd pd)
 (count : #|args| = md.(ind_npars))
 (read : graph body (request_infer (trans_local Γ) (trans c)) (Some (trans X)))
 (exposed : graph body (request_whnf (trans_local Γ) (trans X))
   (Some (trans (tInd p.(proj_ind) v args)))) :
 graph body (request_infer (trans_local Γ) (trans (tProj p u pars s c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v]))).
Proof.
 apply (orec_returns_graph body (request_infer (trans_local Γ) (trans (tProj p u pars s c)))).
 change (orec_returns body
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (Ast.tProj p (trans c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])))).
 cbn [TemplatePartial.p_infer_step].
 eapply template_partial_bind; [apply template_partial_infer; exact read|].
 eapply template_partial_bind; [apply template_partial_head; exact exposed|].
 destruct (template_declared_inductive wfΣ translated (proj1 (proj1 declared)))
   as [rawmd [rawid [[block metadata] lookup]]].
 change (orec_returns body
   (let '(head,arguments) := AstUtils.decompose_app
      (Ast.mkApps (Ast.tInd p.(proj_ind) v) (map trans args)) in
    match head with
    | Ast.tInd ind inst => if eqb ind p.(proj_ind) then
        TemplatePartial.action_bind (TemplatePartial.lift_option (template_inductive declarations ind))
          (fun pair => let '(md,id) := pair in
          TemplatePartial.action_bind
            (TemplatePartial.lift_option (nth_error id.(Ast.Env.ind_projs) p.(proj_arg)))
            (fun pd => TemplatePartial.lift_option
              (Some (template_projection_type inst pd (trans c) (firstn p.(proj_npars) arguments)))))
      else TemplatePartial.lift_option None
    | _ => TemplatePartial.lift_option None end)
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])))).
 rw (AstUtils.decompose_app_mkApps (Ast.tInd p.(proj_ind) v) _ eq_refl)
   ReflectEq.eqb_refl lookup.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (template_translated_projections _ _ _ _ _ _ metadata)
   nth_error_map (proj1 (proj2 declared)).
 cbn [option_map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw firstn_map -(proj2 (proj2 declared)) -count firstn_all.
 unfold template_projection_type. cbn [trans_projection_body Ast.Env.proj_type].
 rw -trans_subst_instance trans_subst /= map_rev. constructor.
Qed.
End SourceOperations.
End TemplateConversionPartialReaderProgress.

(** * [TemplateConversionPartialCongruence] *)
Module TemplateConversionPartialCongruence.
Arguments existT {A P}.
(** Weak-head execution agreement through the frames that force a subterm. *)
Import utils.
Import BasicAst Universes.

Import TemplateConversion TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialPrefixes TemplateConversionPartialReduction PartialFixpointGraph TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Congruence.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.
Local Abbreviation exec := (template_local_exec).

Definition template_generic_head_equal Γ t u : Prop :=
 template_generic_prefix declarations universes Γ t u /\
 template_generic_prefix declarations universes Γ u t.

Lemma template_generic_head_equal_value Γ t u value
 (left : template_local_call (request_whnf Γ t) (Some value))
 (right : template_local_call (request_whnf Γ u) (Some value)) :
 template_generic_head_equal Γ t u.
Proof.
 split; intros result execution.
 - pose proof (same := template_local_functional _ _ _ right execution). subst result. exact left.
 - pose proof (same := template_local_functional _ _ _ left execution). subst result. exact right.
Qed.

Lemma template_generic_head_equal_progress Γ t u value :
 template_generic_head_equal Γ t u ->
 template_local_call (request_whnf Γ u) (Some value) ->
 template_local_call (request_whnf Γ t) (Some value).
Proof. intros [forward _] ready. exact (forward _ ready). Qed.

Lemma template_generic_head_equal_application Γ t u args :
 template_generic_head_equal Γ t u ->
 template_generic_head_equal Γ (Ast.tApp t args) (Ast.tApp u args).
Proof.
 intros [left right]. split; apply template_generic_prefix_application; assumption.
Qed.

Lemma template_generic_head_equal_projection Γ pr t u :
 template_generic_head_equal Γ t u ->
 template_generic_head_equal Γ (Ast.tProj pr t) (Ast.tProj pr u).
Proof.
 intros [left right]. split; apply template_generic_prefix_projection; assumption.
Qed.

Lemma template_generic_head_equal_case Γ ci p t u brs md id
 (declared : template_inductive declarations ci.(ci_ind) = Some (md,id))
 (relevant : id.(Ast.Env.ind_relevance) = Relevant) :
 template_generic_head_equal Γ t u ->
 template_generic_head_equal Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof.
 intros [left right]. split; eapply template_generic_prefix_relevant_case; eassumption.
Qed.

(** Invert a finite application execution at an independently established
    head result. Functionality identifies the head used by its dispatch. *)
Lemma template_generic_application_dispatch Γ f args h head prefix result
 (exposed : template_local_call (request_whnf Γ f) (Some h))
 (parts : AstUtils.decompose_app h = (head,prefix))
 (execution : template_local_call (request_whnf Γ (Ast.tApp f args)) result) :
 exec (TemplatePartial.p_application_step Γ head (prefix ++ args)) result.
Proof.
 template_local_unfold execution.
 change (exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ f)
   (fun h => let '(head,prefix) := AstUtils.decompose_app h in
     TemplatePartial.p_application_step Γ head (prefix ++ args))) result) in execution.
 destruct (template_generic_bind_inv declarations universes _ _ _ execution)
   as [[failed same]|[h' [called continued]]].
 - apply template_generic_head_inv in failed.
   pose proof (impossible := template_local_functional _ _ _ exposed failed). discriminate.
 - apply template_generic_head_inv in called.
   pose proof (same := template_local_functional _ _ _ exposed called).
   injection same as <-. now rw parts in continued.
Qed.

Lemma template_generic_flat_application Γ source h prefix args result
 (source_atom : Ast.isApp source = false) (head_atom : Ast.isApp h = false)
 (nonempty : args <> [])
 (source_ready : template_local_call (request_whnf Γ source) (Some (Ast.mkApps h prefix)))
 (atom_ready : template_local_call (request_whnf Γ h) (Some h))
 (continued : template_local_call (request_whnf Γ (Ast.mkApps h (prefix ++ args))) result) :
 template_local_call (request_whnf Γ (Ast.mkApps source args)) result.
Proof.
 destruct args as [|a args]; [contradiction|].
 replace (Ast.mkApps source (a :: args)) with (Ast.tApp source (a :: args))
   by (destruct source; reflexivity || discriminate source_atom).
 assert (target : Ast.mkApps h (prefix ++ a :: args) = Ast.tApp h (prefix ++ a :: args)).
 { destruct prefix; destruct h; reflexivity || discriminate head_atom. }
 rw target in continued.
 eapply template_generic_whnf_application with (head := h) (prefix := prefix)
   (h := Ast.mkApps h prefix).
 - exact source_ready.
 - apply AstUtils.decompose_app_mkApps. now rw head_atom.
 - exact (template_generic_application_dispatch Γ h (prefix ++ a :: args) h h [] result
     atom_ready (AstUtils.atom_decompose_app h ltac:(now rw head_atom)) continued).
Qed.

Local Lemma recursive_argument_parts {X} (pre : list X) arg suffix :
 nth_error (pre ++ arg :: suffix) #|pre| = Some arg /\
 firstn #|pre| (pre ++ arg :: suffix) = pre /\
 skipn (S #|pre|) (pre ++ arg :: suffix) = suffix.
Proof.
 induction pre as [|x pre ih]; cbn; [auto|]. destruct ih as [selected [first last]].
 repeat split; congruence.
Qed.

Lemma template_generic_fix_argument_prefix Γ ds idx pre arg suffix arg' fn
 (unfolded : template_unfold false ds idx = Some (#|pre|,fn))
 (relevant : template_fix_relevance ds idx = Some Relevant)
 (equal : template_generic_prefix declarations universes Γ arg arg') :
 template_generic_prefix declarations universes Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix)).
Proof.
 intros result execution.
 assert (left_app : Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix) =
   Ast.tApp (Ast.tFix ds idx) (pre ++ arg :: suffix)) by (destruct pre; reflexivity).
 assert (right_app : Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix) =
   Ast.tApp (Ast.tFix ds idx) (pre ++ arg' :: suffix)) by (destruct pre; reflexivity).
 rw left_app. rw right_app in execution.
 assert (atom : template_local_call (request_whnf Γ (Ast.tFix ds idx)) (Some (Ast.tFix ds idx)))
   by (apply template_generic_whnf_leaf; exact I).
 pose proof (continued := template_generic_application_dispatch Γ _ _ _ _ [] _ atom eq_refl execution).
 eapply template_generic_whnf_application with (prefix := []); [exact atom|reflexivity|].
 destruct (recursive_argument_parts pre arg suffix) as [selected [first last]].
 destruct (recursive_argument_parts pre arg' suffix) as [selected' [first' last']].
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]
   in continued |- *.
 rw unfolded selected relevant first last.
 rw unfolded selected' relevant first' last' in continued.
 eapply template_generic_prefix_bind; [exact equal|exact continued].
Qed.

Lemma template_generic_head_equal_fix_argument Γ ds idx pre arg suffix arg' fn
 (unfolded : template_unfold false ds idx = Some (#|pre|,fn))
 (relevant : template_fix_relevance ds idx = Some Relevant) :
 template_generic_head_equal Γ arg arg' ->
 template_generic_head_equal Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix)).
Proof.
 intros [left right]. split; eapply template_generic_fix_argument_prefix; eassumption.
Qed.
End Congruence.

(** The original checker instantiates the same local execution rules. *)
Section Congruence.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Definition template_partial_head_equal Γ t u : Prop :=
 template_partial_prefix declarations universes Γ t u /\
 template_partial_prefix declarations universes Γ u t.

Lemma template_partial_head_equal_value Γ t u value
 (left : graph body (request_whnf Γ t) (Some value))
 (right : graph body (request_whnf Γ u) (Some value)) :
 template_partial_head_equal Γ t u.
Proof. intros; eapply (template_generic_head_equal_value declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_head_equal_progress Γ t u value :
 template_partial_head_equal Γ t u ->
 graph body (request_whnf Γ u) (Some value) ->
 graph body (request_whnf Γ t) (Some value).
Proof. intros; eapply (template_generic_head_equal_progress declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_head_equal_application Γ t u args :
 template_partial_head_equal Γ t u ->
 template_partial_head_equal Γ (Ast.tApp t args) (Ast.tApp u args).
Proof. intros; eapply (template_generic_head_equal_application declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_head_equal_projection Γ pr t u :
 template_partial_head_equal Γ t u ->
 template_partial_head_equal Γ (Ast.tProj pr t) (Ast.tProj pr u).
Proof. intros; eapply (template_generic_head_equal_projection declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_head_equal_case Γ ci p t u brs md id
 (declared : template_inductive declarations ci.(ci_ind) = Some (md,id))
 (relevant : id.(Ast.Env.ind_relevance) = Relevant) :
 template_partial_head_equal Γ t u ->
 template_partial_head_equal Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof. intros; eapply (template_generic_head_equal_case declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

(** Invert a finite application execution at an independently established
    head result. Functionality identifies the head used by its dispatch. *)
Lemma template_partial_application_dispatch Γ f args h head prefix result
 (exposed : graph body (request_whnf Γ f) (Some h))
 (parts : AstUtils.decompose_app h = (head,prefix))
 (execution : graph body (request_whnf Γ (Ast.tApp f args)) result) :
 exec (TemplatePartial.p_application_step Γ head (prefix ++ args)) result.
Proof. intros; eapply (template_generic_application_dispatch declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_flat_application Γ source h prefix args result
 (source_atom : Ast.isApp source = false) (head_atom : Ast.isApp h = false)
 (nonempty : args <> [])
 (source_ready : graph body (request_whnf Γ source) (Some (Ast.mkApps h prefix)))
 (atom_ready : graph body (request_whnf Γ h) (Some h))
 (continued : graph body (request_whnf Γ (Ast.mkApps h (prefix ++ args))) result) :
 graph body (request_whnf Γ (Ast.mkApps source args)) result.
Proof. intros; eapply (template_generic_flat_application declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.


Lemma template_partial_fix_argument_prefix Γ ds idx pre arg suffix arg' fn
 (unfolded : template_unfold false ds idx = Some (#|pre|,fn))
 (relevant : template_fix_relevance ds idx = Some Relevant)
 (equal : template_partial_prefix declarations universes Γ arg arg') :
 template_partial_prefix declarations universes Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix)).
Proof. intros; eapply (template_generic_fix_argument_prefix declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.

Lemma template_partial_head_equal_fix_argument Γ ds idx pre arg suffix arg' fn
 (unfolded : template_unfold false ds idx = Some (#|pre|,fn))
 (relevant : template_fix_relevance ds idx = Some Relevant) :
 template_partial_head_equal Γ arg arg' ->
 template_partial_head_equal Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix)).
Proof. intros; eapply (template_generic_head_equal_fix_argument declarations universes (model := template_partial_local_model declarations universes)); eassumption. Qed.
End Congruence.
End TemplateConversionPartialCongruence.

(** * [TemplateConversionPartialTypes] *)
From MetaRocq.PCUIC Require PCUICEquality.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
Module TemplateConversionPartialTypes.
Arguments existT {A P}.
(** Dependent product progress for the partial checker, using the annotated
    checker's retained-certificate order and independently sorted operands. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICEquality.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
Import PCUICContextConversionTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionOrigins.TemplateConversionOriginProgress TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialOrder TemplateConversionComparisonRanks.TemplateConversionSingletonProgress TemplateConversionPartial PartialFixpointGraph TemplateConversionPartialGraph TemplateConversionPartialProgress PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder.
Import Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Products.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplatePartial.step declarations universes.

Definition template_partial_type_request (p : template_type_origin (Σ := Σ)) :=
 request_compare (trans_local p.(types_left).(problem_context))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)).

Definition template_partial_type_agreement (p : template_type_origin (Σ := Σ)) : Prop :=
 graph body (template_partial_type_request p)
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison p))).

(** The proof-side decision and the retained normal forms give exactly the
    same guard answer. This connects comparison agreement to head evaluation,
    where the singleton certificate records that answer. *)
Lemma template_partial_guard_answer Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison
   (template_partial_guard_origin wfΣ Γ A B s r
     (sq (C.deep_type_has_type Σ _ _ _ _ left))
     (sq (C.deep_type_has_type Σ _ _ _ _ right)))) = normal_form_eqb Σ n m.
Proof.
 pose proof (template_type_forms_verdict wfΣ hInj hNorm hComparison
   Γ A B n m s r left right) as verdict.
 destruct (template_type_origin_decide wfΣ hInj hNorm hComparison
   (template_partial_guard_origin wfΣ Γ A B s r
     (sq (C.deep_type_has_type Σ _ _ _ _ left))
     (sq (C.deep_type_has_type Σ _ _ _ _ right)))) as [yes|error no]; cbn.
 - symmetry. apply verdict. exact yes.
 - destruct (normal_form_eqb Σ n m) eqn:forms; [|reflexivity].
   exfalso. apply no, verdict. reflexivity.
Qed.

Theorem template_partial_retained_guard_progress Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r)
 (parent : template_task (Σ := Σ))
 (lower : certified_derivation_size _ left + certified_derivation_size _ right <
   template_task_certificate parent)
 (earlier : forall p, template_partial_obligation_lt
   (partial_comparison (simulation_types p)) (partial_evaluation parent) ->
   template_partial_type_agreement p) :
 graph body (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans A) (trans B)) (Some (normal_form_eqb Σ n m)).
Proof.
 pose (p := template_partial_guard_origin wfΣ Γ A B s r
   (sq (C.deep_type_has_type Σ _ _ _ _ left))
   (sq (C.deep_type_has_type Σ _ _ _ _ right))).
 pose proof (ready := earlier p (template_partial_guard_lower wfΣ Γ A B n m s r left right parent lower)).
 unfold template_partial_type_agreement in ready.
 rw (template_partial_guard_answer Γ A B n m s r left right) in ready.
 exact ready.
Qed.

(** Domain agreement justifies extending the two source contexts. Their
    domains and their sorting judgments need not be syntactically equal.
    A rejected domain comparison never asks for codomain progress. *)
Theorem template_partial_type_products_progress (parent : template_type_origin (Σ := Σ))
 na sa sb dom cod nb sa' sb' dom' cod'
 (left_shape : parent.(types_left).(problem_left) = tProd na sa sb dom cod)
 (right_shape : parent.(types_right).(problem_left) = tProd nb sa' sb' dom' cod')
 (supported : template_simulation_supported (simulation_types parent))
 (earlier : forall child,
   template_simulation_lt (simulation_types child) (simulation_types parent) ->
   template_partial_type_agreement child) :
 exists answer, graph body (template_partial_type_request parent) (Some answer).
Proof.
 unfold template_partial_type_request. rw left_shape right_shape /=.
 destruct (template_partial_shortcut (Ast.tProd na (trans dom) (trans cod))
   (Ast.tProd nb (trans dom') (trans cod'))) eqn:shortcut.
 - exists true. apply template_partial_compare_shortcut. exact shortcut.
 - destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:binders.
   2: { exists false. apply template_partial_compare_products; [exact shortcut|].
        rw binders. constructor. }
   pose proof (ReflectEq.eqb_eq _ _ binders) as annots.
   pose proof parent.(types_left).(problem_left_typed) as ht. rw left_shape in ht.
   pose proof parent.(types_right).(problem_left_typed) as hu. rw right_shape in hu.
   pose (qDL := template_type_self wfΣ _ dom sa (prod_domain (sq wfΣ) ht)).
   pose (qDR := template_type_self wfΣ _ dom' sa' (prod_domain (sq wfΣ) hu)).
   pose (domain_request := {| types_left := qDL; types_right := qDR;
     types_left_sort := sa; types_right_sort := sa'; types_left_kind := eq_refl;
     types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
     types_contexts := parent.(types_contexts) |}).
   pose (lower := template_type_product_select wfΣ hInj hNorm hComparison
     parent domain_request na sa sb dom cod nb sa' sb' dom' cod'
     left_shape right_shape supported (or_introl eq_refl) (or_introl eq_refl)).
   pose proof (domain_graph := earlier domain_request lower).
   unfold template_partial_type_agreement in domain_graph.
   destruct (template_type_origin_decide wfΣ hInj hNorm hComparison domain_request)
     as [domains|error rejected] eqn:decision.
   2: { exists false. apply template_partial_compare_products; [exact shortcut|].
        rw binders. apply template_partial_and_false, template_partial_compare.
        exact domain_graph. }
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
   pose (body_lower := template_type_product_select wfΣ hInj hNorm hComparison
     parent body_request na sa sb dom cod nb sa' sb' dom' cod'
     left_shape right_shape supported (or_intror eq_refl) (or_intror eq_refl)).
   pose proof (body_graph := earlier body_request body_lower).
   unfold template_partial_type_agreement in body_graph.
   exists (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison body_request)).
   apply template_partial_compare_products; [exact shortcut|]. rw binders.
   apply template_partial_and_true.
   + apply template_partial_compare. exact domain_graph.
   + apply template_partial_compare.
     rw -(trans_local_assumption na sa dom parent.(types_left).(problem_context)).
     exact body_graph.
Qed.
End Products.
End TemplateConversionPartialTypes.

(** * [TemplateConversionPartialSingleton] *)
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionAgreements PCUICCertifiedHeadComputation.
Module TemplateConversionPartialSingleton.
Arguments existT {A P}.
(** Singleton reduction follows the same retained comparison as the annotated
    rule. Rejection never evaluates the scrutinee or the branch reduct. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICDeepNormal PCUICNormalCertificate PCUICComputationalNormalCertification PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation PCUICSafeConversionComplete TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionPartial PartialFixpointGraph TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialOrder TemplateConversionPartialTypes TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins PCUICCertifiedComparisonOrder PCUICCertifiedHeadComputation TemplateConversionHeadRanks.TemplateConversionHeadOrder.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Section Simulation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Context `{model : template_local_model declarations universes}.

Theorem template_partial_singleton_simulation Γ ci p c brs T
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T) guard result
 (compared : template_local_call (request_compare (trans_local (D.ic_context d))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (D.ic_left d)) (trans (D.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true -> template_local_call
   (request_whnf (trans_local Γ) (trans (D.ic_reduct d))) (Some result)) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl) && guard) eqn:answer.
 - apply Bool.andb_true_iff in answer as [fields accepted].
   subst guard.
   destruct (eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))) eqn:same.
   + change (eqb (trans (D.ic_reduct d)) (trans (tCase ci p c brs)) = true) in same.
     apply ReflectEq.eqb_eq in same. rw -same. exact (continued eq_refl).
   +
     apply template_generic_whnf_case.
     destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
       as [rawmd [rawid [[block metadata] lookup]]].
     pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
     unfold TemplatePartial.p_case_step.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(D.ic_relevance)
       (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
       d.(D.ic_one_constructor) raw_branches (template_singleton_permission d rawid metadata).
     cbn [map Ast.pinvert TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rw (template_singleton_motive_application wfΣ d typed block metadata).
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch].
     rw (template_singleton_branch_application wfΣ d typed block metadata).
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     eapply template_generic_bind.
     * apply template_generic_compare.
       rw -(template_singleton_context_trans d) trans_local_length -trans_lift.
       exact compared.
     * rw template_constructor_proof_fields fields. cbn.
       unfold TemplatePartial.p_singleton_finish.
       cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
       destruct (template_singleton_reduct_trans d) as [values [computed reduct]].
       rw trans_local_length in computed.
       rw trans_local_length computed reduct.
       change (eqb_template_term (trans (D.ic_reduct d))
         (Ast.tCase ci (template_erased_predicate p) (trans c)
           (map template_erased_branch brs)) = false) in same.
       rw raw_branches in same.
       rw same. apply template_generic_head. exact (continued eq_refl).
 - apply template_generic_whnf_case.
   destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
     as [rawmd [rawid [[block metadata] lookup]]].
   pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(D.ic_relevance)
     (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
     d.(D.ic_one_constructor) raw_branches (template_singleton_permission d rawid metadata).
   cbn [map Ast.pinvert TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw (template_singleton_motive_application wfΣ d typed block metadata).
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch].
   rw (template_singleton_branch_application wfΣ d typed block metadata).
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   eapply template_generic_bind.
   + apply template_generic_compare.
     rw -(template_singleton_context_trans d) trans_local_length -trans_lift.
     exact compared.
   + rw template_constructor_proof_fields answer.
     pose proof (shape := f_equal trans
       (f_equal (fun branches => tCase ci p c branches) d.(D.ic_one_branch))).
     rw shape. template_local_constructor.
Qed.

Corollary template_partial_certified_singleton Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) guard result
 (compared : template_local_call (request_compare (trans_local (C.ic_context d))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (C.ic_left d)) (trans (C.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(C.ic_cdecl) && guard = true -> template_local_call
   (request_whnf (trans_local Γ) (trans (C.ic_reduct d))) (Some result)) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (if constructor_fields_are_proofs d.(C.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 exact (template_partial_singleton_simulation Γ ci p c brs _
   (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing)
   guard result compared continued).
Qed.
Section Ranked.
Context (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Let local_type_agreement (p : template_type_origin (Σ := Σ)) : Prop :=
 template_local_call (template_partial_type_request p)
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison p))).

Theorem template_partial_ranked_singleton_step Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) w (rest : C.whred Σ Γ (C.ic_reduct d) w)
 (stop : C.whnf Σ Γ w) :
 let parent := task_head Γ (tCase ci p c brs)
   {| head_task_end := w; head_task_red := C.dn_red_step Σ Γ _ _ w
      (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest;
      head_task_stop := stop |} in
 (forall child, template_partial_obligation_lt
    (partial_comparison (simulation_types child)) (partial_evaluation parent) ->
    local_type_agreement child) ->
 (forall Δ t (query : template_head_task (Σ := Σ) Δ t),
    template_partial_obligation_lt (partial_evaluation (task_head Δ t query))
      (partial_evaluation parent) ->
    forall A, typing Σ Δ t A -> template_local_call (request_whnf (trans_local Δ) (trans t))
      (Some (trans query.(head_task_end)))) ->
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs))) (Some (trans w)).
Proof.
 cbn zeta. intros earlier_comparisons earlier_heads.
 pose proof (compared := earlier_comparisons _
   (template_partial_step_guard_lower wfΣ Γ ci p c brs d nl nr left right equal w rest stop)).
 unfold local_type_agreement in compared.
 rw (template_partial_guard_answer wfΣ hInj hNorm hComparison _ _ _ _ _ _ _ left right)
   (normal_case_guard_comparison _ _ _ _ equal) in compared.
 replace (Some (trans w)) with
   (if constructor_fields_are_proofs d.(C.ic_cdecl) && true then Some (trans w)
    else Some (trans (tCase ci p c brs)))
   by (rw (normal_case_guard_fields _ _ _ _ equal); reflexivity).
 apply (template_partial_certified_singleton Γ ci p c brs d true (trans w) compared).
 intro accepted.
 pose (query := ({| head_task_end := w; head_task_red := rest; head_task_stop := stop |}
   : template_head_task (Σ := Σ) Γ (C.ic_reduct d))).
 eapply (earlier_heads Γ (C.ic_reduct d) query).
 - apply template_partial_evaluation_lower, template_head_reduct_smaller.
 - exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison d.(C.ic_case_typing)
     (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal)).
Qed.

Theorem template_partial_ranked_singleton_stop Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
 (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs)) :
 let parent := task_head Γ (tCase ci p c brs)
   {| head_task_end := tCase ci p c brs; head_task_red := red;
      head_task_stop := C.dn_whnf_ne Σ Γ _
        (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) |} in
 (forall child, template_partial_obligation_lt
    (partial_comparison (simulation_types child)) (partial_evaluation parent) ->
    local_type_agreement child) ->
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (Some (trans (tCase ci p c brs))).
Proof.
 cbn zeta. intro earlier.
 pose proof (compared := earlier _
   (template_partial_stuck_guard_lower wfΣ Γ ci p c brs d nl nr left right different red)).
 unfold local_type_agreement in compared.
 rw (template_partial_guard_answer wfΣ hInj hNorm hComparison _ _ _ _ _ _ _ left right) in compared.
 pose proof (run := template_partial_certified_singleton Γ ci p c brs d
   (normal_form_eqb Σ nl nr) (trans (tCase ci p c brs)) compared
   ltac:(intro accepted; change (normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) in accepted;
     rw different in accepted; discriminate)).
 now destruct (constructor_fields_are_proofs d.(C.ic_cdecl) && normal_form_eqb Σ nl nr) in run.
Qed.
End Ranked.
End Simulation.
End TemplateConversionPartialSingleton.

(** * [TemplateConversionPartialEndpoint] *)
From MetaRocq.PCUIC Require PCUICAnnotatedSpine.
Module TemplateConversionPartialEndpoint.
Arguments existT {A P}.
(** Certified weak-head endpoints execute directly in the partial checker.
    Singleton guards use smaller retained comparison certificates. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICAnnotatedSpine PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICComputationalNormalSound PCUICNormalSound PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionSimulations.TemplateConversionApplication TemplateConversionFoundations.TemplateConversionCase TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionTypeHeadShape TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialSingleton TemplateConversionPartialOrder TemplateConversionPartialTypes TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialSimulation TemplateConversionPartialPrefixes TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionHeadRanks.TemplateConversionRank PCUICCertifiedComparisonOrder PartialFixpointGraph TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Raw.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_ordinary_spine Γ h args
 (ordinary : match h with Ast.tApp _ _ | Ast.tLambda _ _ _ | Ast.tFix _ _ => False | _ => True end)
 (bare : template_local_call (request_whnf Γ h) (Some h)) :
 template_local_call (request_whnf Γ (Ast.mkApps h args)) (Some (Ast.mkApps h args)).
Proof.
 destruct args as [|a args]; [exact bare|].
 destruct h; try contradiction.
 all: eapply template_generic_whnf_application with (prefix := []);
   [exact bare|reflexivity|apply template_generic_application_blocked; exact I].
Qed.

Lemma template_partial_fix_spine_stop Γ ds idx args
 (continued : template_local_exec (TemplatePartial.p_application_step Γ (Ast.tFix ds idx) args)
   (Some (Ast.mkApps (Ast.tFix ds idx) args))) :
 template_local_call (request_whnf Γ (Ast.mkApps (Ast.tFix ds idx) args))
   (Some (Ast.mkApps (Ast.tFix ds idx) args)).
Proof.
 destruct args as [|a args]; [apply template_generic_whnf_leaf; exact I|].
 eapply template_generic_whnf_application with (prefix := []).
 - apply template_generic_whnf_leaf. exact I.
 - reflexivity.
 - exact continued.
Qed.
End Raw.

Section Endpoints.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Context `{model : template_local_model declarations universes}.

Definition template_partial_endpoint_guards bound : Prop :=
 forall Γ A B n m s
   (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m s),
   csize left + csize right < bound ->
   template_local_call (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans A) (trans B)) (Some (normal_form_eqb Σ n m)).

Lemma template_partial_endpoint_guards_weaken small large : small <= large ->
 template_partial_endpoint_guards large -> template_partial_endpoint_guards small.
Proof. intros bounded ready Γ A B n m s left right lower.
 apply (ready Γ A B n m s left right). lia. Qed.

Definition template_partial_neutral_endpoint Γ t : Prop :=
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t)) /\
 (C.isFixApp t = false -> forall args,
   template_local_call (request_whnf (trans_local Γ) (Ast.mkApps (trans t) args))
     (Some (Ast.mkApps (trans t) args))).

Lemma template_partial_endpoint_ordinary Γ t
 (ordinary : match trans t with Ast.tApp _ _ | Ast.tLambda _ _ _ | Ast.tFix _ _ => False | _ => True end)
 (bare : template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t))) :
 template_partial_neutral_endpoint Γ t.
Proof.
 split; [exact bare|]. intros nonfix args.
 exact (template_partial_ordinary_spine declarations universes _ _ _ ordinary bare).
Qed.

Lemma template_partial_endpoint_fix Γ ds idx args
 (bare : template_local_call (request_whnf (trans_local Γ) (trans (mkApps (tFix ds idx) args)))
   (Some (trans (mkApps (tFix ds idx) args)))) :
 template_partial_neutral_endpoint Γ (mkApps (tFix ds idx) args).
Proof.
 split; [exact bare|]. unfold C.isFixApp. rw head_mkApps. discriminate.
Qed.

Definition template_partial_neutral_endpoint_statement j (cert : C.certified_derivation Σ j) : Prop :=
 match j as j0 return C.certified_derivation Σ j0 -> Prop with
 | C.nj_whne Γ t => fun cert => template_partial_endpoint_guards (csize cert) ->
     forall T, typing Σ Γ t T -> template_partial_neutral_endpoint Γ t
 | _ => fun _ => True
 end cert.

Theorem template_partial_certified_neutral_endpoint j (cert : C.certified_derivation Σ j) :
 template_partial_neutral_endpoint_statement j cert.
Proof.
 induction cert; cbn [template_partial_neutral_endpoint_statement] in *; try exact I.
 - intros ready T typed. clear ready. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   apply template_generic_whnf_assumption with (d := trans_decl decl).
   + unfold trans_local. now rw nth_error_map selected.
   + change (option_map trans decl.(decl_body) = None). now rw empty.
 - intros ready T typed. apply template_partial_endpoint_ordinary; [exact I|].
   apply template_generic_whnf_axiom with (cb := trans_constant_body decl).
   + exact (template_declared_constant wfΣ translated c decl d).
   + change (option_map trans decl.(cst_body) = None). now rw e.
 - intros ready T typed.
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   destruct (IHcert child_ready _ function) as [bare spine].
   change (template_partial_neutral_endpoint Γ (mkApps f [mk_app_annot na sA sB A B a])).
   unfold template_partial_neutral_endpoint. rw trans_mkApps. cbn [map aa_arg]. split.
   + exact (spine e [trans a]).
   + intros nonfix args. rw AstUtils.mkApps_app. exact (spine e (trans a :: args)).
 - intros ready U typed. apply template_partial_endpoint_ordinary; [exact I|].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   pose proof (bare := proj1 (IHcert child_ready T t)).
   destruct (template_declared_inductive wfΣ translated d)
     as [rawmd [rawid [[block raw] lookup]]].
   apply template_generic_whnf_case.
   pose proof (shape := template_certified_neutral_type_head _ _ cert).
   unfold template_supported_type_head in shape.
   destruct (AstUtils.decompose_app (trans c)) as [h args] eqn:parts.
   eapply template_generic_case_stuck; [exact lookup| |exact bare|exact parts|].
   + rw (template_translated_relevance _ _ _ _ _ _ raw). exact e.
   + destruct h; try contradiction; exact I.
 - intros ready T typed. apply template_partial_endpoint_ordinary; [exact I|].
   pose proof (compared := ready _ _ _ _ _ _ cert1 cert2
     ltac:(change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2)); lia)).
   pose proof (run := template_partial_certified_singleton wfΣ translated Γ ci p c brs d _
     (trans (tCase ci p c brs)) compared
     ltac:(intro accepted; unfold normal_case_guard in e; congruence)).
   unfold normal_case_guard in e. now rw e in run.
 - intros ready T typed. subst brs. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (template_declared_inductive wfΣ translated d)
     as [rawmd [rawid [[block raw] lookup]]].
   apply template_generic_whnf_case.
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ raw) e.
   assert (empty : rawid.(Ast.Env.ind_ctors) = []).
   { rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) e0. reflexivity. }
   rw empty. template_local_constructor.
 - intros ready T typed. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (annotated_projection_inversion typed)
     as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   pose proof (bare := proj1 (IHcert child_ready _ scrutinee)).
   eapply template_generic_whnf_projection; [exact bare|].
   pose proof (shape := template_certified_neutral_type_head _ _ cert).
   unfold template_supported_type_head in shape.
   destruct (AstUtils.decompose_app (trans c)) as [h args] eqn:parts.
   eapply template_generic_projection_stuck; [exact parts|].
   destruct h; try contradiction; exact I.
 - intros ready T typed.
   change (template_partial_neutral_endpoint Γ (mkApps (tFix mfix idx) [])).
   apply template_partial_endpoint_fix. apply template_generic_whnf_leaf. exact I.
 - intros ready T typed. apply template_partial_endpoint_fix. rw trans_mkApps.
   apply template_partial_fix_spine_stop.
   apply template_generic_application_fix_short with (rarg := narg) (value := trans fn).
   + rw trans_unfold_fix e. reflexivity.
   + rw -map_map nth_error_map e0. reflexivity.
 - intros ready T typed.
   change (template_partial_endpoint_guards (S (csize cert))) in ready.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj typed e selected argument sorted).
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   apply template_partial_endpoint_fix. rw trans_mkApps. apply template_partial_fix_spine_stop.
   assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans annot.(aa_arg))).
   { now rw nth_error_map selected. }
   destruct (relevance_of_sort annot.(aa_sdom)).
   + pose proof (bare := proj1 (IHcert child_ready _ argument)).
     pose proof (shape := template_certified_neutral_type_head _ _ cert).
     unfold template_supported_type_head in shape.
     destruct (AstUtils.decompose_app (trans annot.(aa_arg))) as [h fields] eqn:parts.
     rw parts in shape. cbn [fst] in shape.
     assert (blocked : template_local_exec
       (TemplatePartial.p_application_step (trans_local Γ)
         (Ast.tFix (map template_erased_definition mfix) idx)
         (map (fun a => trans a.(aa_arg)) args))
       (Some (Ast.mkApps (Ast.tFix (map template_erased_definition mfix) idx)
         (firstn narg (map (fun a => trans a.(aa_arg)) args) ++ trans annot.(aa_arg) ::
           skipn (S narg) (map (fun a => trans a.(aa_arg)) args))))).
     { eapply template_generic_application_fix_stuck.
       - rw trans_unfold_fix e. reflexivity.
       - exact raw_selected.
       - exact relevance.
       - exact bare.
       - exact parts.
       - destruct h; try contradiction; exact I. }
     rw -(template_spine_selected_split _ _ _ raw_selected) in blocked. exact blocked.
   + eapply template_generic_application_fix_irrelevant; [|exact raw_selected|exact relevance].
     rw trans_unfold_fix e. reflexivity.
 - intros ready T typed. apply template_partial_endpoint_fix. rw trans_mkApps.
   apply template_partial_fix_spine_stop.
   eapply template_generic_application_fix_irrelevant.
   + rw trans_unfold_fix e. reflexivity.
   + now rw nth_error_map e0.
   + exact (template_typed_fix_relevance wfΣ hInj typed e e0 t i).
Qed.

Theorem template_partial_certified_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
 (ready : template_partial_endpoint_guards (S (csize normal))) T
 (typed : typing Σ Γ t T) :
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t)).
Proof.
 depelim normal.
 all: try solve [apply template_generic_whnf_leaf; exact I].
 - assert (child_ready : template_partial_endpoint_guards (csize normal)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize normal <= S (S (csize normal))). lia. }
   exact (proj1 (template_partial_certified_neutral_endpoint _ normal child_ready T typed)).
 - apply template_generic_whnf_atomic_spine. exact I.
 - apply template_generic_whnf_atomic_spine. exact I.
 - rw trans_mkApps. apply template_generic_whnf_atomic_spine. exact I.
Qed.

Corollary template_partial_contracted_endpoint Γ t u
 (trace : template_head_contractions Σ Γ t u) (normal : C.whnf Σ Γ u)
 (ready : template_partial_endpoint_guards (S (csize normal))) T
 (typed : typing Σ Γ u T) :
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans u)).
Proof.
 apply (template_partial_contractions_prefix wfΣ translated universes Γ t u trace).
 exact (template_partial_certified_whnf_endpoint Γ u normal ready T typed).
Qed.
End Endpoints.

Section SharedOrder.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplatePartial.step declarations universes.

(** This is the endpoint branch of the joint accessibility induction.
    Its only recursive calls compare the two types retained by a guard. *)
Theorem template_partial_whnf_endpoint_shared Γ t (normal : C.whnf Σ Γ t)
 (earlier : forall child,
   template_partial_obligation_lt
     (partial_comparison (simulation_types child))
     (partial_evaluation (task_head Γ t
       {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t; head_task_stop := normal |})) ->
   template_partial_type_agreement wfΣ hInj hNorm hComparison declarations child)
 T (typed : typing Σ Γ t T) :
 graph body (request_whnf (trans_local Γ) (trans t)) (Some (trans t)).
Proof.
 eapply (template_partial_certified_whnf_endpoint wfΣ hInj translated (model := template_partial_local_model declarations universes) Γ t normal); [|exact typed].
 intros Δ A B n m s left right lower.
 apply (template_partial_retained_guard_progress wfΣ hInj hNorm hComparison declarations
   Δ A B n m s s left right
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}) lower earlier).
Qed.
End SharedOrder.
End TemplateConversionPartialEndpoint.

(** * [TemplateConversionPartialIota] *)
From MetaRocq.PCUIC Require PCUICCtxInst PCUICUnivSubst PCUICBranchInstantiation.
From MetaRocq.SafeChecker Require TemplateMetadataCompleteness.
Module TemplateConversionPartialIota.
Arguments existT {A P}.
(** Relevant iota follows translated constructor and branch metadata. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICGlobalEnv PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICEquality PCUICCtxInst PCUICUnivSubst PCUICBranchInstantiation.
Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialSimulation TemplateConversionFoundations.TemplateConversionTranslation TemplateMetadataCompleteness PartialFixpointGraph TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Iota.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_iota Γ ci p c brs md id cd br k inst args result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
 (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (instances : universes.(template_instance_compare) inst p.(puinst) = Some true)
 (exposed : template_local_call (request_whnf (trans_local Γ) (trans c))
   (Some (trans (tConstruct ci.(ci_ind) k inst args))))
 (reduced : template_local_call (request_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) result) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs))) result.
Proof.
 destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block raw] lookup]]].
 apply template_generic_whnf_case.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw lookup (template_translated_relevance _ _ _ _ _ _ raw) relevant.
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 cbn [trans]. rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
 cbn [template_erased_predicate]. rw ReflectEq.eqb_refl.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw instances nth_error_map branch /=.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) nth_error_map constructor /=.
 rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape) -map_skipn.
 destruct (template_iota_substitution ci.(ci_npar) p br args arity) as [values [computed reduct]].
 rw computed /= reduct. apply template_generic_head. exact reduced.
Qed.

Theorem template_partial_typed_iota
 {Γ ci p brs md id br k inst args T} result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T)
 (instances : universes.(template_instance_compare) inst p.(puinst) = Some true)
 (reduced : template_local_call (request_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) result) :
 template_local_call (request_whnf (trans_local Γ)
   (trans (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs))) result.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof actual as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 destruct (inversion_tConstruct_decl scrutinee) as [md0 [id0 [cd [constructor consistent0]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof (proj1 constructor) as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 pose proof (parameters := template_case_parameters wfΣ declared side).
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
 { destruct side. assumption. }
 destruct branches as [size branches].
 pose proof (shape := (All2i_nth_error branches (proj2 constructor) branch).1).
 eapply template_partial_iota; [exact declared|exact relevant|exact (proj2 constructor)|exact branch|
   exact shape|exact consistent|exact parameters|exact arity|exact instances| |exact reduced].
 apply template_partial_simulate_constructor.
Qed.
End Iota.
End TemplateConversionPartialIota.

(** * [TemplateConversionPartialHeadProgress] *)
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance TemplateFixpointCompleteness.
Module TemplateConversionPartialHeadProgress.
Arguments existT {A P}.
(** Runtime progress rules for the shared certificate order.

    The premise [earlier] is the induction hypothesis for strictly smaller
    tasks, not a global termination assumption. In particular singleton
    guards use exactly the two certificates retained by their caller. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionComparisonRanks.TemplateConversionSingletonProgress TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionVerdicts.TemplateConversionReaderProgress TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionFixProgress TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionEnvironment PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionSpine TemplateConversionVerdicts.TemplateConversionWhnfApplication TemplateConversionHeadRanks.TemplateConversionCongruenceProgress TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionApplication TemplateMetadataCompleteness TemplateFixpointCompleteness TemplateConversionComparisonRanks.TemplateConversionRankProgress TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialCongruence TemplateConversionPartialEndpoint TemplateConversionPartialOrder TemplateConversionPartialReduction TemplateConversionPartialSimulation TemplateConversionPartialIota TemplateConversionPartialSingleton PartialFixpointGraph TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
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
End TemplateConversionPartialHeadProgress.

Export TemplateConversionPartialOrder TemplateConversionPartialGraph TemplateConversionPartialInference TemplateConversionPartialReduction TemplateConversionPartialPrefixes TemplateConversionPartialSimulation TemplateConversionPartialReader TemplateConversionPartialProgress TemplateConversionPartialReaderProgress TemplateConversionPartialCongruence TemplateConversionPartialTypes TemplateConversionPartialSingleton TemplateConversionPartialEndpoint TemplateConversionPartialIota TemplateConversionPartialHeadProgress.
