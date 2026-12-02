(* Distributed under the terms of the MIT license. *)
(** The partial checker's order, graph, simulation and progress.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionPartialOrder] *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalSound PCUICErasureDeterminism.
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
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.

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

Definition template_partial_evidence := (list (@comparison_certificate cf gc Σ) * nat)%type.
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
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A guard compares two independently sorted types. The common context does
    not require their sorts to agree before the comparison has accepted. *)
Definition template_partial_guard_origin Γ A B s r
 (left : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) (right : ∥ Σ ⨾ Γ ⊢ B : tSort r ∥) :
 template_type_origin (Σ := Σ).
Proof.
 refine {| types_left := template_type_self wfΣ Γ A s left;
   types_right := template_type_self wfΣ Γ B r right;
   types_left_sort := s; types_right_sort := r;
   types_left_kind := eq_refl; types_right_kind := eq_refl;
   types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := _ |}.
 destruct left as [typed]. exact (sq (PCUICSafeConversionElChains.ctx_moves_refl (typing_wf_local typed))).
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
 (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true)
 nparams (params : C.deep_args Σ Γ (p.(pparams) ++ p.(pindices))
   (List.rev (ind_telescope d.(C.ic_mdecl) d.(C.ic_idecl) p.(puinst))) nparams)
 w (rest : C.whred Σ Γ (C.ic_reduct d) w)
 (stop : C.whnf Σ Γ w) :
 template_partial_obligation_lt
   (partial_comparison (simulation_types (template_partial_guard_origin
     (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort) d.(C.ic_sort)
     (sq (C.deep_type_has_type Σ _ _ _ _ left)) (sq (C.deep_type_has_type Σ _ _ _ _ right)))))
   (partial_evaluation (task_head Γ (tCase ci p c brs)
     {| head_task_end := w; head_task_red := C.dn_red_step Σ Γ _ _ w
       (C.dn_iota_irrel Σ Γ ci p c brs d nl nr nparams left right equal params) rest; head_task_stop := stop |})).
Proof.
 apply template_partial_guard_lower.
 change (certified_derivation_size _ left + certified_derivation_size _ right <
   S (S (certified_derivation_size _ left + certified_derivation_size _ right +
     certified_derivation_size _ params) +
     certified_derivation_size _ rest) + certified_derivation_size _ stop). lia.
Qed.

Lemma template_partial_stuck_guard_lower Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
 nparams (params : C.deep_args Σ Γ (p.(pparams) ++ p.(pindices))
   (List.rev (ind_telescope d.(C.ic_mdecl) d.(C.ic_idecl) p.(puinst))) nparams)
 (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs)) :
 template_partial_obligation_lt
   (partial_comparison (simulation_types (template_partial_guard_origin
     (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort) d.(C.ic_sort)
     (sq (C.deep_type_has_type Σ _ _ _ _ left)) (sq (C.deep_type_has_type Σ _ _ _ _ right)))))
   (partial_evaluation (task_head Γ (tCase ci p c brs)
     {| head_task_end := tCase ci p c brs; head_task_red := red;
        head_task_stop := C.dn_whnf_ne Σ Γ _
          (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr nparams left right different params) |})).
Proof.
 apply template_partial_guard_lower.
 change (certified_derivation_size _ left + certified_derivation_size _ right <
   certified_derivation_size _ red +
     S (S (certified_derivation_size _ left + certified_derivation_size _ right
       + certified_derivation_size _ params))). lia.
Qed.
End Guards.
End TemplateConversionPartialOrder.

(** * [TemplateConversionPartialGraph] *)
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Partial Require Partial PFix.
From Equations Require Equations.
Module TemplateConversionPartialGraph.
Arguments existT {A P}.
(** Compositional execution rules for the direct partial Template checker. *)
Import TemplateConversion TemplateConversionPartial PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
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

Lemma template_generic_compare Γ A s t u result :
 template_local_call (request_compare Γ A s t u) result -> exec (TemplatePartial.compare Γ A s t u) result.
Proof. exact (template_generic_call (request_compare Γ A s t u) result). Qed.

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

Lemma template_generic_whnf_let Γ na value A t result :
 template_local_call (request_whnf Γ (Ast.subst0 [value] t)) result ->
 template_local_call (request_whnf Γ (Ast.tLetIn na value A t)) result.
Proof.
 intro child. template_local_execution.
 change (exec (TemplatePartial.call_whnf Γ (Ast.subst0 [value] t)) result).
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_string Γ n p x result :
 template_local_call (request_whnf Γ x) result ->
 template_local_call (request_whnf Γ (Ast.tStr n p x)) result.
Proof.
 intro child. template_local_execution.
 change (exec (TemplatePartial.call_whnf Γ x) result).
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_application Γ f args head prefix h result :
 template_local_call (request_whnf Γ f) (Some h) ->
 AstUtils.decompose_app h = (head, prefix) ->
 exec (TemplatePartial.p_application_step Σ universes Γ head (prefix ++ args)) result ->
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

Lemma template_generic_whnf_lambda Γ na A t :
 template_local_call (request_whnf Γ (Ast.tLambda na A t)) (Some (Ast.tLambda na A t)).
Proof.
 template_local_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tLambda na A t)) (Some (Ast.tLambda na A t))).
 cbn [TemplatePartial.whnf_step]. template_local_constructor.
Qed.

(** One application step of a lambda to a nonempty spine is one
    multi-argument beta step. *)
Lemma template_generic_whnf_beta Γ na A t a args result :
 template_local_call (request_whnf Γ (TemplateBetaSpine.beta_spine a [] t args)) result <->
 template_local_call (request_whnf Γ (Ast.tApp (Ast.tLambda na A t) (a :: args))) result.
Proof.
 split.
 - intro child. eapply template_generic_whnf_application;
     [apply template_generic_whnf_lambda|reflexivity|].
   apply template_generic_head. exact child.
 - intro execution. template_local_unfold execution.
   change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tApp (Ast.tLambda na A t) (a :: args))) result) in execution.
   cbn [TemplatePartial.whnf_step] in execution.
   destruct (template_generic_bind_inv _ _ _ execution) as [[head _]|[h [head rest]]];
     apply template_generic_head_inv in head;
     pose proof (template_local_functional _ _ _ head (template_generic_whnf_lambda Γ na A t)) as same;
     [discriminate same|].
   injection same as ->. apply template_generic_head_inv. exact rest.
Qed.

(** Multi-argument beta agrees with iterated single-argument beta for weak
    head evaluation, the earlier arguments being in application normal
    form. *)
Lemma template_generic_whnf_beta_spine Γ args : forall a older t result,
 List.map (Ast.subst [] 0) older = older ->
 template_local_call (request_whnf Γ (TemplateBetaSpine.beta_spine a older t args)) result <->
 template_local_call (request_whnf Γ (Ast.mkApps (Ast.subst (a :: older) 0 t) args)) result.
Proof.
 induction args as [|c args IH]; intros a older t result normal.
 - destruct t; reflexivity.
 - assert (lambda_or_other : (exists na A u, t = Ast.tLambda na A u) \/ (forall na A u, t <> Ast.tLambda na A u)).
   { destruct t as [ | | | | | | na A u | | | | | | | | | | | | | | | ];
     first [left; now do 3 eexists|right; intros; discriminate]. }
   destruct lambda_or_other as [[na [A [t' ->]]]|other]; cycle 1.
   { rw (TemplateBetaSpine.beta_spine_cons_other a older t c args other).
     destruct (Ast.subst (a :: older) 0 t) as [ | | | | | | na A u | | | | | | | | | | | | | | | ];
       try reflexivity.
     cbn [Ast.mkApps]. rw -template_generic_whnf_beta. reflexivity. }
   rename t' into t.
   change (Ast.mkApps (Ast.subst (a :: older) 0 (Ast.tLambda na A t)) (c :: args)) with
     (Ast.tApp (Ast.tLambda na (Ast.subst (a :: older) 0 A) (Ast.subst (a :: older) 1 t)) (c :: args)).
   rw -template_generic_whnf_beta.
   change (TemplateBetaSpine.beta_spine a older (Ast.tLambda na A t) (c :: args)) with
     (TemplateBetaSpine.beta_spine c (Ast.subst [] 0 a :: older) t args).
   rw IH; [cbn; rw TemplateBetaSpine.beta_norm_idem normal; reflexivity|].
   rw IH; [reflexivity|].
   rw (TemplateBetaSpine.beta_subst_subst [c] (a :: older) 0 1 t eq_refl).
   cbn [app List.map]. rw normal. reflexivity.
Qed.

(** The same agreement under further pending arguments. *)
Lemma template_generic_whnf_beta_spine_app Γ args extra : forall a older t result,
 List.map (Ast.subst [] 0) older = older ->
 template_local_call (request_whnf Γ (Ast.mkApps (TemplateBetaSpine.beta_spine a older t args) extra)) result <->
 template_local_call (request_whnf Γ (Ast.mkApps (Ast.subst (a :: older) 0 t) (args ++ extra))) result.
Proof.
 induction args as [|c args IH]; intros a older t result normal.
 - destruct t; reflexivity.
 - assert (lambda_or_other : (exists na A u, t = Ast.tLambda na A u) \/ (forall na A u, t <> Ast.tLambda na A u)).
   { destruct t as [ | | | | | | na A u | | | | | | | | | | | | | | | ];
     first [left; now do 3 eexists|right; intros; discriminate]. }
   destruct lambda_or_other as [[na [A [t' ->]]]|other]; cycle 1.
   { rw (TemplateBetaSpine.beta_spine_cons_other a older t c args other).
     destruct (Ast.subst (a :: older) 0 t) as [ | | | | | | na A u | | | | | | | | | | | | | | | ];
       try (rw -AstUtils.mkApps_app; reflexivity).
     rw (IH c [] u result eq_refl).
     change (Ast.mkApps (Ast.tLambda na A u) ((c :: args) ++ extra)) with
       (Ast.tApp (Ast.tLambda na A u) (c :: args ++ extra)).
     rw -template_generic_whnf_beta.
     rw template_generic_whnf_beta_spine; reflexivity. }
   rename t' into t.
   change (Ast.mkApps (Ast.subst (a :: older) 0 (Ast.tLambda na A t)) ((c :: args) ++ extra)) with
     (Ast.tApp (Ast.tLambda na (Ast.subst (a :: older) 0 A) (Ast.subst (a :: older) 1 t)) (c :: args ++ extra)).
   rw -template_generic_whnf_beta.
   change (TemplateBetaSpine.beta_spine a older (Ast.tLambda na A t) (c :: args)) with
     (TemplateBetaSpine.beta_spine c (Ast.subst [] 0 a :: older) t args).
   rw IH; [cbn; rw TemplateBetaSpine.beta_norm_idem normal; reflexivity|].
   rw template_generic_whnf_beta_spine; [reflexivity|].
   rw (TemplateBetaSpine.beta_subst_subst [c] (a :: older) 0 1 t eq_refl).
   cbn [app List.map]. rw normal. reflexivity.
Qed.

Lemma template_generic_application_beta Γ na A t a args result :
 template_local_call (request_whnf Γ (Ast.mkApps (Ast.subst0 [a] t) args)) result ->
 exec (TemplatePartial.p_application_step Σ universes Γ (Ast.tLambda na A t) (a :: args)) result.
Proof.
 intro child. apply template_generic_head.
 apply (proj2 (template_generic_whnf_beta_spine Γ args a [] t result eq_refl)). exact child.
Qed.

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

(** * Lifts inside spines: an answer of the head is stable under a longer spine.
    The proof is by induction on calls, through the induction principle of the
    model contract. *)

(** ** Head reduction commutes with a trailing spine

    A call that exposes a head keeps its answer when both sides receive
    further arguments. The proof is by induction on calls, through the
    induction principle of the local model. *)
Local Abbreviation exec_with P := (template_exec_with template_local_call P).

Lemma template_exec_with_inv P X (tree : orec template_request template_response X) y :
 exec_with P tree y ->
 match tree with
 | o_ret x => x = y
 | o_grd G k => exists h, exec_with P (k h) y
 | o_rec q k => exists x, template_local_call q x /\ P q x /\ exec_with P (k x) y
 end.
Proof. intro execution. destruct execution; eauto. Qed.

Lemma template_exec_with_exec P X (tree : orec template_request template_response X) y :
 exec_with P tree y -> exec tree y.
Proof.
 intro execution. induction execution.
 - apply template_local_ret.
 - eapply template_local_grd. exact IHexecution.
 - eapply template_local_rec; eassumption.
Qed.

Lemma template_exec_with_bind_inv P X Y (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) y :
 exec_with P (orec_bind tree k) y ->
 exists x, exec_with P tree x /\ exec_with P (k x) y.
Proof.
 induction tree as [x | G next ih | q next ih]; cbn; intro execution.
 - exists x. split; [constructor|exact execution].
 - destruct (template_exec_with_inv P _ _ _ execution) as [h rest].
   destruct (ih h rest) as [x [first last]]. exists x. split; [|exact last].
   econstructor. exact first.
 - destruct (template_exec_with_inv P _ _ _ execution) as [v [called [holds rest]]].
   destruct (ih v rest) as [x [first last]]. exists x. split; [|exact last].
   econstructor; eassumption.
Qed.

Lemma template_exec_with_action_inv P X Y (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) y :
 exec_with P (TemplatePartial.action_bind tree k) y ->
 (exec_with P tree None /\ y = None) \/
 exists x, exec_with P tree (Some x) /\ exec_with P (k x) y.
Proof.
 intro execution.
 destruct (template_exec_with_bind_inv P _ _ tree _ y execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|]. symmetry. exact (template_exec_with_inv P _ _ _ last).
Qed.

Lemma template_exec_with_head_inv P Γ t y :
 exec_with P (TemplatePartial.call_whnf Γ t) y ->
 template_local_call (request_whnf Γ t) y /\ P (request_whnf Γ t) y.
Proof.
 intro execution.
 destruct (template_exec_with_inv P _ _ _ execution) as [v [called [holds rest]]].
 pose proof (same := template_exec_with_inv P _ _ _ rest). cbn in same. subst y.
 exact (conj called holds).
Qed.

Definition template_whnf_property (P : Ast.Env.context -> term -> term -> Prop) :
 forall q, template_response q -> Prop :=
 fun q => match q return template_response q -> Prop with
 | request_whnf Γ t => fun result => match result with Some u => P Γ t u | None => True end
 | _ => fun _ => True
 end.

(** A head value is a spine over a head that is not an application, and
    both the head and the value answer themselves. *)
Definition template_head_value Γ R :=
 exists H P, R = mkApps H P /\ isApp H = false /\
  template_local_call (request_whnf Γ H) (Some H) /\
  template_local_call (request_whnf Γ R) (Some R).

Definition template_spine_stable Γ X R :=
 forall l r, l <> [] ->
  template_local_call (request_whnf Γ (mkApps R l)) r ->
  template_local_call (request_whnf Γ (mkApps X l)) r.

Definition template_whnf_invariant Γ X R :=
 template_head_value Γ R /\ template_spine_stable Γ X R.

Lemma template_mkApps_atom H L : isApp H = false -> L <> [] -> mkApps H L = tApp H L.
Proof. intros atom nonempty. destruct L; [contradiction|]. destruct H; try reflexivity. discriminate atom. Qed.

Lemma template_decompose_atom H : isApp H = false -> decompose_app H = (H, []).
Proof. destruct H; try reflexivity. discriminate. Qed.

Lemma template_decompose_spine H L : isApp H = false -> decompose_app (mkApps H L) = (H, L).
Proof. intro atom. apply decompose_app_mkApps. now rw atom. Qed.

Lemma template_generic_value_application Γ H L r :
 isApp H = false -> template_local_call (request_whnf Γ H) (Some H) -> L <> [] ->
 (template_local_call (request_whnf Γ (mkApps H L)) r <->
  exec (TemplatePartial.p_application_step Σ universes Γ H L) r).
Proof.
 intros atom self nonempty. rw (template_mkApps_atom H L atom nonempty). split.
 - intro ready. template_local_unfold ready.
   change (exec (TemplatePartial.whnf_step Σ universes Γ (tApp H L)) r) in ready.
   cbn [TemplatePartial.whnf_step] in ready.
   destruct (template_generic_bind_inv _ _ _ ready) as [[failed _]|[x [first rest]]].
   + apply template_generic_head_inv in failed.
     discriminate (template_local_functional _ _ _ self failed).
   + apply template_generic_head_inv in first.
     pose proof (same := template_local_functional _ _ _ self first).
     injection same as <-. rw (template_decompose_atom H atom) in rest. exact rest.
 - intro continued.
   exact (template_generic_whnf_application Γ H L H [] H r self (template_decompose_atom H atom) continued).
Qed.

Lemma template_head_value_atom Γ X :
 isApp X = false -> template_local_call (request_whnf Γ X) (Some X) -> template_head_value Γ X.
Proof. intros atom self. exists X, []. repeat split; assumption. Qed.

Lemma template_spine_stable_atom Γ X R :
 isApp X = false -> template_local_call (request_whnf Γ X) (Some R) ->
 template_head_value Γ R -> template_spine_stable Γ X R.
Proof.
 intros atom called [H [P [-> [head [self _]]]]] l r nonempty ready.
 rw mkApps_app in ready.
 assert (longer : P ++ l <> []) by (destruct P; [exact nonempty|discriminate]).
 apply (template_generic_value_application Γ H (P ++ l) r head self longer) in ready.
 rw (template_mkApps_atom X l atom nonempty).
 exact (template_generic_whnf_application Γ X l H P _ r called (template_decompose_spine H P head) ready).
Qed.

Lemma template_application_unchanged Γ H L :
 isApp H = false -> template_local_call (request_whnf Γ H) (Some H) ->
 exec (TemplatePartial.p_application_step Σ universes Γ H L) (Some (mkApps H L)) ->
 template_head_value Γ (mkApps H L) /\
 forall l r, l <> [] -> template_local_call (request_whnf Γ (mkApps (mkApps H L) l)) r ->
  exec (TemplatePartial.p_application_step Σ universes Γ H (L ++ l)) r.
Proof.
 intros atom self same. split.
 - exists H, L. repeat split; try assumption.
   destruct L as [|a L]; [exact self|].
   apply (template_generic_value_application Γ H (a :: L) _ atom self); [discriminate|exact same].
 - intros l r nonempty ready. rw mkApps_app in ready.
   apply (template_generic_value_application Γ H (L ++ l) r atom self); [|exact ready].
   destruct L; [exact nonempty|discriminate].
Qed.

Lemma template_replace_append {X} n (L l : list X) a' :
 n < List.length L ->
 firstn n (L ++ l) ++ a' :: skipn (S n) (L ++ l) = (firstn n L ++ a' :: skipn (S n) L) ++ l.
Proof.
 intro bound. rw firstn_app skipn_app.
 replace (n - List.length L) with 0 by Lia.lia.
 replace (S n - List.length L) with 0 by Lia.lia.
 cbn [firstn skipn]. rw app_nil_r -app_assoc. reflexivity.
Qed.

Lemma template_replace_nth {X} n (L : list X) a' :
 n < List.length L -> nth_error (firstn n L ++ a' :: skipn (S n) L) n = Some a'.
Proof.
 intro bound. rw nth_error_app2; rw firstn_length_le; try Lia.lia.
 now rw Nat.sub_diag.
Qed.

Lemma template_replace_length {X} n (L : list X) a' :
 n < List.length L -> List.length (firstn n L ++ a' :: skipn (S n) L) = List.length L.
Proof.
 intro bound. rw length_app firstn_length_le; [Lia.lia|]. cbn [List.length].
 rw length_skipn. Lia.lia.
Qed.

Lemma template_replace_idem {X} n (L : list X) a' :
 n < List.length L ->
 let L' := firstn n L ++ a' :: skipn (S n) L in
 firstn n L' ++ a' :: skipn (S n) L' = L'.
Proof.
 intro bound. cbn zeta.
 rw firstn_app firstn_length_le; [Lia.lia|]. rw Nat.sub_diag. cbn [firstn].
 rw app_nil_r firstn_firstn Nat.min_id.
 rw skipn_app firstn_length_le; [Lia.lia|].
 replace (S n - n) with 1 by Lia.lia. cbn [skipn].
 rw (skipn_all2 (n := S n)); [rw firstn_length_le; Lia.lia|]. reflexivity.
Qed.

(** A step that stops after reducing one argument stops in the same way
    on a longer spine. *)
Lemma template_application_blocked Γ H L n arg arg'
 (block : forall M a, nth_error M n = Some a ->
   template_local_call (request_whnf Γ a) (Some arg') ->
   exec (TemplatePartial.p_application_step Σ universes Γ H M)
     (Some (mkApps H (firstn n M ++ arg' :: skipn (S n) M)))) :
 isApp H = false -> template_local_call (request_whnf Γ H) (Some H) ->
 nth_error L n = Some arg ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 template_local_call (request_whnf Γ arg') (Some arg') ->
 template_head_value Γ (mkApps H (firstn n L ++ arg' :: skipn (S n) L)) /\
 forall l r, l <> [] ->
  template_local_call (request_whnf Γ (mkApps (mkApps H (firstn n L ++ arg' :: skipn (S n) L)) l)) r ->
  exec (TemplatePartial.p_application_step Σ universes Γ H (L ++ l)) r.
Proof.
 intros atom self nth called value.
 assert (bound : n < List.length L) by (apply nth_error_Some; rw nth; discriminate).
 set (L' := firstn n L ++ arg' :: skipn (S n) L).
 assert (nth' : nth_error L' n = Some arg') by exact (template_replace_nth n L arg' bound).
 assert (nonempty : forall l, L' ++ l <> []).
 { intros l empty. apply (f_equal (@List.length _)) in empty.
   rw length_app (template_replace_length n L arg' bound) in empty. cbn in empty. Lia.lia. }
 split.
 - exists H, L'. repeat split; try assumption.
   apply (template_generic_value_application Γ H L' _ atom self).
   { rw -(app_nil_r L'). apply nonempty. }
   pose proof (again := block L' arg' nth' value).
   rw (template_replace_idem n L arg' bound) in again. exact again.
 - intros l r _ ready. rw mkApps_app in ready.
   assert (nthl : nth_error (L' ++ l) n = Some arg').
   { rw nth_error_app1; [rw (template_replace_length n L arg' bound); exact bound|exact nth']. }
   pose proof (again := block (L' ++ l) arg' nthl value).
   rw (template_replace_append n L' l arg') in again.
   { rw (template_replace_length n L arg' bound). exact bound. }
   rw (template_replace_idem n L arg' bound) in again.
   apply (template_generic_value_application Γ H (L' ++ l) _ atom self (nonempty l)) in again.
   rw -(template_local_functional _ _ _ again ready).
   assert (nthL : nth_error (L ++ l) n = Some arg) by (rw nth_error_app1; assumption).
   pose proof (first := block (L ++ l) arg nthL called).
   rw (template_replace_append n L l arg' bound) in first. exact first.
Qed.

Local Abbreviation whnf_inv := (template_whnf_property template_whnf_invariant).

Lemma template_exec_with_ret_inv P X (x y : X) : exec_with P (o_ret x) y -> x = y.
Proof. exact (template_exec_with_inv P X (o_ret x) y). Qed.

Lemma template_exec_with_option_inv P X Y (o : option X) (k : X -> TemplatePartial.action Y) y :
 exec_with P (TemplatePartial.action_bind (TemplatePartial.lift_option o) k) y ->
 match o with Some x => exec_with P (k x) y | None => y = None end.
Proof.
 destruct o; intro e; [exact e|]. symmetry. exact (template_exec_with_ret_inv P _ _ _ e).
Qed.

Lemma template_generic_bind_option {X Y} (k : X -> TemplatePartial.action Y) x result :
 exec (k x) result ->
 exec (TemplatePartial.action_bind (TemplatePartial.lift_option (Some x)) k) result.
Proof. intro e. exact e. Qed.

Ltac template_stable_leaf e :=
 apply template_exec_with_ret_inv in e;
 first [discriminate e |
  lazymatch goal with
  | ex : template_local_exec (TemplatePartial.p_application_step _ _ _ ?H ?L) (Some ?R) |- _ =>
    let same := fresh "same" in
    assert (same : R = mkApps H L) by (injection e as e; symmetry; exact e);
    subst R; apply (template_application_unchanged _ H L); assumption
  end].

Lemma template_quot_step_stable Γ f cb inst m L R
 (step_eq : forall M, TemplatePartial.p_application_step Σ universes Γ f M =
   TemplatePartial.p_quot_step Σ Γ f cb inst M m) :
 3 < m -> isApp f = false -> template_local_call (request_whnf Γ f) (Some f) ->
 exec_with whnf_inv (TemplatePartial.p_quot_step Σ Γ f cb inst L m) (Some R) ->
 template_head_value Γ R /\
 forall l r, l <> [] -> template_local_call (request_whnf Γ (mkApps R l)) r ->
  exec (TemplatePartial.p_application_step Σ universes Γ f (L ++ l)) r.
Proof.
 intros big atom self e.
 pose proof (ex := template_exec_with_exec _ _ _ _ e). rw -step_eq in ex.
 unfold TemplatePartial.p_quot_step in e.
 destruct (nth_error L m) as [arg|] eqn:nth; [|template_stable_leaf e].
 assert (bound : m < List.length L) by (apply nth_error_Some; rw nth; discriminate).
 apply template_exec_with_option_inv in e.
 destruct (TemplatePartial.template_quot_relevance cb inst m) as [[]|] eqn:rel;
   [|template_stable_leaf e|discriminate e].
 destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[arg' [first rest]]];
   [discriminate bad|].
 destruct (template_exec_with_head_inv _ _ _ _ first) as [called [[H' [P' [eq' [atom' [self' value]]]]] _]].
 assert (block : forall M a, nth_error M m = Some a ->
   template_local_call (request_whnf Γ a) (Some arg') ->
   TemplatePartial.p_quot_mk_spine Σ arg' = None ->
   exec (TemplatePartial.p_application_step Σ universes Γ f M)
     (Some (mkApps f (firstn m M ++ arg' :: skipn (S m) M)))).
 { intros M a nthM calla none. rw step_eq. unfold TemplatePartial.p_quot_step.
   rw nthM rel. apply template_generic_bind_option.
   eapply template_generic_bind; [apply template_generic_head; exact calla|].
   rw none. template_local_constructor. }
 destruct (TemplatePartial.p_quot_mk_spine Σ arg') as [m3|] eqn:spine.
 - destruct (nth_error L 3) as [fn|] eqn:third.
   + destruct (template_exec_with_head_inv _ _ _ _ rest) as [tail [value' stable]].
     split; [exact value'|]. intros l r nonempty ready.
     rw step_eq. unfold TemplatePartial.p_quot_step.
     rw (nth_error_app1 L l bound) nth rel. apply template_generic_bind_option.
     eapply template_generic_bind; [apply template_generic_head; exact called|].
     rw spine. rw nth_error_app1; [Lia.lia|]. rw third.
     apply template_generic_head.
     rw skipn_app. replace (S m - List.length L) with 0 by Lia.lia. cbn [skipn].
     rw app_comm_cons -mkApps_app. apply stable; assumption.
   + exfalso. apply nth_error_None in third. Lia.lia.
 - apply template_exec_with_ret_inv in rest. injection rest as <-.
   apply (template_application_blocked Γ f L m arg arg'); try assumption.
   intros M a nthM calla. exact (block M a nthM calla eq_refl).
Qed.

Lemma template_application_step_stable Γ H L R :
 isApp H = false -> template_local_call (request_whnf Γ H) (Some H) ->
 exec_with whnf_inv (TemplatePartial.p_application_step Σ universes Γ H L) (Some R) ->
 template_head_value Γ R /\
 forall l r, l <> [] -> template_local_call (request_whnf Γ (mkApps R l)) r ->
  exec (TemplatePartial.p_application_step Σ universes Γ H (L ++ l)) r.
Proof.
 intros atom self e.
 pose proof (ex := template_exec_with_exec _ _ _ _ e).
 destruct H; try discriminate atom; try (template_stable_leaf e).
 - (* lambda *)
   destruct L as [|a rest]; [template_stable_leaf e|].
   destruct (template_exec_with_head_inv _ _ _ _ e) as [tail [value stable]].
   split; [exact value|]. intros l r nonempty ready.
   lazymatch goal with |- context [tLambda ?na ?A ?body] =>
     change (exec (TemplatePartial.call_whnf Γ (TemplateBetaSpine.beta_spine a [] body (rest ++ l))) r);
     apply template_generic_head;
     apply (proj2 (template_generic_whnf_beta_spine Γ (rest ++ l) a [] body r eq_refl));
     apply (proj1 (template_generic_whnf_beta_spine_app Γ rest l a [] body r eq_refl)) end.
   apply stable; assumption.
 - (* constant *)
   lazymatch type of self with context [tConst ?c ?i] => rename c into k, i into ui end.
   unfold TemplatePartial.p_application_step in e.
   destruct (template_quot_registered universes k) eqn:reg; [|template_stable_leaf e].
   destruct (template_lookup Σ k) as [[cb|?]|] eqn:look;
     [|template_stable_leaf e|template_stable_leaf e].
   destruct (Ast.Env.cst_quot cb) as [[]|] eqn:quot; try (template_stable_leaf e).
   + apply (template_quot_step_stable Γ _ cb ui 5 L R); try assumption; [|Lia.lia].
     intro M. unfold TemplatePartial.p_application_step. rw reg look quot. reflexivity.
   + apply (template_quot_step_stable Γ _ cb ui 4 L R); try assumption; [|Lia.lia].
     intro M. unfold TemplatePartial.p_application_step. rw reg look quot. reflexivity.
 - (* fixpoint *)
   lazymatch type of self with context [tFix ?m ?i] => rename m into mfix, i into idx end.
   unfold TemplatePartial.p_application_step in e.
   apply template_exec_with_option_inv in e.
   destruct (template_unfold false mfix idx) as [[rarg body]|] eqn:unf; [|discriminate e].
   cbn beta iota in e.
   destruct (nth_error L rarg) as [arg|] eqn:nth; [|template_stable_leaf e].
   assert (bound : rarg < List.length L) by (apply nth_error_Some; rw nth; discriminate).
   apply template_exec_with_option_inv in e.
   destruct (template_fix_relevance mfix idx) as [[]|] eqn:rel;
     [|template_stable_leaf e|discriminate e].
   destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[arg' [first rest]]];
     [discriminate bad|].
   destruct (template_exec_with_head_inv _ _ _ _ first) as [called [[H' [P' [eq' [atom' [self' value]]]]] _]].
   destruct (decompose_app arg') as [head sp] eqn:dec. cbn beta iota in rest.
   destruct head.
   all: try (apply template_exec_with_ret_inv in rest; injection rest as <-;
     apply (template_application_blocked Γ (tFix mfix idx) L rarg arg arg'); try assumption;
     intros M a nthM calla; unfold TemplatePartial.p_application_step; rw unf;
     apply template_generic_bind_option; cbn beta iota; rw nthM rel;
     apply template_generic_bind_option;
     (eapply template_generic_bind; [apply template_generic_head; exact calla|]);
     cbn beta iota; rw dec; template_local_constructor).
   destruct (template_exec_with_head_inv _ _ _ _ rest) as [tail [value' stable]].
   split; [exact value'|]. intros l r nonempty ready.
   unfold TemplatePartial.p_application_step. rw unf.
   apply template_generic_bind_option. cbn beta iota.
   rw (nth_error_app1 L l bound) nth rel. apply template_generic_bind_option.
   eapply template_generic_bind; [apply template_generic_head; exact called|].
   cbn beta iota. rw dec. apply template_generic_head.
   rw (template_replace_append rarg L l arg' bound) -mkApps_app. apply stable; assumption.
Qed.

(** Reads a tree whose answers are either the term itself or the answer
    of a head call in tail position. *)
Ltac template_tail_value e called :=
 repeat first
 [ lazymatch type of e with
   | template_exec_with _ _ (TemplatePartial.call_whnf _ _) (Some _) =>
     let tail := fresh "tail" in let value := fresh "value" in
     destruct (template_exec_with_head_inv _ _ _ _ e) as [tail [value _]]; exact value
   | template_exec_with _ _ (TemplatePartial.action_bind (TemplatePartial.lift_option _) _) _ =>
     apply template_exec_with_option_inv in e
   | template_exec_with _ _ (TemplatePartial.action_bind _ _) _ =>
     let bad := fresh "bad" in let e' := fresh "e" in
     destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[? [_ e']]];
       [discriminate bad|]; clear e; rename e' into e
   | template_exec_with _ _ (TemplatePartial.p_singleton_finish _ _ _ _ _ _ _ _ _) _ =>
     unfold TemplatePartial.p_singleton_finish in e
   | template_exec_with _ _ (TemplatePartial.lift_option None) (Some _) =>
     apply template_exec_with_ret_inv in e; discriminate e
   | template_exec_with _ _ (o_ret None) (Some _) =>
     apply template_exec_with_ret_inv in e; discriminate e
   | template_exec_with _ _ (TemplatePartial.lift_option (Some _)) (Some _) =>
     apply template_exec_with_ret_inv in e; injection e as <-;
     apply template_head_value_atom; [reflexivity|exact called]
   | template_exec_with _ _ (o_ret (Some _)) (Some _) =>
     apply template_exec_with_ret_inv in e; injection e as <-;
     apply template_head_value_atom; [reflexivity|exact called]
   | None = Some _ => discriminate e
   | Some _ = None => discriminate e
   | template_exec_with _ _ (match ?x with _ => _ end) _ => destruct x eqn:?
   | match ?x with _ => _ end => destruct x eqn:?
   end
 | progress cbn beta iota zeta in e ].

Theorem template_whnf_invariant_holds Γ X R :
 template_local_call (request_whnf Γ X) (Some R) -> template_whnf_invariant Γ X R.
Proof.
 intro ready.
 refine (template_local_call_ind whnf_inv _ _ (request_whnf Γ X) (Some R) ready); clear Γ X R ready.
 - intros q result local called e. destruct q as [Γ X| | | |]; try exact I.
   destruct result as [R|]; [|exact I].
   change (template_whnf_invariant Γ X R).
   change (exec_with whnf_inv (TemplatePartial.whnf_step Σ universes Γ X) (Some R)) in e.
   destruct (isApp X) eqn:atom.
   + destruct X; try discriminate atom. cbn [TemplatePartial.whnf_step] in e.
     destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[f' [first rest]]];
       [discriminate bad|].
     destruct (template_exec_with_head_inv _ _ _ _ first)
       as [exposed [[H [P [-> [head [self _]]]]] _]].
     rw (template_decompose_spine H P head) in rest.
     destruct (template_application_step_stable Γ H _ R head self rest) as [value longer].
     split; [exact value|]. intros l r nonempty continued.
     lazymatch goal with |- template_local_call (request_whnf _ (mkApps (tApp ?f ?args) l)) _ =>
       replace (mkApps (tApp f args) l) with (tApp f (args ++ l))
         by (destruct l; [contradiction|reflexivity]);
       apply (template_generic_whnf_application Γ f (args ++ l) H P _ r exposed
         (template_decompose_spine H P head)) end.
     rw app_assoc. apply longer; assumption.
   + assert (value : template_head_value Γ R); [|split; [exact value|];
       exact (template_spine_stable_atom Γ X R atom called value)].
     clear local. destruct X; try discriminate atom; cbn [TemplatePartial.whnf_step] in e.
     all: try solve [template_tail_value e called].
     * (* case *)
       lazymatch type of called with context [tCase ?a ?b ?c ?d] =>
         rename a into ci0, b into p0, c into c0, d into brs0 end.
       unfold TemplatePartial.p_case_step in e.
       apply template_exec_with_option_inv in e.
       destruct (template_inductive Σ (ci_ind ci0)) as [[md id]|] eqn:ind; [|discriminate e].
       cbn beta iota in e.
       destruct (Ast.Env.ind_relevance id) eqn:rel; [|solve [template_tail_value e called]].
       destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[c' [first rest]]];
         [discriminate bad|].
       destruct (template_exec_with_head_inv _ _ _ _ first)
         as [exposed [[H [P [eq [head [self value]]]]] _]].
       destruct (decompose_app c') as [h sp] eqn:dec. cbn beta iota in rest.
       destruct h; try solve [template_tail_value rest called].
       all: apply template_exec_with_ret_inv in rest; injection rest as <-.
       all: apply template_head_value_atom; [reflexivity|].
       all: template_local_execution.
       all: change (exec (TemplatePartial.whnf_step Σ universes Γ (tCase ci0 p0 c' brs0))
         (Some (tCase ci0 p0 c' brs0))).
       all: cbn [TemplatePartial.whnf_step]; unfold TemplatePartial.p_case_step; rw ind.
       all: apply template_generic_bind_option; cbn beta iota; rw rel.
       all: (eapply template_generic_bind; [apply template_generic_head; exact value|]).
       all: cbn beta iota; rw dec; template_local_constructor.
     * (* projection *)
       lazymatch type of called with context [tProj ?a ?b] => rename a into pr0, b into c0 end.
       destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[c' [first rest]]];
         [discriminate bad|].
       destruct (template_exec_with_head_inv _ _ _ _ first)
         as [exposed [[H [P [eq [head [self value]]]]] _]].
       unfold TemplatePartial.p_projection_step in rest.
       destruct (decompose_app c') as [h sp] eqn:dec. cbn beta iota in rest.
       destruct h; try solve [template_tail_value rest called].
       all: apply template_exec_with_ret_inv in rest; injection rest as <-.
       all: apply template_head_value_atom; [reflexivity|].
       all: apply (template_generic_whnf_projection Γ pr0 c' c' _ value).
       all: unfold TemplatePartial.p_projection_step; rw dec; template_local_constructor.

 - intros q result foreign called. destruct q; try exact I. discriminate foreign.
Qed.

(** The exported forms. *)
Lemma template_generic_whnf_value Γ X R :
 template_local_call (request_whnf Γ X) (Some R) ->
 template_local_call (request_whnf Γ R) (Some R).
Proof.
 intro ready. destruct (template_whnf_invariant_holds Γ X R ready) as [[H [P [_ [_ [_ value]]]]] _].
 exact value.
Qed.

Lemma template_generic_whnf_spine Γ X R l r :
 template_local_call (request_whnf Γ X) (Some R) ->
 template_local_call (request_whnf Γ (mkApps R l)) r ->
 template_local_call (request_whnf Γ (mkApps X l)) r.
Proof.
 intros ready continued.
 destruct (template_whnf_invariant_holds Γ X R ready) as [[H [P [_ [_ [_ value]]]]] stable].
 destruct l as [|a l]; [|apply stable; [discriminate|exact continued]].
 change (template_local_call (request_whnf Γ R) r) in continued.
 change (template_local_call (request_whnf Γ X) r).
 rw -(template_local_functional _ _ _ value continued). exact ready.
Qed.

End Graph.

(** The original checker instantiates the same local execution rules. *)
Section Graph.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

End Graph.
End TemplateConversionPartialGraph.

(** * [TemplateConversionPartialInference] *)
Module TemplateConversionPartialInference.
Arguments existT {A P}.
(** Type reading over flattened applications. Successful prefixes retain
    their actual intermediate type, and concatenate without shared fuel. *)
Import TemplateConversion TemplateConversionPartial PartialFixpoint TemplateConversionPartialGraph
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

Lemma template_generic_infer_application Γ f args A (result : option T.term) :
 template_local_call (request_infer Γ f) (Some A) ->
 exec (apply_type Γ A args) result ->
 template_local_call (request_infer Γ (T.tApp f args)) result.
Proof.
 intros inferred applied.
 apply (template_local_returns_graph (request_infer Γ (T.tApp f args)) eq_refl).
 change (exec (TemplatePartial.p_infer_step Σ universes TemplatePartial.call_whnf TemplatePartial.sort_of
   TemplatePartial.infer Γ (T.tApp f args)) result).
 cbn [TemplatePartial.p_infer_step].
 eapply template_generic_bind; [apply template_generic_infer; exact inferred|exact applied].
Qed.

Lemma template_generic_infer_application_inv Γ f args T :
 template_local_call (request_infer Γ (Ast.tApp f args)) (Some T) ->
 exists A, template_local_call (request_infer Γ f) (Some A) /\ exec (apply_type Γ A args) (Some T).
Proof.
 intro execution. template_local_unfold execution.
 change (exec (TemplatePartial.p_infer_step Σ universes TemplatePartial.call_whnf TemplatePartial.sort_of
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

End TemplateConversionPartialInference.

(** * [TemplateConversionPartialReduction] *)
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference.
Module TemplateConversionPartialReduction.
Arguments existT {A P}.
(** Operational graph rules for weak-head reduction. A rule carries only
    the recursive executions it actually uses; rejected guards and blocked
    eliminations require no execution of their continuations. *)
Import TemplateConversion TemplateConversionPartial TemplateSyntaxEquality PartialFixpoint TemplateConversionPartialGraph.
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
  | T.tLetIn _ _ _ _ | T.tCast _ _ _ | T.tNat _ _ | T.tStr _ _ _ => False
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
 all: partial_execution; cbn [TemplatePartial.step TemplatePartial.whnf_share TemplatePartial.whnf_step T.mkApps].
 all: eapply template_generic_bind;
   [apply template_generic_head, template_generic_whnf_leaf; exact I|template_local_constructor].
Qed.

Lemma template_generic_whnf_nat Γ ind value :
 template_local_call (request_whnf Γ (T.tNat ind value))
   (Some (T.native_nat_constructor ind value)).
Proof.
 partial_execution. cbn [TemplatePartial.step TemplatePartial.whnf_share TemplatePartial.whnf_step].
 apply template_generic_head. unfold T.native_nat_constructor.
 destruct (NatLit.pred_view value).
 - apply template_generic_whnf_atomic_spine. exact I.
 - apply template_generic_whnf_leaf. exact I.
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
 template_local_call (request_whnf Γ value@[inst]) result ->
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
  | T.tLambda _ _ _,_ :: _ | T.tFix _ _,_ | T.tConst _ _,_ => False
  | _,_ => True end) ->
 exec (TemplatePartial.p_application_step Σ universes Γ f args) (Some (T.mkApps f args)).
Proof.
 intro blocked. destruct f; try contradiction; try template_local_constructor.
 destruct args; [template_local_constructor|contradiction].
Qed.

(** A constant head consults its declaration: only the two quotient
    eliminators can consume arguments. *)
Lemma template_generic_application_constant_plain Γ kn inst args cb :
 template_lookup Σ kn = Some (E.ConstantDecl cb) ->
 (match cb.(E.cst_quot) with
  | Some MetaRocq.Common.Environment.QuotLift | Some MetaRocq.Common.Environment.QuotInd => False
  | _ => True end) ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args)
   (Some (T.mkApps (T.tConst kn inst) args)).
Proof.
 intros lookup plain.
 cbn [TemplatePartial.p_application_step].
 destruct (template_quot_registered universes kn); [|template_local_constructor].
 rw lookup.
 destruct cb.(E.cst_quot) as [[]|]; try contradiction; template_local_constructor.
Qed.

Lemma template_generic_application_constant_missing Γ kn inst args :
 (match template_lookup Σ kn with Some (E.ConstantDecl _) => False | _ => True end) ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args)
   (Some (T.mkApps (T.tConst kn inst) args)).
Proof.
 intro missing. cbn [TemplatePartial.p_application_step].
 destruct (template_quot_registered universes kn); [|template_local_constructor].
 destruct (template_lookup Σ kn) as [[]|]; try contradiction; template_local_constructor.
Qed.

(** The matched argument index of a quotient eliminator. *)
Definition template_quot_matched (cb : E.constant_body) matched : Prop :=
 match cb.(E.cst_quot) with
 | Some MetaRocq.Common.Environment.QuotLift => matched = 5
 | Some MetaRocq.Common.Environment.QuotInd => matched = 4
 | _ => False end.

Local Ltac quot_dispatch lookup kind :=
 cbn [TemplatePartial.p_application_step];
 lazymatch goal with
 | r : template_quot_registered _ _ = true |- _ => rw r
 | |- template_quot_registered _ _ = true -> _ =>
   let r := fresh "registered" in intro r; rw r
 end; rw lookup;
 unfold template_quot_matched in kind;
 let shape := fresh "shape" in
 destruct (E.cst_quot _) as [[]|] eqn:shape; try contradiction; subst;
 unfold TemplatePartial.p_quot_step;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].

Lemma template_generic_application_quot_short Γ kn inst args cb matched :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> template_quot_matched cb matched ->
 nth_error args matched = None ->
 template_quot_registered universes kn = true ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args)
   (Some (T.mkApps (T.tConst kn inst) args)).
Proof.
 intros lookup kind short. quot_dispatch lookup kind.
 all: rw short; template_local_constructor.
Qed.

Lemma template_generic_application_quot_irrelevant Γ kn inst args cb matched arg :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> template_quot_matched cb matched ->
 nth_error args matched = Some arg ->
 TemplatePartial.template_quot_relevance cb inst matched = Some Irrelevant ->
 template_quot_registered universes kn = true ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args)
   (Some (T.mkApps (T.tConst kn inst) args)).
Proof.
 intros lookup kind selected relevance. quot_dispatch lookup kind.
 all: rw selected relevance; template_local_constructor.
Qed.

Lemma template_generic_application_quot Γ kn inst args cb matched arg arg' m3 fn (result : option T.term) :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> template_quot_matched cb matched ->
 nth_error args matched = Some arg ->
 TemplatePartial.template_quot_relevance cb inst matched = Some Relevant ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 TemplatePartial.p_quot_mk_spine Σ arg' = Some m3 -> nth_error args 3 = Some fn ->
 template_local_call (request_whnf Γ (T.mkApps fn (m3 :: skipn (S matched) args))) result ->
 template_quot_registered universes kn = true ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args) result.
Proof.
 intros lookup kind selected relevance argument spine function child. quot_dispatch lookup kind.
 all: rw selected relevance.
 all: eapply template_generic_bind; [apply template_generic_head; exact argument|].
 all: rw spine function; apply template_generic_head; exact child.
Qed.

Lemma template_generic_application_quot_stuck Γ kn inst args cb matched arg arg' args' :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> template_quot_matched cb matched ->
 nth_error args matched = Some arg ->
 TemplatePartial.template_quot_relevance cb inst matched = Some Relevant ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 TemplatePartial.p_quot_mk_spine Σ arg' = None ->
 args' = firstn matched args ++ arg' :: skipn (S matched) args ->
 template_quot_registered universes kn = true ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args)
   (Some (T.mkApps (T.tConst kn inst) args')).
Proof.
 intros lookup kind selected relevance argument stuck split. subst args'. quot_dispatch lookup kind.
 all: rw selected relevance.
 all: eapply template_generic_bind; [apply template_generic_head; exact argument|].
 all: rw stuck; destruct (nth_error args 3); template_local_constructor.
Qed.

Lemma template_generic_application_fix_irrelevant Γ ds idx args rarg value arg :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg ->
 template_fix_relevance ds idx = Some Irrelevant ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof.
 intros unfolded selected relevance.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded selected relevance. template_local_constructor.
Qed.

Lemma template_generic_application_fix_short Γ ds idx args rarg value :
 template_unfold false ds idx = Some (rarg,value) -> nth_error args rarg = None ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tFix ds idx) args)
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
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tFix ds idx) args) result.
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
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tFix ds idx) args)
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
End Reduction.

End TemplateConversionPartialReduction.

(** * [TemplateConversionPartialPrefixes] *)
Module TemplateConversionPartialPrefixes.
Arguments existT {A P}.
(** Weak-head execution prefixes compose through pending continuations.
    These statements concern actual partial call graphs, including defined
    failures, and require no simultaneous bounds for their executions. *)
Import TemplateConversion TemplateConversionPartial PartialFixpoint TemplateConversionPartialGraph TemplateConversionPartialReduction.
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

Lemma template_generic_prefix_let Γ na value A t :
 template_generic_prefix Γ (Ast.tLetIn na value A t) (Ast.subst0 [value] t).
Proof. intros result child. apply template_generic_whnf_let. exact child. Qed.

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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation PartialFixpoint TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialPrefixes TemplateConversionFoundations.TemplateConversionHeadReduction.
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

(** A literal weak head reduces to its expansion, which [trans] keeps. *)
Lemma template_partial_simulate_string Γ n p e :
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tStr n p e)) (trans e).
Proof. intros result child. apply template_generic_whnf_string. exact child. Qed.

Lemma template_partial_simulate_rel Γ i value :
 option_map decl_body (nth_error Γ i) = Some (Some value) ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tRel i)) (trans (lift0 (S i) value)).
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

(** Reading a neutral declaration returns its actual type, including the
    lift associated with its de Bruijn index; it needs no normalization. *)
Lemma template_partial_infer_source_rel Γ i d :
 nth_error Γ i = Some d ->
 template_local_call
   (request_infer (trans_local Γ) (trans (tRel i)))
   (Some (trans (lift0 (S i) d.(decl_type)))).
Proof.
 intro found. apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tRel i))) eq_refl).
 change (template_local_exec
   (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tRel i)))
   (Some (trans (lift (S i) 0 d.(decl_type))))).
 cbn [TemplatePartial.p_infer_step trans].
 rw /trans_local nth_error_map found /= /trans_decl /= trans_lift.
 template_local_constructor.
Qed.
End LocalSimulation.

Section Delta.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison)
 (quots : template_quot_complete declarations universes).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_simulate_delta Γ kn cb value inst :
 declared_constant Σ kn cb -> cb.(cst_body) = Some value ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tConst kn inst)) (trans value@[inst]).
Proof.
 intros declared defined result execution. rw trans_subst_instance in execution.
 eapply template_generic_whnf_constant with (cb := trans_constant_body cb).
 - exact (template_declared_constant wfΣ translated kn cb declared).
 - unfold trans_constant_body. cbn. rw defined. reflexivity.
 - exact execution.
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
 - apply template_partial_simulate_string.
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
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let body := TemplatePartial.step declarations universes.

End Reader.
End TemplateConversionPartialReader.

(** * [TemplateConversionPartialReaderProgress] *)
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp PCUICCases PCUICInduction PCUICSize PCUICAnnotatedProjection PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require TemplateConversionSimulations TemplateConversionEnvironmentModel.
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialInference TemplateConversionPartialSimulation PartialFixpoint
 TemplateConversionVerdicts.TemplateConversionLocalModel TemplateConversionEnvironmentModel.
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

Section Specifications.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.
End Specifications.

Section SourceOperations.
Context {cf : checker_flags} {Σ : global_env_ext}
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations)
 (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.
Local Abbreviation exec := (template_local_exec).

Lemma template_generic_infer_projection Γ p u pars s c X md id cd pd v args
 (declared : declared_projection Σ p md id cd pd)
 (count : #|args| = md.(ind_npars))
 (read : template_local_call (request_infer (trans_local Γ) (trans c)) (Some (trans X)))
 (exposed : template_local_call (request_whnf (trans_local Γ) (trans X))
   (Some (trans (tInd p.(proj_ind) v args)))) :
 template_local_call (request_infer (trans_local Γ) (trans (tProj p u pars s c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v]))).
Proof.
 apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tProj p u pars s c))) eq_refl).
 change (exec
   (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (Ast.tProj p (trans c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])))).
 cbn [TemplatePartial.p_infer_step].
 eapply template_generic_bind; [apply template_generic_infer; exact read|].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 destruct (template_view_constructor _ _ translated _ _ _ _ _ (proj1 declared))
   as [rawmd [rawid [[block metadata] lookup]]].
 change (exec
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
 rw -trans_subst_instance trans_subst /= map_rev. template_local_constructor.
Qed.
End SourceOperations.
End TemplateConversionPartialReaderProgress.

(** * [TemplateConversionPartialCongruence] *)
Module TemplateConversionPartialCongruence.
Arguments existT {A P}.
(** Weak-head execution agreement through the frames that force a subterm. *)
Import utils.
Import BasicAst Universes.

Import TemplateConversion TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialPrefixes TemplateConversionPartialReduction PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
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
 exec (TemplatePartial.p_application_step declarations universes Γ head (prefix ++ args)) result.
Proof.
 template_local_unfold execution.
 change (exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ f)
   (fun h => let '(head,prefix) := AstUtils.decompose_app h in
     TemplatePartial.p_application_step declarations universes Γ head (prefix ++ args))) result) in execution.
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

(** The matched node of a quotient eliminator is reduced the same way. *)
Lemma template_generic_quot_argument_prefix Γ kn inst cb pre arg suffix arg'
 (lookup : template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb))
 (registered : template_quot_registered universes kn = true)
 (axiom : cb.(Ast.Env.cst_body) = None)
 (matched : template_quot_matched cb #|pre|)
 (relevant : TemplatePartial.template_quot_relevance cb inst #|pre| = Some Relevant)
 (equal : template_generic_prefix declarations universes Γ arg arg') :
 template_generic_prefix declarations universes Γ
   (Ast.mkApps (Ast.tConst kn inst) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tConst kn inst) (pre ++ arg' :: suffix)).
Proof.
 intros result execution.
 assert (left_app : Ast.mkApps (Ast.tConst kn inst) (pre ++ arg :: suffix) =
   Ast.tApp (Ast.tConst kn inst) (pre ++ arg :: suffix)) by (destruct pre; reflexivity).
 assert (right_app : Ast.mkApps (Ast.tConst kn inst) (pre ++ arg' :: suffix) =
   Ast.tApp (Ast.tConst kn inst) (pre ++ arg' :: suffix)) by (destruct pre; reflexivity).
 rw left_app. rw right_app in execution.
 assert (atom : template_local_call (request_whnf Γ (Ast.tConst kn inst)) (Some (Ast.tConst kn inst)))
   by (apply template_generic_whnf_axiom with (cb := cb); assumption).
 pose proof (continued := template_generic_application_dispatch Γ _ _ _ _ [] _ atom eq_refl execution).
 eapply template_generic_whnf_application with (prefix := []); [exact atom|reflexivity|].
 destruct (recursive_argument_parts pre arg suffix) as [selected [first last]].
 destruct (recursive_argument_parts pre arg' suffix) as [selected' [first' last']].
 unfold template_quot_matched in matched.
 assert (function : nth_error (pre ++ arg' :: suffix) 3 = nth_error (pre ++ arg :: suffix) 3).
 { destruct cb.(Ast.Env.cst_quot) as [[]|]; try contradiction.
   all: rw nth_error_app1; [lia|]; rw nth_error_app1; [lia|]; reflexivity. }
 cbn [TemplatePartial.p_application_step] in continued |- *.
 rw registered in continued |- *. rw lookup in continued |- *.
 destruct cb.(Ast.Env.cst_quot) as [[]|] eqn:shape; try contradiction.
 all: rw matched in selected selected' first first' last last' relevant.
 all: unfold TemplatePartial.p_quot_step in continued |- *;
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in continued |- *.
 all: rw selected relevant first last.
 all: rw selected' relevant first' last' in continued.
 all: eapply template_generic_prefix_bind; [exact equal|].
 all: rw function in continued; exact continued.
Qed.

Lemma template_generic_head_equal_quot_argument Γ kn inst cb pre arg suffix arg'
 (lookup : template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb))
 (registered : template_quot_registered universes kn = true)
 (axiom : cb.(Ast.Env.cst_body) = None)
 (matched : template_quot_matched cb #|pre|)
 (relevant : TemplatePartial.template_quot_relevance cb inst #|pre| = Some Relevant) :
 template_generic_head_equal Γ arg arg' ->
 template_generic_head_equal Γ
   (Ast.mkApps (Ast.tConst kn inst) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tConst kn inst) (pre ++ arg' :: suffix)).
Proof.
 intros [left right]. split; eapply template_generic_quot_argument_prefix; eassumption.
Qed.
End Congruence.

(** The original checker instantiates the same local execution rules. *)
Section Congruence.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.
Local Abbreviation exec := (orec_returns body).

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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionOrigins.TemplateConversionOriginProgress TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialOrder TemplateConversionComparisonRanks.TemplateConversionSingletonProgress TemplateConversionPartial PartialFixpoint TemplateConversionPartialGraph PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder.
Import Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Products.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_universes Σ).
Let body := TemplatePartial.step declarations universes.

Definition template_partial_type_request (p : template_type_origin (Σ := Σ)) :=
 request_compare (trans_local p.(types_left).(problem_context))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)).

(** The proof-side decision and the retained normal forms give exactly the
    same guard answer. This connects comparison agreement to head evaluation,
    where the singleton certificate records that answer. *)
Lemma template_partial_guard_answer Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 conversion_answer (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison
   (template_partial_guard_origin wfΣ Γ A B s r
     (sq (C.deep_type_has_type Σ _ _ _ _ left))
     (sq (C.deep_type_has_type Σ _ _ _ _ right)))) = normal_form_eqb Σ n m.
Proof.
 pose proof (template_type_forms_verdict wfΣ hInj hNorm hComparison
   Γ A B n m s r left right) as verdict.
 destruct (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison
   (template_partial_guard_origin wfΣ Γ A B s r
     (sq (C.deep_type_has_type Σ _ _ _ _ left))
     (sq (C.deep_type_has_type Σ _ _ _ _ right)))) as [yes|error no]; cbn.
 - symmetry. apply verdict. exact yes.
 - destruct (normal_form_eqb Σ n m) eqn:forms; [|reflexivity].
   exfalso. apply no, verdict. reflexivity.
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation PCUICSafeConversionComplete TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionPartial PartialFixpoint TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialOrder TemplateConversionPartialTypes TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins PCUICCertifiedComparisonOrder PCUICCertifiedHeadComputation TemplateConversionHeadRanks.TemplateConversionHeadOrder.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Section Simulation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{model : template_local_model declarations universes}.

Theorem template_partial_singleton_simulation Γ ci p c brs T
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : T) guard result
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
       unfold TemplateSyntaxSharing.shared_lift, TemplateSyntaxSharing.syntax_equal.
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
     unfold TemplateSyntaxSharing.shared_lift, TemplateSyntaxSharing.syntax_equal.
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
End Simulation.
End TemplateConversionPartialSingleton.

(** * [TemplateConversionPartialEndpoint] *)
From MetaRocq.PCUIC.Conversion Require PCUICErasureMismatch PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC Require PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICUnivSubst.
Module TemplateConversionPartialEndpoint.
Arguments existT {A P}.
(** Certified weak-head endpoints execute directly in the partial checker.
    Singleton guards use smaller retained comparison certificates. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICUnivSubst.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICComputationalNormalSound PCUICNormalSound PCUICNormalComplete PCUICNormalComparisonInduction PCUICFixArgumentRelevance.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionSimulations.TemplateConversionApplication TemplateConversionFoundations.TemplateConversionCase TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionTypeHeadShape TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialSingleton TemplateConversionPartialOrder TemplateConversionPartialTypes TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialSimulation TemplateConversionPartialPrefixes TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionHeadRanks.TemplateConversionRank PCUICCertifiedComparisonOrder PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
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
 (ordinary : match h with Ast.tApp _ _ | Ast.tLambda _ _ _ | Ast.tFix _ _ | Ast.tConst _ _ => False | _ => True end)
 (bare : template_local_call (request_whnf Γ h) (Some h)) :
 template_local_call (request_whnf Γ (Ast.mkApps h args)) (Some (Ast.mkApps h args)).
Proof.
 destruct args as [|a args]; [exact bare|].
 destruct h; try contradiction.
 all: eapply template_generic_whnf_application with (prefix := []);
   [exact bare|reflexivity|apply template_generic_application_blocked; exact I].
Qed.

Lemma template_partial_fix_spine_stop Γ ds idx args
 (continued : template_local_exec (TemplatePartial.p_application_step declarations universes Γ (Ast.tFix ds idx) args)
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

(** A constant spine stops when its application step stops. *)
Lemma template_partial_constant_spine_stop Γ kn inst args
 (bare : template_local_call (request_whnf Γ (Ast.tConst kn inst)) (Some (Ast.tConst kn inst)))
 (continued : template_local_exec (TemplatePartial.p_application_step declarations universes Γ (Ast.tConst kn inst) args)
   (Some (Ast.mkApps (Ast.tConst kn inst) args))) :
 template_local_call (request_whnf Γ (Ast.mkApps (Ast.tConst kn inst) args))
   (Some (Ast.mkApps (Ast.tConst kn inst) args)).
Proof.
 destruct args as [|a args]; [exact bare|].
 eapply template_generic_whnf_application with (prefix := []).
 - exact bare.
 - reflexivity.
 - exact continued.
Qed.
End Raw.

(** * The quotient eliminators seen from the Template checker *)
Section QuotSpines.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (constants : template_constants_translated Σ declarations).

(** The matched binder of an eliminator schema is the relevant [q]. *)
Lemma quot_schema_matched_binder q m e k matched u :
 (match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end) ->
 telescope_binder matched (PCUICEnvironment.quot_type q m e k)@[u] =
   Some {| binder_name := nNamed "q"; binder_relevance := Relevant |}.
Proof.
 destruct k; try contradiction; intros ->; reflexivity.
Qed.

(** The relevance the Template step reads off the eliminator's type is the
    relevance of the matched node's type, as for fixpoints. *)
Lemma template_quot_relevance_typed {Γ c u decl args T matched a Targ s} k :
 declared_constant Σ c decl -> decl.(cst_quot) = Some k ->
 (match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end) ->
 Σ ⨾ Γ ⊢ mkApps (tConst c u) args : T -> nth_error args matched = Some a ->
 Σ ⨾ Γ ⊢ a.(aa_arg) : Targ -> Σ ⨾ Γ ⊢ Targ : tSort s ->
 TemplatePartial.template_quot_relevance (trans_constant_body decl) u matched = Some (relevance_of_sort s).
Proof.
 intros declared kind index typed selected argument sorted.
 unfold TemplatePartial.template_quot_relevance. cbn [trans_constant_body Ast.Env.cst_type].
 rw -trans_subst_instance.
 destruct (quot_eliminator_schema wfΣ declared kind ltac:(destruct k; try contradiction; exact I))
   as [q [m [e [declq [_ [_ schema]]]]]].
 rw schema (trans_telescope_binder _ _ _ (quot_schema_matched_binder q m e k matched u index)).
 cbn [option_map binder_relevance].
 destruct (annotated_mkApps_head typed) as [U head].
 destruct (ComputationalSoundness.typing_principal head) as [A [principal [typedA _]]].
 depelim principal.
 match goal with H : declared_constant _ _ _ |- _ =>
   rw (PCUICNormalComplete.declared_constant_unique wfΣ declared H) in typedA end.
 destruct (annotated_typing_boundary typedA) as [S sortedA].
 destruct (PCUICFixArgumentRelevance.spine_binder_relevance wfΣ hInj hNorm args Γ (tConst c u) _ _ S matched _ a Targ T
   typed typedA sortedA (PCUICConversionChain.chain_nil _ _ _)
   ltac:(rw schema; exact (quot_schema_matched_binder q m e k matched u index)) selected argument)
   as [s' [sorted' relevant]].
 f_equal. rw -(PCUICFixArgumentRelevance.sort_relevance_unique wfΣ hInj hNorm sorted' sorted). exact (eq_sym relevant).
Qed.

Lemma template_typed_quot_relevance {Γ c u decl args T matched a Targ r} k
 (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
 (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
 (typed : Σ ⨾ Γ ⊢ mkApps (tConst c u) args : T) (selected : nth_error args matched = Some a)
 (argument : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (sorted : ∑ s, Σ ⨾ Γ ⊢ Targ : tSort s × Box (isSortRel s r)) :
 TemplatePartial.template_quot_relevance (trans_constant_body decl) u matched = Some r.
Proof.
 destruct sorted as [s [sorted [relevance]]].
 rw (template_quot_relevance_typed k declared kind index typed selected argument sorted).
 now rw relevance.
Qed.

(** The Template view of a [Quot.mk] spine agrees with the certificate's test. *)
(** A neutral term has no lift in function position, so its head is read
    alike by both views. *)
Definition template_suf_property (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_whne _ t => PCUICErasureDeterminism.spine_up_free t = true
 | _ => unit
 end.

Lemma template_certified_suf j (cert : C.certified_derivation Σ j) : template_suf_property j.
Proof.
 induction cert; cbn [template_suf_property] in *; try exact tt;
   rw ?PCUICErasureDeterminism.spine_up_free_mkApps; try reflexivity.
 all: cbn; try assumption; reflexivity.
Qed.

Lemma template_quot_mk_spine_none t (free : PCUICErasureDeterminism.spine_up_free t = true) :
 quot_mk_spineb Σ t = false -> TemplatePartial.p_quot_mk_spine declarations (trans t) = None.
Proof.
 unfold quot_mk_spineb, TemplatePartial.p_quot_mk_spine.
 destruct (decompose_app t) as [h args] eqn:dec.
 pose proof (nonapp := decompose_app_notApp _ _ _ dec).
 rw (TemplateConversionSimulations.TemplateConversionSpine.template_decompose_trans dec).
 intro blocked. destruct h; try discriminate nonapp; try reflexivity.
 all: cbn [TemplateConversionSimulations.TemplateConversionSpine.template_origin_head TemplateConversionSimulations.TemplateConversionSpine.template_origin_prefix map app trans].
 all: try (lazymatch goal with |- context [?l1 ++ ?l2] => destruct (l1 ++ l2) as [|? [|? [|? [|? ?]]]]; reflexivity end).
 all: try solve [match goal with |- context [trans_prim _ ?p] => destruct p as [? []]; reflexivity end].
 all: try solve [rw (decompose_app_inv dec) PCUICErasureDeterminism.spine_up_free_mkApps in free; discriminate free].
 destruct args as [|a1 [|a2 [|a3 [|a4 args]]]]; try reflexivity.
 destruct (template_lookup declarations k) as [[cb|m]|] eqn:found; try reflexivity.
 destruct (constants.2 _ _ found) as [decl [declared ->]].
 rw (PCUICNormalComplete.quot_kind_of_declared wfΣ declared) in blocked.
 cbn [trans_constant_body Ast.Env.cst_quot]. destruct (cst_quot decl) as [[]|]; try reflexivity.
 cbn in blocked. discriminate blocked.
Qed.

Lemma template_quot_mk_spine_some mk u' decl' mk1 mk2 mk3 :
 declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
 TemplatePartial.p_quot_mk_spine declarations (trans (mkApps (tConst mk u') [mk1; mk2; mk3])) =
   Some (trans mk3.(aa_arg)).
Proof.
 intros declared kind. rw trans_mkApps. cbn [map].
 change (trans (tConst mk u')) with (Ast.tConst mk u').
 unfold TemplatePartial.p_quot_mk_spine. rw AstUtils.decompose_app_mkApps; [reflexivity|].
 rw (constants.1 mk decl' declared).
 cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. reflexivity.
Qed.
End QuotSpines.

Section Endpoints.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Context `{model : template_local_model declarations universes}.
Context (quots : template_quot_complete declarations universes).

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

Definition template_partial_endpoint_guards_at root bound : Prop :=
 forall Γ A B n m s
   (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m s),
   (exists fields : context, Γ = fields ++ root) ->
   csize left + csize right < bound ->
   template_local_call (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans A) (trans B)) (Some (normal_form_eqb Σ n m)).

Lemma template_partial_endpoint_guards_at_weaken root small large : small <= large ->
 template_partial_endpoint_guards_at root large -> template_partial_endpoint_guards_at root small.
Proof. intros bounded ready Γ A B n m s left right extension lower.
 apply (ready Γ A B n m s left right extension). lia. Qed.

(** Further Template arguments complete a quotient eliminator when they bring
    its spine to the matched node: the Template step then reduces, so a
    neutral endpoint is only promised for spines that do not complete. *)
Definition template_spine_completes (t : term) (args : list Ast.term) : Prop :=
 match quot_kind_of Σ (decompose_app t).1 with
 | Some QuotLift => #|(decompose_app t).2| < 6 /\ 6 <= #|(decompose_app t).2| + #|args|
 | Some QuotInd => #|(decompose_app t).2| < 5 /\ 5 <= #|(decompose_app t).2| + #|args|
 | _ => False end.

Definition template_partial_neutral_endpoint Γ t : Prop :=
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t)) /\
 (PCUICNormalSyntax.isFixApp t = false -> forall args, ~ template_spine_completes t args ->
   template_local_call (request_whnf (trans_local Γ) (Ast.mkApps (trans t) args))
     (Some (Ast.mkApps (trans t) args))).

Lemma template_spine_completes_app na sA sB A B f a args :
 quot_eliminator_headb Σ f = false ->
 template_spine_completes f (trans a :: args) ->
 template_spine_completes (tApp na sA sB A B f a) args.
Proof.
 unfold template_spine_completes, quot_eliminator_headb.
 pose proof (shape := mkApps_decompose_app f).
 destruct (decompose_app f) as [h l] eqn:dec. cbn [fst snd] in shape |- *.
 pose proof (nonapp := decompose_app_notApp _ _ _ dec).
 change (tApp na sA sB A B f a) with (mkApps f [mk_app_annot na sA sB A B a]).
 rw shape -mkApps_app decompose_app_mkApps; [by rw nonapp|]. cbn [fst snd]. rw length_app. cbn [length].
 destruct (quot_kind_of Σ h) as [[]|]; try contradiction; intro plain; apply Nat.eqb_neq in plain; lia.
Qed.

Lemma template_partial_endpoint_ordinary Γ t
 (ordinary : match trans t with Ast.tApp _ _ | Ast.tLambda _ _ _ | Ast.tFix _ _ | Ast.tConst _ _ => False | _ => True end)
 (bare : template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t))) :
 template_partial_neutral_endpoint Γ t.
Proof.
 split; [exact bare|]. intros nonfix args _.
 exact (template_partial_ordinary_spine declarations universes _ _ _ ordinary bare).
Qed.

(** A bodyless constant is an endpoint; a quotient eliminator only until its
    spine completes. *)
Lemma template_partial_endpoint_constant Γ c u decl
 (lookup : template_lookup declarations c = Some (Ast.Env.ConstantDecl (trans_constant_body decl)))
 (declared : declared_constant Σ c decl) (axiom : decl.(cst_body) = None) :
 template_partial_neutral_endpoint Γ (tConst c u).
Proof.
 assert (bare : template_local_call (request_whnf (trans_local Γ) (Ast.tConst c u)) (Some (Ast.tConst c u))).
 { apply template_generic_whnf_axiom with (cb := trans_constant_body decl); [exact lookup|].
   change (option_map trans decl.(cst_body) = None). now rw axiom. }
 split; [exact bare|]. intros _ args incomplete.
 change (trans (tConst c u)) with (Ast.tConst c u).
 destruct args as [|a args]; [exact bare|].
 eapply template_generic_whnf_application with (prefix := []); [exact bare|reflexivity|].
 unfold template_spine_completes in incomplete. cbn [decompose_app decompose_app_rec fst snd length] in incomplete.
 rw (PCUICNormalComplete.quot_kind_of_declared wfΣ declared) in incomplete.
 destruct decl.(cst_quot) as [[]|] eqn:kind.
 1,2,5: apply template_generic_application_constant_plain with (cb := trans_constant_body decl);
   [exact lookup|cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; exact I].
 - destruct (nth_error (a :: args) 5) as [arg|] eqn:selected.
   + exfalso. apply incomplete. split; [lia|].
     assert (5 < S #|args|) by (change (5 < #|a :: args|); apply nth_error_Some; rw selected; discriminate). lia.
   + eapply template_generic_application_quot_short with (cb := trans_constant_body decl);
       [exact lookup|unfold template_quot_matched; cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; reflexivity|exact selected|exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate))].
 - destruct (nth_error (a :: args) 4) as [arg|] eqn:selected.
   + exfalso. apply incomplete. split; [lia|].
     assert (4 < S #|args|) by (change (4 < #|a :: args|); apply nth_error_Some; rw selected; discriminate). lia.
   + eapply template_generic_application_quot_short with (cb := trans_constant_body decl);
       [exact lookup|unfold template_quot_matched; cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; reflexivity|exact selected|exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate))].
Qed.

(** An eliminator whose application step stops on every extension of its
    spine is an endpoint. *)
Lemma template_partial_endpoint_quot Γ c u decl k nodes
 (lookup : template_lookup declarations c = Some (Ast.Env.ConstantDecl (trans_constant_body decl)))
 (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
 (stuck : forall extra, template_local_exec
   (TemplatePartial.p_application_step declarations universes (trans_local Γ) (Ast.tConst c u)
     (map (fun a => trans a.(aa_arg)) nodes ++ extra))
   (Some (Ast.mkApps (Ast.tConst c u) (map (fun a => trans a.(aa_arg)) nodes ++ extra)))) :
 template_partial_neutral_endpoint Γ (mkApps (tConst c u) nodes).
Proof.
 assert (bare : template_local_call (request_whnf (trans_local Γ) (Ast.tConst c u)) (Some (Ast.tConst c u))).
 { apply template_generic_whnf_axiom with (cb := trans_constant_body decl).
   - exact lookup.
   - change (option_map trans decl.(cst_body) = None).
     now rw (PCUICNormalComplete.quot_constant_body wfΣ declared kind). }
 split.
 - rw trans_mkApps. change (trans (tConst c u)) with (Ast.tConst c u).
   apply template_partial_constant_spine_stop; [exact bare|].
   specialize (stuck []). rw app_nil_r in stuck. exact stuck.
 - intros _ extra _. rw trans_mkApps AstUtils.mkApps_app. change (trans (tConst c u)) with (Ast.tConst c u).
   apply template_partial_constant_spine_stop; [exact bare|exact (stuck extra)].
Qed.

Lemma template_partial_endpoint_fix Γ ds idx args
 (bare : template_local_call (request_whnf (trans_local Γ) (trans (mkApps (tFix ds idx) args)))
   (Some (trans (mkApps (tFix ds idx) args)))) :
 template_partial_neutral_endpoint Γ (mkApps (tFix ds idx) args).
Proof.
 split; [exact bare|]. unfold PCUICNormalSyntax.isFixApp. rw head_mkApps. discriminate.
Qed.

(** A spine of one node on a value cannot be an eliminator completed by it:
    the eliminators are stuck on the matched node, whose extension is
    excluded by the certificate's head test. *)
Lemma template_spine_completes_nil t : ~ template_spine_completes t [].
Proof.
 unfold template_spine_completes. destruct (quot_kind_of Σ _) as [[]|]; cbn [length]; lia.
Qed.

(** The stuck eliminator cases of the endpoint theorem: the Template step
    reduces the matched node to itself and finds no [Quot.mk] spine, or the
    node is irrelevant and the step stops at once. Both lemmas and the
    tactics applying them serve the partial and the staged endpoint
    theorems, so the tactics take the lemma, applied to the environment
    facts of the caller, as an argument. *)
Lemma template_partial_endpoint_quot_stuck (constants : template_constants_translated Σ declarations)
  Γ c u decl k nodes node matched T
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
  (selected : nth_error nodes matched = Some node)
  (typed : Σ ⨾ Γ ⊢ mkApps (tConst c u) nodes : T)
  (blocked : quot_mk_spineb Σ node.(aa_arg) = false)
  (free : PCUICErasureDeterminism.spine_up_free node.(aa_arg) = true)
  (bare : template_local_call (request_whnf (trans_local Γ) (trans node.(aa_arg))) (Some (trans node.(aa_arg)))) :
  template_partial_neutral_endpoint Γ (mkApps (tConst c u) nodes).
Proof.
  destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
  pose proof (relevance := template_quot_relevance_typed wfΣ hInj hNorm k declared kind index typed selected argument sorted).
  pose proof (lookup := constants.1 c decl declared).
  assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) nodes) matched = Some (trans node.(aa_arg))).
  { now rw nth_error_map selected. }
  apply (template_partial_endpoint_quot Γ c u decl k nodes lookup declared kind).
  intros extra.
  assert (selected' : nth_error (map (fun a => trans a.(aa_arg)) nodes ++ extra) matched = Some (trans node.(aa_arg))).
  { rw nth_error_app1; [apply nth_error_Some; rw raw_selected; discriminate|exact raw_selected]. }
  destruct (relevance_of_sort node.(aa_sdom)) eqn:rel.
  - eapply template_generic_application_quot_stuck with (cb := trans_constant_body decl) (matched := matched).
    + exact lookup.
    + unfold template_quot_matched. cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. exact index.
    + exact selected'.
    + exact relevance.
    + exact bare.
    + exact (template_quot_mk_spine_none wfΣ constants _ free blocked).
    + exact (template_spine_selected_split _ _ _ selected').
    + exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
  - eapply template_generic_application_quot_irrelevant with (cb := trans_constant_body decl) (matched := matched).
    + exact lookup.
    + unfold template_quot_matched. cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. exact index.
    + exact selected'.
    + exact relevance.
    + exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
Qed.

Lemma template_partial_endpoint_quot_irrelevant (constants : template_constants_translated Σ declarations)
  Γ c u decl k nodes node matched T Tq
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
  (selected : nth_error nodes matched = Some node)
  (typed : Σ ⨾ Γ ⊢ mkApps (tConst c u) nodes : T)
  (argument : Σ ⨾ Γ ⊢ node.(aa_arg) : Tq) (irrelevant : is_irrelevant typing Σ Γ Tq) :
  template_partial_neutral_endpoint Γ (mkApps (tConst c u) nodes).
Proof.
  pose proof (relevance := template_typed_quot_relevance wfΣ hInj hNorm k declared kind index typed selected argument irrelevant).
  pose proof (lookup := constants.1 c decl declared).
  apply (template_partial_endpoint_quot Γ c u decl k nodes lookup declared kind).
  intros extra.
  eapply template_generic_application_quot_irrelevant with (cb := trans_constant_body decl) (matched := matched).
  - exact lookup.
  - unfold template_quot_matched. cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. exact index.
  - rw nth_error_app1; [rw length_map; apply nth_error_Some; rw selected; discriminate|].
    now rw nth_error_map selected.
  - exact relevance.
  - exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
Qed.

Lemma template_sorted_relevant {Γ A s} :
 Σ ⨾ Γ ⊢ A : tSort s -> isSortRel s Relevant -> is_relevant typing Σ Γ A.
Proof. intros h r. exists s. split; [exact h|constructor; exact r]. Qed.

(** Relevance is a property of the term, not of the type chosen for it. *)
Lemma template_relevant_transfer {Γ t A B} :
 Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ t : B -> is_relevant typing Σ Γ A -> is_relevant typing Σ Γ B.
Proof.
 intros hA hB rA. destruct (annotated_typing_boundary (wfΣ := wfΣ) hB) as [s hs].
 destruct (relevance_of_sort s) eqn:er.
 - exact (template_sorted_relevant hs er).
 - exfalso. refine (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj hA hB rA _).
   exists s. split; [exact hs|constructor; exact er].
Qed.

(** The head of a relevant application spine is relevant. *)
Lemma template_mkApps_head_relevant {Γ f args T F} :
 Σ ⨾ Γ ⊢ mkApps f args : T -> is_relevant typing Σ Γ T ->
 Σ ⨾ Γ ⊢ f : F -> is_relevant typing Σ Γ F.
Proof.
 induction args as [|a args ih] in f, T, F |- *; intros typed rel hf.
 - exact (template_relevant_transfer typed hf rel).
 - cbn [mkApps] in typed.
   destruct (TemplateConversionSimulations.TemplateConversionSpine.template_mkApps_components_typed typed) as [[G prefix] _].
   pose proof (ih _ _ _ typed rel prefix) as relG.
   exact (template_relevant_transfer (annotated_app_head prefix) hf
     (PCUICErasureNormalDeterminism.app_function_relevant wfΣ hNorm hInj prefix relG)).
Qed.

(** The scrutinee of a relevant projection is relevant. *)
Lemma template_projection_scrutinee_relevant {Γ p u pars s c A T} :
 Σ ⨾ Γ ⊢ tProj p u pars s c : A -> is_relevant typing Σ Γ A ->
 Σ ⨾ Γ ⊢ c : T -> is_relevant typing Σ Γ T.
Proof.
 intros typed rel hc.
 destruct (annotated_projection_inversion typed) as [md [id [cd [pd [_ [_ [scrutinee _]]]]]]].
 exact (template_relevant_transfer scrutinee hc
   (PCUICErasureNormalDeterminism.projection_record_relevant wfΣ hNorm hInj typed rel)).
Qed.

(** The scrutinee of a neutral match on a relevant inductive is relevant. *)
Lemma template_case_scrutinee_relevant {Γ ci p c brs U T mdecl idecl} :
 declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
 Σ ⨾ Γ ⊢ tCase ci p c brs : U -> Σ ⨾ Γ ⊢ c : T -> is_relevant typing Σ Γ T.
Proof.
 intros d hrel ht hc.
 destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hdi [hp [hc' _]]]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [rI hI].
 pose proof d as dg. pose proof hdi as dg'.
 unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
 destruct (PCUICGlobalEnv.declared_inductive_inj dg dg') as [-> ->].
 exact (template_relevant_transfer hc' hc (ComputationalSoundness.annotated_ind_is_relevant wfΣ hdi hrel hI)).
Qed.

Local Ltac quot_stuck_endpoint stuck typed cert IH ready :=
 lazymatch goal with
 | d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some ?k,
   blocked : quot_mk_spineb _ (aa_arg ?node) = false
   |- template_partial_neutral_endpoint ?Γ (mkApps (tConst ?c ?ui) ?nodes) =>
   let m := lazymatch k with QuotLift => constr:(5) | QuotInd => constr:(4) end in
   let bound := lazymatch k with QuotLift => constr:(7) | QuotInd => constr:(6) end in
   let child_ready := fresh "child_ready" in
   assert (child_ready : template_partial_endpoint_guards_at Γ (certified_derivation_size _ cert));
   [eapply template_partial_endpoint_guards_at_weaken; [|exact ready];
    change (certified_derivation_size _ cert <= S (bound + certified_derivation_size _ cert)); lia|];
   let argument := fresh "argument" in
   let sorted := fresh "sorted" in
   destruct (ComputationalSoundness.annotated_mkApps_argument typed (n := m) (a := node) eq_refl)
     as [argument sorted];
   exact (stuck Γ c ui decl k nodes node m _ d e eq_refl eq_refl typed blocked
     (template_certified_suf _ cert) (proj1 (IH child_ready _ argument
       (template_sorted_relevant sorted
         (PCUICErasureMismatch.quot_lift_argument_relevant wfΣ hNorm hInj d e typed)))))
 end.

Local Ltac quot_irrelevant_endpoint irrelevant typed :=
 lazymatch goal with
 | d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some ?k,
   argument : typing _ _ (aa_arg ?node) ?Tq, proof : is_irrelevant _ _ _ ?Tq
   |- template_partial_neutral_endpoint ?Γ (mkApps (tConst ?c ?ui) ?nodes) =>
   let m := lazymatch k with QuotLift => constr:(5) | QuotInd => constr:(4) end in
   exact (irrelevant Γ c ui decl k nodes node m _ _ d e eq_refl eq_refl typed argument proof)
 end.

(** A neutral at a relevant type. Relevance excludes the [Quot.ind] spine
    stuck on a non-principal [Quot.mk] node, which the Template step, blind
    to annotations, reduces: such a spine is a proof
    ([quot_ind_relevant_absurd]). *)
Definition template_partial_neutral_endpoint_statement_at j (cert : C.certified_derivation Σ j) : Prop :=
 match j as j0 return C.certified_derivation Σ j0 -> Prop with
 | C.nj_whne Γ t => fun cert => template_partial_endpoint_guards_at Γ (csize cert) ->
     forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T -> template_partial_neutral_endpoint Γ t
 | _ => fun _ => True
 end cert.

Theorem template_partial_certified_neutral_endpoint_at j (cert : C.certified_derivation Σ j) :
 template_partial_neutral_endpoint_statement_at j cert.
Proof.
 induction cert; cbn [template_partial_neutral_endpoint_statement_at] in *; try exact I.
 - intros ready T typed hr. clear ready. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   apply template_generic_whnf_assumption with (d := trans_decl decl).
   + unfold trans_local. now rw nth_error_map selected.
   + change (option_map trans decl.(decl_body) = None). now rw empty.
 - intros ready T typed hr. exact (template_partial_endpoint_constant Γ c u decl (template_declared_constant wfΣ translated c decl d) d e).
 - intros ready T typed hr.
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   assert (child_ready : template_partial_endpoint_guards_at Γ (csize cert)).
   { eapply template_partial_endpoint_guards_at_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   destruct (IHcert child_ready _ (annotated_app_head typed)
     (PCUICErasureNormalDeterminism.app_function_relevant wfΣ hNorm hInj typed hr)) as [bare spine].
   change (template_partial_neutral_endpoint Γ (mkApps f [mk_app_annot na sA sB A B a])).
   unfold template_partial_neutral_endpoint. rw trans_mkApps. cbn [map aa_arg]. split.
   + apply (spine e [trans a]). intro completes.
     match goal with plain : quot_eliminator_headb _ _ = false |- _ =>
       exact (template_spine_completes_nil _ (template_spine_completes_app na sA sB A B f a [] plain completes)) end.
   + intros nonfix args incomplete. rw AstUtils.mkApps_app. apply (spine e (trans a :: args)).
     intro completes. apply incomplete.
     match goal with plain : quot_eliminator_headb _ _ = false |- _ =>
       exact (template_spine_completes_app na sA sB A B f a args plain completes) end.
 - intros ready U typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   assert (child_ready : template_partial_endpoint_guards_at Γ (csize cert)).
   { eapply template_partial_endpoint_guards_at_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   pose proof (bare := proj1 (IHcert child_ready T t (template_case_scrutinee_relevant d e typed t))).
   destruct (template_declared_inductive wfΣ translated d)
     as [rawmd [rawid [[block raw] lookup]]].
   apply template_generic_whnf_case.
   pose proof (shape := template_certified_neutral_type_head _ _ cert).
   unfold template_supported_type_head in shape.
   destruct (AstUtils.decompose_app (trans c)) as [h args] eqn:parts.
   eapply template_generic_case_stuck; [exact lookup| |exact bare|exact parts|].
   + rw (template_translated_relevance _ _ _ _ _ _ raw). exact e.
   + destruct h; try contradiction; exact I.
 - intros ready T typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   pose proof (compared := ready _ _ _ _ _ _ cert1 cert2 ltac:(eexists; reflexivity)
     ltac:(change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2 + csize cert3)); lia)).
   pose proof (run := template_partial_certified_singleton wfΣ translated Γ ci p c brs d _
     (trans (tCase ci p c brs)) compared
     ltac:(intro accepted; unfold normal_case_guard in e; congruence)).
   unfold normal_case_guard in e. now rw e in run.
 - intros ready T typed hr. subst brs. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (template_declared_inductive wfΣ translated d)
     as [rawmd [rawid [[block raw] lookup]]].
   apply template_generic_whnf_case.
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ raw) e.
   assert (empty : rawid.(Ast.Env.ind_ctors) = []).
   { rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) e0. reflexivity. }
   rw empty. template_local_constructor.
 - intros ready T typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (annotated_projection_inversion typed)
     as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   assert (child_ready : template_partial_endpoint_guards_at Γ (csize cert)).
   { eapply template_partial_endpoint_guards_at_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   pose proof (bare := proj1 (IHcert child_ready _ scrutinee
     (PCUICErasureNormalDeterminism.projection_record_relevant wfΣ hNorm hInj typed hr))).
   eapply template_generic_whnf_projection; [exact bare|].
   pose proof (shape := template_certified_neutral_type_head _ _ cert).
   unfold template_supported_type_head in shape.
   destruct (AstUtils.decompose_app (trans c)) as [h args] eqn:parts.
   eapply template_generic_projection_stuck; [exact parts|].
   destruct h; try contradiction; exact I.
 - intros ready T typed hr.
   change (template_partial_neutral_endpoint Γ (mkApps (tFix mfix idx) [])).
   apply template_partial_endpoint_fix. apply template_generic_whnf_leaf. exact I.
 - intros ready T typed hr. apply template_partial_endpoint_fix. rw trans_mkApps.
   apply template_partial_fix_spine_stop.
   apply template_generic_application_fix_short with (rarg := narg) (value := trans fn).
   + rw trans_unfold_fix e. reflexivity.
   + rw -map_map nth_error_map e0. reflexivity.
 - intros ready T typed hr.
   change (template_partial_endpoint_guards_at Γ (S (csize cert))) in ready.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj hNorm typed e selected argument sorted).
   assert (child_ready : template_partial_endpoint_guards_at Γ (csize cert)).
   { eapply template_partial_endpoint_guards_at_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   apply template_partial_endpoint_fix. rw trans_mkApps. apply template_partial_fix_spine_stop.
   assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans annot.(aa_arg))).
   { now rw nth_error_map selected. }
   destruct (relevance_of_sort annot.(aa_sdom)) eqn:sort_rel.
   + pose proof (bare := proj1 (IHcert child_ready _ argument (template_sorted_relevant sorted sort_rel))).
     pose proof (shape := template_certified_neutral_type_head _ _ cert).
     unfold template_supported_type_head in shape.
     destruct (AstUtils.decompose_app (trans annot.(aa_arg))) as [h fields] eqn:parts.
     rw parts in shape. cbn [fst] in shape.
     assert (blocked : template_local_exec
       (TemplatePartial.p_application_step declarations universes (trans_local Γ)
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
 - intros ready T typed hr. apply template_partial_endpoint_fix. rw trans_mkApps.
   apply template_partial_fix_spine_stop.
   eapply template_generic_application_fix_irrelevant.
   + rw trans_unfold_fix e. reflexivity.
   + now rw nth_error_map e0.
   + exact (template_typed_fix_relevance wfΣ hInj hNorm typed e e0 t i).
 (** The eliminators stuck on their matched node: the Template step reduces
     that node to itself and finds no [Quot.mk] spine, or finds it irrelevant. *)
 - intros ready T typed hr. quot_stuck_endpoint (template_partial_endpoint_quot_stuck (template_constants_of_translation wfΣ translated)) typed cert IHcert ready.
 - intros ready T typed hr. quot_irrelevant_endpoint (template_partial_endpoint_quot_irrelevant (template_constants_of_translation wfΣ translated)) typed.
 - intros ready T typed hr. exfalso.
   refine (PCUICErasureNormalDeterminism.quot_ind_relevant_absurd wfΣ hNorm hInj _ _ typed hr); eassumption.
 - intros ready T typed hr. quot_irrelevant_endpoint (template_partial_endpoint_quot_irrelevant (template_constants_of_translation wfΣ translated)) typed.
Qed.

(** A typed arity is a relevant type (the sorted twin of
    [PCUICErasureNormalDeterminism.arity_relevant], which needs no head
    injectivity). *)
Lemma template_arity_relevant B : forall Γ s sT, arity_concl B = Some s ->
 Σ ⨾ Γ ⊢ B : tSort sT -> is_relevant typing Σ Γ B.
Proof.
 induction B; intros Γ s0 sT hc hT; try discriminate hc.
 - match goal with |- is_relevant _ _ _ (tSort ?u) =>
     exists (Sort.super u); split;
     [exact (type_Sort _ _ _ (typing_wf_local hT) (PCUICWfUniverses.typing_sort_wf wfΣ hT))
     |constructor; destruct u; reflexivity] end.
 - cbn [arity_concl] in hc.
   pose proof (hB := PCUICTelescopeWf.inversion_Prod_codom hT).
   pose proof (hj := ComputationalSoundness.inversion_Prod_dom hT).
   destruct (IHB2 _ _ _ hc hB) as [S [hS [rS]]].
   match goal with |- is_relevant _ _ _ (tProd _ ?u ?v _ _) =>
     exists (Sort.sort_of_product u v) end. split.
   + eapply type_Prod; eassumption.
   + constructor. cbn in rS |- *.
     rw PCUICErasureNormalDeterminism.relevance_sort_of_product. rw -rS. symmetry.
     exact (PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj
       (PCUICConversionChain.chain_nil _ _ _) hS hB).
Qed.

Theorem template_partial_certified_whnf_endpoint_at Γ t (normal : C.whnf Σ Γ t)
 (ready : template_partial_endpoint_guards_at Γ (S (csize normal))) T
 (typed : Σ ⨾ Γ ⊢ t : T) (relevant : is_relevant typing Σ Γ T) :
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t)).
Proof.
 (* An arity lift erases to its function, whose certificate is the premise
    of the lift's (TO_REVIEW notes 89 and 94): induction on the size. *)
 pose proof (le_n (csize normal)) as bound. revert bound.
 generalize (csize normal) at 2. intros n bound.
 revert Γ t normal bound ready T typed relevant.
 induction n as [n later] using lt_wf_ind. intros Γ t normal bound ready T typed relevant.
 depelim normal.
 all: try solve [apply template_generic_whnf_leaf; exact I].
 all: try solve [match goal with |- context [trans (tPrim ?q)] => destruct q as [? []] end; apply template_generic_whnf_leaf; exact I].
 - assert (child_ready : template_partial_endpoint_guards_at Γ (csize normal)).
   { eapply template_partial_endpoint_guards_at_weaken; [|exact ready].
     change (csize normal <= S (S (csize normal))). lia. }
   exact (proj1 (template_partial_certified_neutral_endpoint_at _ normal child_ready T typed relevant)).
 - apply template_generic_whnf_atomic_spine. exact I.
 - apply template_generic_whnf_atomic_spine. exact I.
 - rw trans_mkApps. apply template_generic_whnf_atomic_spine. exact I.
 (** A lift translates to its code, which is typed at a sort and so relevant. *)
 - change (trans (tUp s s' A)) with (trans A).
   assert (child_ready : template_partial_endpoint_guards_at Γ (csize normal)).
   { eapply template_partial_endpoint_guards_at_weaken; [|exact ready].
     change (csize normal <= S (S (csize normal))). lia. }
   pose proof (code := PCUICErasureNormalDeterminism.up_code_typing typed).
   exact (proj1 (template_partial_certified_neutral_endpoint_at _ normal child_ready _ code
     (PCUICErasureNormalDeterminism.sort_relevant wfΣ code))).
 - change (trans (tUp s s' (tInd i u args))) with (trans (tInd i u args)).
   cbn [trans]. rw ?trans_mkApps. apply template_generic_whnf_atomic_spine. exact I.
 - change (trans (tUpA T s' f)) with (trans f).
   destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na & sA & sB & A & B & s & sT & sU & -> & hf & hT & hc & _).
   refine (later (csize normal) _ Γ f normal (le_n _) _ _ hf
     (template_arity_relevant (tProd na sA sB A B) _ _ _ hc hT)).
   + change (S (csize normal) <= n) in bound. lia.
   + eapply template_partial_endpoint_guards_at_weaken; [|exact ready].
     change (S (csize normal) <= S (S (csize normal))). lia.
Qed.


Definition template_partial_neutral_endpoint_statement j (cert : C.certified_derivation Σ j) : Prop :=
 match j as j0 return C.certified_derivation Σ j0 -> Prop with
 | C.nj_whne Γ t => fun cert => template_partial_endpoint_guards (csize cert) ->
     forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T -> template_partial_neutral_endpoint Γ t
 | _ => fun _ => True
 end cert.

Theorem template_partial_certified_neutral_endpoint j (cert : C.certified_derivation Σ j) :
 template_partial_neutral_endpoint_statement j cert.
Proof.
  pose proof (scoped := template_partial_certified_neutral_endpoint_at j cert).
  destruct j; cbn [template_partial_neutral_endpoint_statement_at
    template_partial_neutral_endpoint_statement] in scoped |- *; try exact I.
  intros ready. apply scoped.
  intros Δ A B n m s left right _ below. exact (ready Δ A B n m s left right below).
Qed.

Theorem template_partial_certified_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
 (ready : template_partial_endpoint_guards (S (csize normal))) T
 (typed : Σ ⨾ Γ ⊢ t : T) (relevant : is_relevant typing Σ Γ T) :
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t)).
Proof.
  refine (template_partial_certified_whnf_endpoint_at Γ t normal _ T typed relevant).
  intros Δ A B n m s left right _ below. exact (ready Δ A B n m s left right below).
Qed.

End Endpoints.

(** The same tactics, for the staged endpoint theorem. *)
Ltac quot_stuck_endpoint stuck typed cert IH ready wf norm inj :=
 lazymatch goal with
 | d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some ?k,
   blocked : quot_mk_spineb _ (aa_arg ?node) = false
   |- template_partial_neutral_endpoint ?Γ (mkApps (tConst ?c ?ui) ?nodes) =>
   let m := lazymatch k with QuotLift => constr:(5) | QuotInd => constr:(4) end in
   let bound := lazymatch k with QuotLift => constr:(7) | QuotInd => constr:(6) end in
   let child_ready := fresh "child_ready" in
   assert (child_ready : template_partial_endpoint_guards (certified_derivation_size _ cert));
   [eapply template_partial_endpoint_guards_weaken; [|exact ready];
    change (certified_derivation_size _ cert <= S (bound + certified_derivation_size _ cert)); lia|];
   let argument := fresh "argument" in
   let sorted := fresh "sorted" in
   destruct (ComputationalSoundness.annotated_mkApps_argument typed (n := m) (a := node) eq_refl)
     as [argument sorted];
   exact (stuck Γ c ui decl k nodes node m _ d e eq_refl eq_refl typed blocked
     (template_certified_suf _ cert) (proj1 (IH child_ready _ argument
       (template_sorted_relevant sorted
         (PCUICErasureMismatch.quot_lift_argument_relevant wf norm inj d e typed)))))
 end.

Ltac quot_irrelevant_endpoint irrelevant typed :=
 lazymatch goal with
 | d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some ?k,
   argument : typing _ _ (aa_arg ?node) ?Tq, proof : is_irrelevant _ _ _ ?Tq
   |- template_partial_neutral_endpoint ?Γ (mkApps (tConst ?c ?ui) ?nodes) =>
   let m := lazymatch k with QuotLift => constr:(5) | QuotInd => constr:(4) end in
   exact (irrelevant Γ c ui decl k nodes node m _ _ d e eq_refl eq_refl typed argument proof)
 end.


End TemplateConversionPartialEndpoint.

Module TemplateConversionPartialIota.
Arguments existT {A P}.
(** Relevant iota follows translated constructor and branch metadata. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICGlobalEnv PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICEquality PCUICCtxInst PCUICUnivSubst PCUICBranchInstantiation.
Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialSimulation TemplateConversionFoundations.TemplateConversionTranslation TemplateCheckCompleteness PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Iota.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_iota Γ ci p c brs md id cd br k inst args result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
 (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev md.(ind_params)@[p.(puinst)]))
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (instances : template_masked_compare universes ci.(ci_ind) inst p.(puinst) = Some true)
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
 rw computed /=.
 unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
 rw reduct. apply template_generic_head. exact reduced.
Qed.

Theorem template_partial_typed_iota
 {Γ ci p brs md id br k inst args T} result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : T)
 (instances : template_masked_compare universes ci.(ci_ind) inst p.(puinst) = Some true)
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
From MetaRocq.SafeChecker Require TemplateCheckCompleteness.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionComparisonRanks.TemplateConversionSingletonProgress TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionFixProgress TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionEnvironment PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionSpine TemplateConversionVerdicts.TemplateConversionWhnfApplication TemplateConversionHeadRanks.TemplateConversionCongruenceProgress TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionApplication TemplateCheckCompleteness TemplateConversionComparisonRanks.TemplateConversionRankProgress TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialCongruence TemplateConversionPartialEndpoint TemplateConversionPartialOrder TemplateConversionPartialReduction TemplateConversionPartialSimulation TemplateConversionPartialIota TemplateConversionPartialSingleton PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Progress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation universes := (template_universes Σ).
Context `{model : template_local_model declarations universes}.
Context (quots : template_quot_complete declarations universes).

(** The head evaluator makes head tasks and singleton type comparisons.
    Value comparison requests belong to the comparison part of the induction. *)
Definition template_partial_head_call_progress (task : template_task (Σ := Σ)) : Prop :=
 match task with
 | task_head Γ t h => forall A, Σ ⨾ Γ ⊢ t : A -> is_relevant typing Σ Γ A ->
   template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans h.(head_task_end)))
 | task_types Γ A B s h =>
   template_local_call (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans A) (trans B))
     (Some (normal_form_eqb Σ h.(type_task_left_form) h.(type_task_right_form)))
 | task_values _ _ _ _ _ _ => True
 end.

Definition template_head_child_context Γ (child : template_task (Σ := Σ)) : Prop :=
  match child with
  | task_head Δ _ _ => Δ = Γ
  | task_types Δ _ _ _ _ => exists fields : context, Δ = fields ++ Γ
  | task_values _ _ _ _ _ _ => True
  end.

Lemma template_partial_head_context_progress_at Γ t T (F : term -> term)
  (typed_child : Σ ⨾ Γ ⊢ t : T)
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
  (relevant_child : forall A, Σ ⨾ Γ ⊢ F t : A -> is_relevant typing Σ Γ A -> is_relevant typing Σ Γ T)
  (earlier : forall child, template_task_lt child (task_head Γ (F t) parent) -> template_head_child_context Γ child ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ (F t) parent).
Proof.
  intros A typed relevant.
  pose proof (relevant_T := relevant_child A typed relevant).
  pose proof (child_ready := earlier _ inner_smaller eq_refl T typed_child relevant_T).
  pose proof (endpoint_smaller := template_head_endpoint_smaller Γ t inner _ inner_smaller).
  pose proof (endpoint_typed := template_retained_red_typing wfΣ hInj hHeads hNorm hComparison _ inner.(head_task_red) T typed_child).
  pose proof (endpoint_ready := earlier _ endpoint_smaller eq_refl T endpoint_typed relevant_T).
  pose proof (same := template_generic_head_equal_value declarations universes (trans_local Γ)
    _ _ (trans inner.(head_task_end)) child_ready endpoint_ready).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ _ _ prefix reduces parent)
    as [residual [endpoint residual_smaller]].
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hHeads hNorm hComparison _ prefix A typed).
  pose proof (continued := earlier _ residual_smaller eq_refl A residual_typed relevant).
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
  (earlier : forall child, template_task_lt child (task_head Γ (mkApps h args) parent) -> template_head_child_context Γ child ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ (mkApps h args) parent).
Proof.
  intros A typed relevant.
  destruct (template_mkApps_components_typed typed) as [[F head_typed] arguments_typed].
  pose proof (head_ready := earlier _ inner_smaller eq_refl F head_typed
    (template_mkApps_head_relevant wfΣ hInj hNorm typed relevant head_typed)).
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun f => mkApps f args) (fun f g step => template_head_step_mkApps Γ f g args step))
    as [prefix same_length].
  destruct (template_head_after_prefix wfΣ hNorm hInj _ prefix parent)
    as [residual [[endpoint bounded] strict]].
  assert (smaller : template_head_task_size residual < template_head_task_size parent).
  { apply strict. now rw same_length. }
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hHeads hNorm hComparison _ prefix A typed).
  assert (residual_lower : template_task_lt
    (task_head Γ _ residual) (task_head Γ (mkApps h args) parent)) by (now left).
  pose proof (continued := earlier _ residual_lower eq_refl A residual_typed relevant).
  rw endpoint in continued.
  change (template_local_call (request_whnf (trans_local Γ) (trans (mkApps h args)))
    (Some (trans parent.(head_task_end)))).
  rw trans_mkApps. rw trans_mkApps in continued.
  exact (template_generic_whnf_spine declarations universes (trans_local Γ)
    (trans h) (trans inner.(head_task_end)) _ _ head_ready continued).
Qed.

Theorem template_partial_reducing_projection Γ p u pars s c T
  (typed_child : Σ ⨾ Γ ⊢ c : T)
  (parent : template_head_task (Σ := Σ) Γ (tProj p u pars s c))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun c => tProj p u pars s c) (fun x y step => C.dn_step_proj Σ Γ p u pars s x y step))
    as [prefix same_length].
  eapply (template_partial_head_context_progress_at Γ c T (fun c => tProj p u pars s c)
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intro equal.
    exact (template_generic_head_equal_projection declarations universes (trans_local Γ)
      p (trans c) (trans inner.(head_task_end)) equal).
  - intros X typed relevant.
    exact (template_projection_scrutinee_relevant wfΣ hInj hNorm typed relevant typed_child).
  - exact earlier.
Qed.

Theorem template_partial_reducing_case Γ ci p c brs T md id
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) (typed_child : Σ ⨾ Γ ⊢ c : T)
  (parent : template_head_task (Σ := Σ) Γ (tCase ci p c brs))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun c => typing Σ Γ c T) (fun c => tCase ci p c brs) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed step)
    (fun x y typed step => C.dn_step_case Σ Γ ci p x y brs T md id declared relevant typed step))
    as [prefix same_length].
  eapply (template_partial_head_context_progress_at Γ c T (fun c => tCase ci p c brs)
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
  - intros X typed scrutinee_relevant.
    exact (template_case_scrutinee_relevant wfΣ hInj hNorm declared relevant typed typed_child).
  - exact earlier.
Qed.

Lemma template_partial_fix_argument_equal Γ ds idx pre a suffix a' fn T Targ
 (typed : Σ ⨾ Γ ⊢ mkApps (tFix ds idx) (pre ++ a :: suffix) : T)
 (unfolded : unfold_fix ds idx = Some (#|pre|,fn))
 (left : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (relevant : is_relevant typing Σ Γ Targ) :
 template_generic_head_equal declarations universes (trans_local Γ) (trans a.(aa_arg)) (trans a') ->
 template_generic_head_equal declarations universes (trans_local Γ)
   (trans (mkApps (tFix ds idx) (pre ++ a :: suffix)))
   (trans (mkApps (tFix ds idx) (pre ++ template_replace_argument a a' :: suffix))).
Proof.
 intro equal.
 assert (selected : nth_error (pre ++ a :: suffix) #|pre| = Some a).
 { clear. induction pre; cbn; auto. }
 pose proof (relevance := template_typed_fix_relevance wfΣ hInj hNorm typed unfolded selected left relevant).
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
  (typed_child : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (relevant : is_relevant typing Σ Γ Targ)
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tFix ds idx) (pre ++ a :: suffix)))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  pose (F := fun x => mkApps (tFix ds idx) (pre ++ template_replace_argument a x :: suffix)).
  destruct a as [na sa sb dom cod arg]. cbn in typed_child, inner, inner_smaller, reduces.
  change (typing Σ Γ arg Targ) in typed_child.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun x => typing Σ Γ x Targ) F typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed step)
    (fun x y typed step => C.dn_fix_arg Σ Γ ds idx pre
      (mk_app_annot na sa sb dom cod x) suffix y #|pre| fn Targ
      unfolded eq_refl typed relevant step)) as [prefix same_length].
  intros A typed rel.
  assert (context_equal :
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans arg) (trans inner.(head_task_end)) ->
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans (F arg)) (trans (F inner.(head_task_end)))).
  { exact (template_partial_fix_argument_equal Γ ds idx pre
      (mk_app_annot na sa sb dom cod arg) suffix inner.(head_task_end) fn A Targ
      typed unfolded typed_child relevant). }
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_partial_head_context_progress_at Γ arg Targ F typed_child parent inner
    inner_smaller prefix prefix_reduces context_equal (fun _ _ _ => relevant) earlier A typed rel).
Qed.

(** The same congruence for the matched node of a quotient eliminator: the
    Template step reduces that node before testing it for a [Quot.mk]
    spine, so a head equal reduct of the node yields a head equal reduct of
    the spine. *)
Lemma template_partial_quot_argument_equal (constants : template_constants_translated Σ declarations) Γ c u decl k pre a suffix a' T Targ
 (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
 (index : match k with QuotLift => #|pre| = 5 | QuotInd => #|pre| = 4 | _ => False end)
 (typed : Σ ⨾ Γ ⊢ mkApps (tConst c u) (pre ++ a :: suffix) : T)
 (left : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (relevant : is_relevant typing Σ Γ Targ) :
 template_generic_head_equal declarations universes (trans_local Γ) (trans a.(aa_arg)) (trans a') ->
 template_generic_head_equal declarations universes (trans_local Γ)
   (trans (mkApps (tConst c u) (pre ++ a :: suffix)))
   (trans (mkApps (tConst c u) (pre ++ template_replace_argument a a' :: suffix))).
Proof.
 intro equal.
 assert (selected : nth_error (pre ++ a :: suffix) #|pre| = Some a).
 { clear. induction pre; cbn; auto. }
 pose proof (relevance := template_typed_quot_relevance wfΣ hInj hNorm k declared kind index typed selected left relevant).
 rw !trans_mkApps !map_app.
 change (template_generic_head_equal declarations universes (trans_local Γ)
   (Ast.mkApps (Ast.tConst c u)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a.(aa_arg) :: map (fun a => trans a.(aa_arg)) suffix))
   (Ast.mkApps (Ast.tConst c u)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a' :: map (fun a => trans a.(aa_arg)) suffix))).
 eapply template_generic_head_equal_quot_argument with (cb := trans_constant_body decl); [| | | | |exact equal].
 - exact (constants.1 c decl declared).
 - exact (quots _ _ (constants.1 c decl declared)
     ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
 - change (option_map trans decl.(cst_body) = None).
   now rw (PCUICNormalComplete.quot_constant_body wfΣ declared kind).
 - unfold template_quot_matched. cbn. rw kind length_map. exact index.
 - rw length_map. exact relevance.
Qed.

Theorem template_partial_reducing_quot_argument (constants : template_constants_translated Σ declarations) Γ c u decl k pre a suffix Targ
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => #|pre| = 5 | QuotInd => #|pre| = 4 | _ => False end)
  (typed_child : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (relevant : is_relevant typing Σ Γ Targ)
  (steps : forall x y, Σ ⨾ Γ ⊢ x : Targ -> C.whred1 Σ Γ x y ->
    C.whred1 Σ Γ (mkApps (tConst c u) (pre ++ template_replace_argument a x :: suffix))
      (mkApps (tConst c u) (pre ++ template_replace_argument a y :: suffix)))
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tConst c u) (pre ++ a :: suffix)))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  pose (F := fun x => mkApps (tConst c u) (pre ++ template_replace_argument a x :: suffix)).
  destruct a as [na sa sb dom cod arg]. cbn in typed_child, inner, inner_smaller, reduces.
  change (typing Σ Γ arg Targ) in typed_child.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun x => typing Σ Γ x Targ) F typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed step)
    (fun x y typed step => steps x y typed step)) as [prefix same_length].
  intros A typed rel.
  assert (context_equal :
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans arg) (trans inner.(head_task_end)) ->
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans (F arg)) (trans (F inner.(head_task_end)))).
  { exact (template_partial_quot_argument_equal constants Γ c u decl k pre
      (mk_app_annot na sa sb dom cod arg) suffix inner.(head_task_end) A Targ
      declared kind index typed typed_child relevant). }
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_partial_head_context_progress_at Γ arg Targ F typed_child parent inner
    inner_smaller prefix prefix_reduces context_equal (fun _ _ _ => relevant) earlier A typed rel).
Qed.

Lemma template_partial_step_continuation Γ t u (step : C.whred1 Σ Γ t u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child)
  A (typed : Σ ⨾ Γ ⊢ t : A) (rel : is_relevant typing Σ Γ A) :
  template_local_call (request_whnf (trans_local Γ) (trans u))
    (Some (trans parent.(head_task_end))).
Proof.
  pose (prefix := C.dn_red_step Σ Γ t u u step (C.dn_red_refl Σ Γ u)).
  assert (reduces : 0 < template_red_length prefix) by (change (0 < 1); lia).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ t u prefix reduces parent)
    as [residual [endpoint smaller]].
  pose proof (reduct_typed := template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed step).
  pose proof (ready := earlier _ smaller eq_refl A reduct_typed rel). now rw endpoint in ready.
Qed.

Lemma template_partial_primitive_step Γ t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ t parent).
Proof.
  intros A typed rel.
  exact (template_partial_contraction_prefix wfΣ translated universes Γ t u contraction _
    (template_partial_step_continuation Γ t u step parent earlier A typed rel)).
Qed.

Lemma template_partial_atom_step_spine Γ t u (step : C.whred1 Σ Γ t u) args
  (atom : isApp t = false) (nonempty : args <> [])
  (parent : template_head_task (Σ := Σ) Γ (mkApps t args))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_spine_head_smaller wfΣ Γ t args nonempty parent) as [inner smaller].
  exact (template_partial_reducing_application_head Γ t args atom nonempty parent inner smaller
    (template_head_task_reduces wfΣ hNorm hInj Γ t u step inner) earlier).
Qed.

Lemma template_partial_head_transport_at Γ t u (same : t = u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  (forall child, template_task_lt child (task_head Γ u (template_head_task_transport same parent)) -> template_head_child_context Γ child ->
    template_partial_head_call_progress child) *
  (template_partial_head_call_progress (task_head Γ u (template_head_task_transport same parent)) ->
    template_partial_head_call_progress (task_head Γ t parent)).
Proof. destruct same. split; [exact earlier|exact (fun ready => ready)]. Qed.

Lemma template_partial_atom_primitive_spine Γ t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u) (atom : isApp t = false) outer
  (parent : template_head_task (Σ := Σ) Γ (mkApps t outer))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct outer as [|a outer].
  - exact (template_partial_primitive_step Γ t u step contraction parent earlier).
  - exact (template_partial_atom_step_spine Γ t u step (a :: outer) atom
      ltac:(discriminate) parent earlier).
Qed.

(** ** Progress under a lift frame

    A task for [tUp s s' x] whose sorts differ and whose code [x] is no lift
    steps by stepping [x]. Template erases the lift, so the same simulation
    serves the framed task, which keeps the induction on the step
    certificate inside the frame. *)
Lemma template_wrap_trans w x : trans (template_wrap w x) = trans x.
Proof. destruct w as [[s s']|]; reflexivity. Qed.

Lemma template_wrap_typed Γ w x A (typed : Σ ⨾ Γ ⊢ template_wrap w x : A)
  (rel : is_relevant typing Σ Γ A) :
  ∑ B, (Σ ⨾ Γ ⊢ x : B) * is_relevant typing Σ Γ B.
Proof.
  destruct w as [[s s']|]; cbn in typed.
  - pose proof (code := PCUICErasureNormalDeterminism.up_code_typing typed).
    exists (tSort s). split; [exact code|exact (PCUICErasureNormalDeterminism.sort_relevant wfΣ code)].
  - exists A. split; assumption.
Qed.

Lemma template_not_up_mkApps f args : args <> [] -> template_not_up (mkApps f args).
Proof.
  intro nonempty. destruct args as [|b args _] using rev_ind; [contradiction|].
  rw mkApps_app. exact I.
Qed.

Lemma template_not_up_spine f pre (a : app_annot) suffix :
  template_not_up (mkApps f (pre ++ a :: suffix)).
Proof. apply template_not_up_mkApps. now destruct pre. Qed.

Lemma template_partial_wrap_progress Γ w x
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w x))
  (simulated : forall A, Σ ⨾ Γ ⊢ template_wrap w x : A -> is_relevant typing Σ Γ A ->
    template_local_call (request_whnf (trans_local Γ) (trans x)) (Some (trans parent.(head_task_end)))) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  intros A typed rel. rw template_wrap_trans. exact (simulated A typed rel).
Qed.

Lemma template_partial_wrap_continuation_at Γ w t u (step : C.whred1 Σ Γ t u)
  (ready : template_wrap_ready (Σ := Σ) w t)
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w t))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child)
  A (typed : Σ ⨾ Γ ⊢ template_wrap w t : A) (rel : is_relevant typing Σ Γ A) :
  template_local_call (request_whnf (trans_local Γ) (trans u))
    (Some (trans parent.(head_task_end))).
Proof.
  pose (wstep := template_wrap_step Γ w t u ready step).
  pose (prefix := C.dn_red_step Σ Γ _ _ _ wstep (C.dn_red_refl Σ Γ (template_wrap w u))).
  assert (reduces : 0 < template_red_length prefix) by (change (0 < 1); lia).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ _ _ prefix reduces parent)
    as [residual [endpoint smaller]].
  pose proof (reduct_typed := template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed wstep).
  pose proof (next := earlier _ smaller eq_refl A reduct_typed rel).
  rewrite endpoint template_wrap_trans in next. exact next.
Qed.

Lemma template_partial_wrap_primitive_step Γ w t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u)
  (ready : template_wrap_ready (Σ := Σ) w t)
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w t))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  apply template_partial_wrap_progress. intros A typed rel.
  exact (template_partial_contraction_prefix wfΣ translated universes Γ t u contraction _
    (template_partial_wrap_continuation_at Γ w t u step ready parent earlier A typed rel)).
Qed.

Theorem template_partial_wrap_reducing_application_head Γ w h args
  (not_app : isApp h = false) (nonempty : args <> [])
  (ready : template_wrap_ready (Σ := Σ) w (mkApps h args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps h args)))
  (inner : template_head_task (Σ := Σ) Γ h)
  (inner_smaller : template_task_lt (task_head Γ h inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  apply template_partial_wrap_progress. intros A0 wtyped wrel.
  destruct (template_wrap_typed Γ w _ A0 wtyped wrel) as [A [typed relevant]].
  destruct (template_mkApps_components_typed typed) as [[F head_typed] arguments_typed].
  pose proof (head_ready := earlier _ inner_smaller eq_refl F head_typed
    (template_mkApps_head_relevant wfΣ hInj hNorm typed relevant head_typed)).
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun f => template_wrap w (mkApps f args))
    (fun f g step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (mkApps f args) (template_not_up_mkApps f args nonempty) ready)
      (template_head_step_mkApps Γ f g args step)))
    as [prefix same_length].
  destruct (template_head_after_prefix wfΣ hNorm hInj _ prefix parent)
    as [residual [[endpoint bounded] strict]].
  assert (smaller : template_head_task_size residual < template_head_task_size parent).
  { apply strict. now rw same_length. }
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hHeads hNorm hComparison _ prefix A0 wtyped).
  assert (residual_lower : template_task_lt
    (task_head Γ _ residual) (task_head Γ _ parent)) by (now left).
  pose proof (continued := earlier _ residual_lower eq_refl A0 residual_typed wrel).
  rewrite endpoint template_wrap_trans in continued.
  rw trans_mkApps. rw trans_mkApps in continued.
  exact (template_generic_whnf_spine declarations universes (trans_local Γ)
    (trans h) (trans inner.(head_task_end)) _ _ head_ready continued).
Qed.

(** When the function under an arity lift at the head of a spine reduces,
    evaluate it and continue with the caller's retained spine. The lift is
    erased, so Template sees a spine whose head reduces. *)
Theorem template_partial_wrap_reducing_lift_head_at Γ w T s' h args
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tUpA T s' h) args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tUpA T s' h) args)))
  (inner : template_head_task (Σ := Σ) Γ h)
  (inner_smaller : template_task_lt (task_head Γ h inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  apply template_partial_wrap_progress. intros A0 wtyped wrel.
  destruct (template_wrap_typed Γ w _ A0 wtyped wrel) as [A [typed relevant]].
  destruct (template_mkApps_components_typed typed) as [[F head_typed] arguments_typed].
  destruct (ComputationalSoundness.inversion_tUpA_parts head_typed)
    as (na & sA & sB & A1 & B1 & s & sT & sU & -> & hf & hT & hc & _).
  pose proof (head_ready := earlier _ inner_smaller eq_refl _ hf
    ltac:(eapply (template_arity_relevant wfΣ); eassumption)).
  assert (lift_ready : forall f,
    template_wrap_ready (Σ := Σ) w (mkApps (tUpA (tProd na sA sB A1 B1) s' f) args)).
  { intro f. refine (template_wrap_ready_other w _ _ _ ready).
    destruct args as [|b args]; [exact I|apply template_not_up_mkApps; discriminate]. }
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun f => template_wrap w (mkApps (tUpA (tProd na sA sB A1 B1) s' f) args))
    (fun f g step => template_wrap_step Γ w _ _ (lift_ready f)
      (template_head_step_mkApps Γ _ _ args
        (C.dn_step_upA Σ Γ (tProd na sA sB A1 B1) s' f g step))))
    as [prefix same_length].
  destruct (template_head_after_prefix wfΣ hNorm hInj _ prefix parent)
    as [residual [[endpoint bounded] strict]].
  assert (smaller : template_head_task_size residual < template_head_task_size parent).
  { apply strict. now rw same_length. }
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hHeads hNorm hComparison _ prefix A0 wtyped).
  assert (residual_lower : template_task_lt
    (task_head Γ _ residual) (task_head Γ _ parent)) by (now left).
  pose proof (continued := earlier _ residual_lower eq_refl A0 residual_typed wrel).
  rewrite endpoint template_wrap_trans in continued.
  rw trans_mkApps. rw trans_mkApps in continued.
  exact (template_generic_whnf_spine declarations universes (trans_local Γ)
    (trans h) (trans inner.(head_task_end)) _ _ head_ready continued).
Qed.

Theorem template_partial_wrap_reducing_projection_at Γ w p u pars s c T
  (typed_child : Σ ⨾ Γ ⊢ c : T)
  (ready : template_wrap_ready (Σ := Σ) w (tProj p u pars s c))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (tProj p u pars s c)))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun c => template_wrap w (tProj p u pars s c))
    (fun x y step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (tProj p u pars s x) I ready)
      (C.dn_step_proj Σ Γ p u pars s x y step)))
    as [prefix same_length].
  eapply (template_partial_head_context_progress_at Γ c T (fun c => template_wrap w (tProj p u pars s c))
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intro equal. cbv beta. rw !template_wrap_trans.
    exact (template_generic_head_equal_projection declarations universes (trans_local Γ)
      p (trans c) (trans inner.(head_task_end)) equal).
  - intros X typed relevant.
    destruct (template_wrap_typed Γ w _ X typed relevant) as [Y [typed' relevant']].
    exact (template_projection_scrutinee_relevant wfΣ hInj hNorm typed' relevant' typed_child).
  - exact earlier.
Qed.

Theorem template_partial_wrap_reducing_case Γ w ci p c brs T md id
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) (typed_child : Σ ⨾ Γ ⊢ c : T)
  (ready : template_wrap_ready (Σ := Σ) w (tCase ci p c brs))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (tCase ci p c brs)))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun c => typing Σ Γ c T) (fun c => template_wrap w (tCase ci p c brs)) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed step)
    (fun x y typed step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (tCase ci p x brs) I ready)
      (C.dn_step_case Σ Γ ci p x y brs T md id declared relevant typed step)))
    as [prefix same_length].
  eapply (template_partial_head_context_progress_at Γ c T (fun c => template_wrap w (tCase ci p c brs))
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intro equal. cbv beta. rw !template_wrap_trans.
    destruct (template_declared_inductive wfΣ translated declared)
      as [rawmd [rawid [[block body] lookup]]].
    assert (raw_relevant : rawid.(Ast.Env.ind_relevance) = Relevant).
    { now rw (template_translated_relevance _ _ _ _ _ _ body). }
    exact (template_generic_head_equal_case declarations universes (trans_local Γ)
      ci (template_erased_predicate p) (trans c) (trans inner.(head_task_end))
      (map template_erased_branch brs) rawmd rawid lookup raw_relevant equal).
  - intros X typed scrutinee_relevant.
    destruct (template_wrap_typed Γ w _ X typed scrutinee_relevant) as [Y [typed' relevant']].
    exact (template_case_scrutinee_relevant wfΣ hInj hNorm declared relevant typed' typed_child).
  - exact earlier.
Qed.

Theorem template_partial_wrap_reducing_fix_argument_at Γ w ds idx pre a suffix fn Targ
  (unfolded : unfold_fix ds idx = Some (#|pre|, fn))
  (typed_child : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (relevant : is_relevant typing Σ Γ Targ)
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tFix ds idx) (pre ++ a :: suffix)))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tFix ds idx) (pre ++ a :: suffix))))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  pose (F := fun x => mkApps (tFix ds idx) (pre ++ template_replace_argument a x :: suffix)).
  destruct a as [na sa sb dom cod arg]. cbn in typed_child, inner, inner_smaller, reduces.
  change (typing Σ Γ arg Targ) in typed_child.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun x => typing Σ Γ x Targ) (fun x => template_wrap w (F x)) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed step)
    (fun x y typed step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (F x) (template_not_up_spine _ _ _ _) ready)
      (C.dn_fix_arg Σ Γ ds idx pre
        (mk_app_annot na sa sb dom cod x) suffix y #|pre| fn Targ
        unfolded eq_refl typed relevant step))) as [prefix same_length].
  intros A0 wtyped wrel.
  destruct (template_wrap_typed Γ w _ A0 wtyped wrel) as [A [typed rel]].
  assert (context_equal :
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans arg) (trans inner.(head_task_end)) ->
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans (template_wrap w (F arg))) (trans (template_wrap w (F inner.(head_task_end))))).
  { rw !template_wrap_trans.
    exact (template_partial_fix_argument_equal Γ ds idx pre
      (mk_app_annot na sa sb dom cod arg) suffix inner.(head_task_end) fn A Targ
      typed unfolded typed_child relevant). }
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_partial_head_context_progress_at Γ arg Targ (fun x => template_wrap w (F x)) typed_child parent inner
    inner_smaller prefix prefix_reduces context_equal (fun _ _ _ => relevant) earlier A0 wtyped wrel).
Qed.

Theorem template_partial_wrap_reducing_quot_argument_at (constants : template_constants_translated Σ declarations) Γ w c u decl k pre a suffix Targ
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => #|pre| = 5 | QuotInd => #|pre| = 4 | _ => False end)
  (typed_child : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (relevant : is_relevant typing Σ Γ Targ)
  (steps : forall x y, Σ ⨾ Γ ⊢ x : Targ -> C.whred1 Σ Γ x y ->
    C.whred1 Σ Γ (mkApps (tConst c u) (pre ++ template_replace_argument a x :: suffix))
      (mkApps (tConst c u) (pre ++ template_replace_argument a y :: suffix)))
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) (pre ++ a :: suffix)))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tConst c u) (pre ++ a :: suffix))))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  pose (F := fun x => mkApps (tConst c u) (pre ++ template_replace_argument a x :: suffix)).
  destruct a as [na sa sb dom cod arg]. cbn in typed_child, inner, inner_smaller, reduces.
  change (typing Σ Γ arg Targ) in typed_child.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun x => typing Σ Γ x Targ) (fun x => template_wrap w (F x)) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed step)
    (fun x y typed step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (F x) (template_not_up_spine _ _ _ _) ready)
      (steps x y typed step))) as [prefix same_length].
  intros A0 wtyped wrel.
  destruct (template_wrap_typed Γ w _ A0 wtyped wrel) as [A [typed rel]].
  assert (context_equal :
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans arg) (trans inner.(head_task_end)) ->
    template_generic_head_equal declarations universes (trans_local Γ)
      (trans (template_wrap w (F arg))) (trans (template_wrap w (F inner.(head_task_end))))).
  { rw !template_wrap_trans.
    exact (template_partial_quot_argument_equal constants Γ c u decl k pre
      (mk_app_annot na sa sb dom cod arg) suffix inner.(head_task_end) A Targ
      declared kind index typed typed_child relevant). }
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_partial_head_context_progress_at Γ arg Targ (fun x => template_wrap w (F x)) typed_child parent inner
    inner_smaller prefix prefix_reduces context_equal (fun _ _ _ => relevant) earlier A0 wtyped wrel).
Qed.

Lemma template_partial_wrap_atom_step_spine_at Γ w t u (step : C.whred1 Σ Γ t u) args
  (atom : isApp t = false) (nonempty : args <> [])
  (ready : template_wrap_ready (Σ := Σ) w (mkApps t args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps t args)))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_wrap_spine_head_smaller wfΣ Γ w t args nonempty ready parent) as [inner smaller].
  exact (template_partial_wrap_reducing_application_head Γ w t args atom nonempty ready parent inner smaller
    (template_head_task_reduces wfΣ hNorm hInj Γ t u step inner) earlier).
Qed.

Lemma template_partial_wrap_atom_primitive_spine Γ w t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u) (atom : isApp t = false) outer
  (ready : template_wrap_ready (Σ := Σ) w (mkApps t outer))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps t outer)))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct outer as [|a outer].
  - exact (template_partial_wrap_primitive_step Γ w t u step contraction ready parent earlier).
  - exact (template_partial_wrap_atom_step_spine_at Γ w t u step (a :: outer) atom
      ltac:(discriminate) ready parent earlier).
Qed.

Definition template_partial_step_statement_at j (step : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Γ t u => fun step => forall w outer
      (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps t outer))),
      template_wrap_ready (Σ := Σ) w (mkApps t outer) ->
      csize step < template_head_task_size parent ->
      (forall child, template_task_lt child (task_head Γ _ parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) ->
      template_partial_head_call_progress (task_head Γ _ parent)
  | _ => fun _ => unit
  end step.

Local Ltac partial_primitive_spine source_step w outer ready parent earlier :=
  lazymatch type of source_step with
  | C.certified_derivation ?env (C.nj_step ?ctx ?src ?dst) =>
      let primitive := fresh "primitive" in
      assert (primitive : template_head_contraction env ctx src dst) by (econstructor; eassumption);
      exact (template_partial_wrap_atom_primitive_spine ctx w src dst source_step primitive eq_refl outer ready parent earlier)
  end.

Local Ltac wrap_intro w parent :=
  apply (template_partial_wrap_progress _ w _ parent);
  let X0 := fresh "X0" in let wtyped := fresh "wtyped" in let wrel := fresh "wrel" in
  intros X0 wtyped wrel;
  let X := fresh "X" in let typed := fresh "typed" in let rel := fresh "rel" in
  destruct (template_wrap_typed _ w _ X0 wtyped wrel) as [X [typed rel]].

Lemma template_partial_constructor_fix Γ ds idx args X narg fn a Targ result
 (typed : Σ ⨾ Γ ⊢ mkApps (tFix ds idx) args : X)
 (unfolded : unfold_fix ds idx = Some (narg,fn))
 (selected : nth_error args narg = Some a)
 (constructor : isConstruct_app a.(aa_arg) = true)
 (argument : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (relevant : is_relevant typing Σ Γ Targ)
 (continued : template_local_call (request_whnf (trans_local Γ) (trans (mkApps fn args))) result) :
 template_local_call (request_whnf (trans_local Γ) (trans (mkApps (tFix ds idx) args))) result.
Proof.
 pose proof (relevance := template_typed_fix_relevance wfΣ hInj hNorm typed unfolded selected argument relevant).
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

(** A [Quot.mk] spine is its own Template weak head normal form. *)
Lemma template_partial_quot_mk_stop (constants : template_constants_translated Σ declarations) Γ mk u' decl' nodes
 (declared : declared_constant Σ mk decl') (kind : decl'.(cst_quot) = Some QuotMk) :
 template_local_call (request_whnf (trans_local Γ) (trans (mkApps (tConst mk u') nodes)))
   (Some (trans (mkApps (tConst mk u') nodes))).
Proof.
 destruct (template_partial_endpoint_constant wfΣ quots Γ mk u' decl' (constants.1 mk decl' declared) declared
   (PCUICNormalComplete.quot_constant_body wfΣ declared kind)) as [_ spine].
 rw trans_mkApps. apply (spine eq_refl).
 unfold template_spine_completes. cbn [decompose_app decompose_app_rec fst].
 rw (PCUICNormalComplete.quot_kind_of_declared wfΣ declared) kind. exact (fun h => h).
Qed.

(** The Template step contracts an eliminator whose matched node is a
    [Quot.mk] spine, following the certificate. *)
Lemma template_partial_constructor_quot (constants : template_constants_translated Σ declarations) Γ c u decl k args X matched a mk3 fn Targ result
 (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
 (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
 (typed : Σ ⨾ Γ ⊢ mkApps (tConst c u) args : X)
 (selected : nth_error args matched = Some a) (function : nth_error args 3 = Some fn)
 (stopped : template_local_call (request_whnf (trans_local Γ) (trans a.(aa_arg))) (Some (trans a.(aa_arg))))
 (spine : TemplatePartial.p_quot_mk_spine declarations (trans a.(aa_arg)) = Some (trans mk3.(aa_arg)))
 (argument : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (relevant : is_relevant typing Σ Γ Targ)
 (continued : template_local_call (request_whnf (trans_local Γ)
   (Ast.mkApps (trans fn.(aa_arg)) (trans mk3.(aa_arg) :: skipn (S matched) (map (fun a => trans a.(aa_arg)) args)))) result) :
 template_local_call (request_whnf (trans_local Γ) (trans (mkApps (tConst c u) args))) result.
Proof.
 pose proof (relevance := template_typed_quot_relevance wfΣ hInj hNorm k declared kind index typed selected argument relevant).
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) matched = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 assert (raw_function : nth_error (map (fun a => trans a.(aa_arg)) args) 3 = Some (trans fn.(aa_arg))).
 { now rw nth_error_map function. }
 rw trans_mkApps.
 destruct args as [|first args]; [destruct matched; discriminate selected|].
 eapply template_generic_whnf_application with (prefix := []).
 - eapply template_generic_whnf_axiom with (cb := trans_constant_body decl).
   + exact (constants.1 c decl declared).
   + change (option_map trans decl.(cst_body) = None).
     now rw (PCUICNormalComplete.quot_constant_body wfΣ declared kind).
 - reflexivity.
 - eapply template_generic_application_quot with (cb := trans_constant_body decl)
     (arg := trans a.(aa_arg)) (arg' := trans a.(aa_arg)) (m3 := trans mk3.(aa_arg)) (fn := trans fn.(aa_arg)).
   + exact (constants.1 c decl declared).
   + unfold template_quot_matched. cbn. rw kind. exact index.
   + exact raw_selected.
   + exact relevance.
   + exact stopped.
   + exact spine.
   + exact raw_function.
   + exact continued.
   + exact (quots _ _ (constants.1 c decl declared) ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
Qed.

Theorem template_partial_head_step j (cert : C.certified_derivation Σ j) :
  template_partial_step_statement_at j cert.
Proof.
  induction cert; cbn [template_partial_step_statement_at] in *; try exact tt.
  all: intros w outer parent ready bounded earlier.
  all: lazymatch type of bounded with
    | certified_derivation_size _ ?step < _ => pose (source_step := step)
    end.
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation_at Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    exact (template_partial_simulate_beta declarations universes Γ
      na sA sB A B na' sA' sB' A' B' b a outer _ next).
  - partial_primitive_spine source_step w outer ready parent earlier.
  - assert (selected : ∑ decl, (nth_error Γ i = Some decl) * (decl.(decl_body) = Some body)).
    { clear -e. destruct (nth_error Γ i) as [decl|] eqn:found; [|discriminate e].
      cbn in e. injection e as defined. exists decl. exact (eq_refl, defined). }
    destruct selected as [decl [found defined]]. partial_primitive_spine source_step w outer ready parent earlier.
  - partial_primitive_spine source_step w outer ready parent earlier.
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_typed_iota wfΣ translated universes (Some (trans parent.(head_task_end)))
        d e e0 e1 typed (template_iota_instance_agreement wfΣ hInj hNorm typed)
        (template_partial_wrap_continuation_at Γ w _ _ source_step ready parent earlier X0 wtyped wrel)).
    + exact (template_partial_wrap_atom_step_spine_at Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      pose (guard_task := ({| type_task_left := cert1; type_task_right := cert2 |} :
        template_type_task (Σ := Σ) (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort))).
      assert (guard_lower : template_task_lt (task_types _ _ _ _ guard_task)
        (task_head Γ _ parent)).
      { left. change (csize cert1 + csize cert2 < template_head_task_size parent).
        change (S (csize cert1 + csize cert2 + csize cert3) < template_head_task_size parent) in bounded. lia. }
      replace (Some (trans parent.(head_task_end))) with
        (if constructor_fields_are_proofs d.(C.ic_cdecl) && true
         then Some (trans parent.(head_task_end)) else Some (trans (tCase ci p c brs)))
        by (rw (normal_case_guard_fields _ _ _ _ e); reflexivity).
      apply (template_partial_certified_singleton wfΣ translated Γ ci p c brs d true
        (trans parent.(head_task_end))).
      * pose proof (compared := earlier _ guard_lower ltac:(eexists; reflexivity)).
        change (template_local_call (request_compare (trans_local (C.ic_context d))
          (Ast.tSort Sort.type0) (Sort.super Sort.type0)
          (trans (C.ic_left d)) (trans (C.ic_right d))) (Some (normal_form_eqb Σ nl nr))) in compared.
        now rw (normal_case_guard_comparison _ _ _ _ e) in compared.
      * intro accepted. exact (template_partial_wrap_continuation_at Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine_at Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - partial_primitive_spine source_step w outer ready parent earlier.
  - partial_primitive_spine source_step w outer ready parent earlier.
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation_at Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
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
    pose (wflattened := f_equal (template_wrap w) flattened).
    assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tFix mfix idx) (pre ++ a :: (suffix ++ outer))))
      by (rw -flattened; exact ready).
    pose (flat_parent := template_head_task_transport wflattened parent).
    destruct (template_partial_head_transport_at Γ _ _ wflattened parent earlier) as [flat_earlier readback].
    apply readback.
    destruct (template_wrap_fix_argument_smaller wfΣ hInj hHeads hNorm hComparison w a e eq_refl
      (Targ; (t, i)) flat_ready flat_parent) as [inner smaller].
    exact (template_partial_wrap_reducing_fix_argument_at Γ w mfix idx pre a (suffix ++ outer) fn Targ
      e t i flat_ready flat_parent inner smaller
      (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier).
  (** The quotient steps follow the Template step: the eliminator's matched
      node is a [Quot.mk] spine, which the Template step recognizes after
      reducing it to itself, or that node reduces first. *)
  - wrap_intro w parent.
    lazymatch type of source_step with
    | C.certified_derivation _ (C.nj_step _ (mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5; ?n6])
        (tApp ?na ?sA ?sB ?A ?B (aa_arg ?n4') (aa_arg ?mk3))) =>
      pose proof (next := template_partial_wrap_continuation_at Γ w _ _
        (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel);
      pose (value := trans parent.(head_task_end));
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps n4.(aa_arg) (mk_app_annot na sA sB A B mk3.(aa_arg) :: outer)))) (Some value)) in next;
      rw trans_mkApps in next; cbn [map aa_arg] in next;
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5; n6]) outer))) (Some value));
      rewrite <- mkApps_app;
      assert (typed_flat : typing Σ Γ (mkApps (tConst c u) ([n1; n2; n3; n4; n5; n6] ++ outer)) X)
        by (rw mkApps_app; exact typed);
      lazymatch goal with
      | spine : aa_arg n6 = mkApps (tConst ?mk ?u') [?mk1; ?mk2; ?mk3'],
        dmk : declared_constant _ ?mk ?decl', kmk : cst_quot ?decl' = Some QuotMk,
        d : declared_constant _ c ?decl, kd : cst_quot ?decl = Some QuotLift,
        targ : typing _ _ (aa_arg n6) ?Tq, rel : is_relevant _ _ _ ?Tq |- _ =>
        refine (template_partial_constructor_quot (template_constants_of_translation wfΣ translated) Γ c u decl QuotLift ([n1; n2; n3; n4; n5; n6] ++ outer)
          X 5 n6 mk3 n4 Tq (Some value) d kd eq_refl typed_flat eq_refl eq_refl _ _ targ rel next);
        rw spine; [exact (template_partial_quot_mk_stop (template_constants_of_translation wfΣ translated) Γ mk u' decl' [mk1; mk2; mk3'] dmk kmk)
                  |exact (template_quot_mk_spine_some (template_constants_of_translation wfΣ translated) mk u' decl' mk1 mk2 mk3' dmk kmk)]
      end
    end.
  - lazymatch goal with
    | d : declared_constant _ ?c ?decl, kd : cst_quot ?decl = Some QuotLift,
      targ : typing _ _ (aa_arg ?n6) ?Tq, rel : is_relevant _ _ _ ?Tq,
      cert : C.certified_derivation _ (C.nj_step _ (aa_arg ?n6) ?q') |- context [mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5; ?n6]] =>
      assert (flattened : mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5; n6]) outer =
        mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ n6 :: outer)) by (rw -mkApps_app; reflexivity);
      pose (wflattened := f_equal (template_wrap w) flattened);
      assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ n6 :: outer)))
        by (rw -flattened; exact ready);
      pose (flat_parent := template_head_task_transport wflattened parent);
      destruct (template_partial_head_transport_at Γ _ _ wflattened parent earlier) as [flat_earlier readback];
      apply readback;
      destruct (template_wrap_quot_argument_smaller wfΣ hInj hHeads hNorm hComparison (pre := [n1; n2; n3; n4; n5]) (suffix := outer) w n6 d kd eq_refl
        (Tq; (targ, rel)) flat_ready flat_parent) as [inner smaller];
      exact (template_partial_wrap_reducing_quot_argument_at (template_constants_of_translation wfΣ translated) Γ w c u decl QuotLift [n1; n2; n3; n4; n5] n6 outer Tq
        d kd eq_refl targ rel
        (fun x y typed step => template_head_step_mkApps Γ _ _ outer
          (C.dn_quot_lift_arg Σ Γ c u decl n1 n2 n3 n4 n5 (template_replace_argument n6 x) y Tq d kd typed rel step))
        flat_ready flat_parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier)
    end.
  - wrap_intro w parent.
    lazymatch type of source_step with
    | C.certified_derivation _ (C.nj_step _ (mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5])
        (tApp ?na ?sA ?sB ?A ?B (aa_arg ?n4') (aa_arg ?mk3))) =>
      pose proof (next := template_partial_wrap_continuation_at Γ w _ _
        (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel);
      pose (value := trans parent.(head_task_end));
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps n4.(aa_arg) (mk_app_annot na sA sB A B mk3.(aa_arg) :: outer)))) (Some value)) in next;
      rw trans_mkApps in next; cbn [map aa_arg] in next;
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5]) outer))) (Some value));
      rewrite <- mkApps_app;
      assert (typed_flat : typing Σ Γ (mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ outer)) X)
        by (rw mkApps_app; exact typed);
      lazymatch goal with
      | spine : aa_arg n5 = mkApps (tConst ?mk ?u') [?mk1; ?mk2; ?mk3'],
        dmk : declared_constant _ ?mk ?decl', kmk : cst_quot ?decl' = Some QuotMk,
        d : declared_constant _ c ?decl, kd : cst_quot ?decl = Some QuotInd,
        targ : typing _ _ (aa_arg n5) ?Tq, rel : is_relevant _ _ _ ?Tq |- _ =>
        refine (template_partial_constructor_quot (template_constants_of_translation wfΣ translated) Γ c u decl QuotInd ([n1; n2; n3; n4; n5] ++ outer)
          X 4 n5 mk3 n4 Tq (Some value) d kd eq_refl typed_flat eq_refl eq_refl _ _ targ rel next);
        rw spine; [exact (template_partial_quot_mk_stop (template_constants_of_translation wfΣ translated) Γ mk u' decl' [mk1; mk2; mk3'] dmk kmk)
                  |exact (template_quot_mk_spine_some (template_constants_of_translation wfΣ translated) mk u' decl' mk1 mk2 mk3' dmk kmk)]
      end
    end.
  - lazymatch goal with
    | d : declared_constant _ ?c ?decl, kd : cst_quot ?decl = Some QuotInd,
      targ : typing _ _ (aa_arg ?n5) ?Tq, rel : is_relevant _ _ _ ?Tq,
      cert : C.certified_derivation _ (C.nj_step _ (aa_arg ?n5) ?q') |- context [mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5]] =>
      assert (flattened : mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5]) outer =
        mkApps (tConst c u) ([n1; n2; n3; n4] ++ n5 :: outer)) by (rw -mkApps_app; reflexivity);
      pose (wflattened := f_equal (template_wrap w) flattened);
      assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) ([n1; n2; n3; n4] ++ n5 :: outer)))
        by (rw -flattened; exact ready);
      pose (flat_parent := template_head_task_transport wflattened parent);
      destruct (template_partial_head_transport_at Γ _ _ wflattened parent earlier) as [flat_earlier readback];
      apply readback;
      destruct (template_wrap_quot_argument_smaller wfΣ hInj hHeads hNorm hComparison (pre := [n1; n2; n3; n4]) (suffix := outer) w n5 d kd eq_refl
        (Tq; (targ, rel)) flat_ready flat_parent) as [inner smaller];
      exact (template_partial_wrap_reducing_quot_argument_at (template_constants_of_translation wfΣ translated) Γ w c u decl QuotInd [n1; n2; n3; n4] n5 outer Tq
        d kd eq_refl targ rel
        (fun x y typed step => template_head_step_mkApps Γ _ _ outer
          (C.dn_quot_ind_arg Σ Γ c u decl n1 n2 n3 n4 (template_replace_argument n5 x) y Tq d kd typed rel step))
        flat_ready flat_parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier)
    end.
  - apply (IHcert w (mk_app_annot na sA sB A B a :: outer) parent ready).
    + change (S (csize cert) < template_head_task_size parent) in bounded.
      change (csize cert < template_head_task_size parent). lia.
    + exact earlier.
  - destruct outer as [|a outer].
    + destruct (template_wrap_case_scrutinee_smaller wfΣ w d e ready parent) as [inner smaller].
      exact (template_partial_wrap_reducing_case Γ w ci p c brs T mdecl idecl d e t ready parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier).
    + exact (template_partial_wrap_atom_step_spine_at Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + intros X0 wtyped wrel.
      destruct (template_wrap_typed Γ w _ X0 wtyped wrel) as [X [typed rel]].
      destruct (annotated_projection_inversion typed)
        as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
      destruct (template_wrap_projection_scrutinee_smaller w ready parent) as [inner smaller].
      exact (template_partial_wrap_reducing_projection_at Γ w p u pars s c _ scrutinee ready parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine_at Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* The lift steps [dn_up_refl], [dn_up_up], [dn_up_prod] are invisible to
     [trans], which erases [tUp]: Template continues with the same term. A
     lift is a type, so it is never applied. *)
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation_at Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine_at Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation_at Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine_at Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation_at Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine_at Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* A step under a lift with distinct sorts steps the lift's code: the
     code's own step certificate runs inside the lift frame. *)
  - destruct outer as [|a outer].
    + destruct w as [[s0 s0']|]; [destruct ready as [_ []]|].
      refine (IHcert (Some (s, s')) [] parent _ _ earlier).
      * split; [assumption|cbn [mkApps template_not_up]; assumption].
      * change (S (csize cert) < template_head_task_size parent) in bounded.
        change (csize cert < template_head_task_size parent). lia.
    + exact (template_partial_wrap_atom_step_spine_at Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* The lazy push of an arity lift is invisible to [trans], which erases
     the lift: Template continues with the same term. *)
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation_at Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    rw trans_mkApps. rw trans_mkApps TemplateConversionSimulations.TemplateConversionReduction.trans_up_at in next. exact next.
  (* A step under an arity lift steps the lifted function, which Template
     sees as the head of the spine. *)
  - destruct (template_wrap_lift_smaller wfΣ Γ w T s' f outer ready parent) as [inner smaller].
    exact (template_partial_wrap_reducing_lift_head_at Γ w T s' f outer ready parent inner smaller
      (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      pose proof (next := template_partial_wrap_continuation_at Γ w _ _
        source_step ready parent earlier X0 wtyped wrel).
      rw ?template_wrap_trans in next |- *.
      rw template_native_view_erasure in next.
      assert (stopped : template_local_call
        (request_whnf (trans_local Γ) (Ast.native_nat_constructor ind value))
        (Some (Ast.native_nat_constructor ind value))).
      { unfold Ast.native_nat_constructor.
        destruct (NatLit.pred_view value).
        - apply template_generic_whnf_atomic_spine. exact I.
        - apply template_generic_whnf_leaf. exact I. }
      pose proof (same := template_local_functional _ _ _ stopped next).
      rw -same. apply template_generic_whnf_nat.
    + exact (template_partial_wrap_atom_step_spine_at Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* A literal steps to its expansion. *)
  - partial_primitive_spine source_step w outer ready parent earlier.
Qed.

Lemma template_partial_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
 (earlier : forall child, template_task_lt child
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
 template_partial_head_call_progress
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}).
Proof.
 intros T typed rel.
 eapply (template_partial_certified_whnf_endpoint_at wfΣ hInj hNorm translated quots Γ t normal); [|exact typed|exact rel].
 intros Δ A B n m r left right extension lower.
 pose (guard_task := ({| type_task_left := left; type_task_right := right |} :
   template_type_task (Σ := Σ) Δ A B r)).
 apply (earlier (task_types Δ A B r guard_task)); [left; exact lower|exact extension].
Qed.

Theorem template_partial_head_body_at Γ t (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_head_child_context Γ child -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ t parent).
Proof.
  destruct parent as [w red stop]. unfold C.whred in red. depelim red.
  - exact (template_partial_whnf_endpoint Γ t stop earlier).
  - pose proof (step_progress := template_partial_head_step _ red1).
    cbn [template_partial_step_statement_at] in step_progress.
    apply (step_progress None [] {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ t u w red1 red2; head_task_stop := stop |} I); [|exact earlier].
    change (csize red1 < S (csize red1 + csize red2) + csize stop). lia.
Qed.


Definition template_partial_step_statement j (step : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Γ t u => fun step => forall w outer
      (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps t outer))),
      template_wrap_ready (Σ := Σ) w (mkApps t outer) ->
      csize step < template_head_task_size parent ->
      (forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) ->
      template_partial_head_call_progress (task_head Γ _ parent)
  | _ => fun _ => unit
  end step.

Lemma template_partial_head_context_progress Γ t T (F : term -> term)
  (typed_child : Σ ⨾ Γ ⊢ t : T)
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
  (relevant_child : forall A, Σ ⨾ Γ ⊢ F t : A -> is_relevant typing Σ Γ A -> is_relevant typing Σ Γ T)
  (earlier : forall child, template_task_lt child (task_head Γ (F t) parent) ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ (F t) parent).
Proof. eapply template_partial_head_context_progress_at; try eassumption. intros child smaller _. exact (earlier child smaller). Qed.

Lemma template_partial_wrap_continuation Γ w t u (step : C.whred1 Σ Γ t u)
  (ready : template_wrap_ready (Σ := Σ) w t)
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w t))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child)
  A (typed : Σ ⨾ Γ ⊢ template_wrap w t : A) (rel : is_relevant typing Σ Γ A) :
  template_local_call (request_whnf (trans_local Γ) (trans u))
    (Some (trans parent.(head_task_end))).
Proof. eapply template_partial_wrap_continuation_at; try eassumption. intros child smaller _. exact (earlier child smaller). Qed.

Lemma template_partial_wrap_atom_step_spine Γ w t u (step : C.whred1 Σ Γ t u) args
  (atom : isApp t = false) (nonempty : args <> [])
  (ready : template_wrap_ready (Σ := Σ) w (mkApps t args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps t args)))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof. eapply template_partial_wrap_atom_step_spine_at; try eassumption. intros child smaller _. exact (earlier child smaller). Qed.

Theorem template_partial_wrap_reducing_fix_argument Γ w ds idx pre a suffix fn Targ
  (unfolded : unfold_fix ds idx = Some (#|pre|, fn))
  (typed_child : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (relevant : is_relevant typing Σ Γ Targ)
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tFix ds idx) (pre ++ a :: suffix)))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tFix ds idx) (pre ++ a :: suffix))))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof. eapply template_partial_wrap_reducing_fix_argument_at; try eassumption. intros child smaller _. exact (earlier child smaller). Qed.

Theorem template_partial_wrap_reducing_quot_argument (constants : template_constants_translated Σ declarations) Γ w c u decl k pre a suffix Targ
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => #|pre| = 5 | QuotInd => #|pre| = 4 | _ => False end)
  (typed_child : Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) (relevant : is_relevant typing Σ Γ Targ)
  (steps : forall x y, Σ ⨾ Γ ⊢ x : Targ -> C.whred1 Σ Γ x y ->
    C.whred1 Σ Γ (mkApps (tConst c u) (pre ++ template_replace_argument a x :: suffix))
      (mkApps (tConst c u) (pre ++ template_replace_argument a y :: suffix)))
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) (pre ++ a :: suffix)))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tConst c u) (pre ++ a :: suffix))))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof. eapply template_partial_wrap_reducing_quot_argument_at; try eassumption. intros child smaller _. exact (earlier child smaller). Qed.

Theorem template_partial_wrap_reducing_projection Γ w p u pars s c T
  (typed_child : Σ ⨾ Γ ⊢ c : T)
  (ready : template_wrap_ready (Σ := Σ) w (tProj p u pars s c))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (tProj p u pars s c)))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof. eapply template_partial_wrap_reducing_projection_at; try eassumption. intros child smaller _. exact (earlier child smaller). Qed.

Theorem template_partial_wrap_reducing_lift_head Γ w T s' h args
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tUpA T s' h) args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tUpA T s' h) args)))
  (inner : template_head_task (Σ := Σ) Γ h)
  (inner_smaller : template_task_lt (task_head Γ h inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof. eapply template_partial_wrap_reducing_lift_head_at; try eassumption. intros child smaller _. exact (earlier child smaller). Qed.

Lemma template_partial_head_transport Γ t u (same : t = u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child) :
  (forall child, template_task_lt child (task_head Γ u (template_head_task_transport same parent)) ->
    template_partial_head_call_progress child) *
  (template_partial_head_call_progress (task_head Γ u (template_head_task_transport same parent)) ->
    template_partial_head_call_progress (task_head Γ t parent)).
Proof. destruct same. split; [exact earlier|exact (fun ready => ready)]. Qed.

Theorem template_partial_head_body Γ t (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ t parent).
Proof. eapply template_partial_head_body_at; try eassumption. intros child smaller _. exact (earlier child smaller). Qed.

End Progress.
End TemplateConversionPartialHeadProgress.

Export TemplateConversionPartialOrder TemplateConversionPartialGraph TemplateConversionPartialInference TemplateConversionPartialReduction TemplateConversionPartialPrefixes TemplateConversionPartialSimulation TemplateConversionPartialReader TemplateConversionPartialReaderProgress TemplateConversionPartialCongruence TemplateConversionPartialTypes TemplateConversionPartialSingleton TemplateConversionPartialEndpoint TemplateConversionPartialIota TemplateConversionPartialHeadProgress.
