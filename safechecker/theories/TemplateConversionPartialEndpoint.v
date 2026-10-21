(* Distributed under the terms of the MIT license. *)
(** Certified weak-head endpoints execute directly in the partial checker.
    Singleton guards use smaller retained comparison certificates. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICAnnotatedSpine PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICComputationalNormalSound PCUICNormalSound PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionContexts TemplateConversionEnvironment TemplateConversionApplication TemplateConversionCase
 TemplateConversionHeadProgress TemplateConversionTypeHeadShape TemplateConversionPartial
 TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialSingleton
 TemplateConversionPartialOrder TemplateConversionPartialTypes TemplateConversionTypeOrigins
 TemplateConversionPartialSimulation TemplateConversionPartialPrefixes TemplateConversionHeadReduction
 TemplateConversionRank PCUICCertifiedComparisonOrder PartialFixpointGraph TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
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
