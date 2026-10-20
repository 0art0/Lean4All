(* Distributed under the terms of the MIT license. *)
(** Ordinary applications compare the retained head and the argument at its
    inferred domain. Each operand keeps its own reader and type exposure. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTranslation
 TemplateConversionRank TemplateConversionApplicationProgress TemplateConversionSpine TemplateConversionPositive TemplateSyntaxEquality
 TemplateConversionTypeOrigins TemplateConversionPartialOrder PCUICSafeConversionView PCUICCertifiedComparisonOrder
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsReader
 TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsSpineAgreement TemplateConversionTwoContextsNeutralAgreement
 TemplateConversionTwoContextsNeutral PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_application_head (f : term) : bool :=
 match f with tRel _ | tConst _ _ | tProj _ _ _ _ _ | tCase _ _ _ _ => true | _ => false end.
Definition template_split_atomic_applications (t u : term) : bool :=
 match t,u with
 | tApp _ _ _ _ _ f _,tApp _ _ _ _ _ g _ =>
     template_split_application_head f && template_split_application_head g
 | _,_ => false end.

Lemma template_split_application_head_shape f na sa sb A B a
 (head : template_split_application_head f = true) :
 trans (tApp na sa sb A B f a) = Ast.tApp (trans f) [trans a].
Proof. destruct f; try discriminate head; reflexivity. Qed.
Lemma template_split_application_head_stopped f a
 (head : template_split_application_head f = true) :
 template_surface_step (Ast.tApp (trans f) [trans a]) = None.
Proof. destruct f; try discriminate head; reflexivity. Qed.
Lemma template_split_application_head_ordinary f
 (head : template_split_application_head f = true) : C.isFixApp f = false.
Proof. destruct f; try discriminate head; reflexivity. Qed.

Section Retained.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).
Definition template_split_retained_application_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ t _ _ _ => fun cert => forall na sa sb A B f a,
     t = tApp na sa sb A B f a -> C.isFixApp f = false ->
     ∑ view : template_application_certificates (Σ := Σ) Γ f a,
       csize view.(app_certificate_head) + csize view.(app_certificate_argument) < csize cert
 | _ => fun _ => unit end cert.

Lemma template_split_retained_application j (cert : C.certified_derivation Σ j) :
 template_split_retained_application_statement j cert.
Proof.
 induction cert; cbn [template_split_retained_application_statement] in *; try exact tt.
 all: intros na0 sa0 sb0 dom cod f0 arg0 same ordinary; try discriminate same.
 - noconf same.
   pose (view := ({| app_certificate_head := cert2;
     app_certificate_argument := cert7; app_certificate_product := cert6 |} :
     template_application_certificates (Σ := Σ) Γ f a)).
   exists view. change (csize cert2 + csize cert7 <
     Datatypes.S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
 - exfalso. pose proof (f_equal head same) as heads.
   change (head (mkApps (tFix mfix idx) args) =
     head (mkApp (mk_app_annot na0 sa0 sb0 dom cod arg0) f0)) in heads.
   rw head_mkApps head_tapp in heads. unfold C.isFixApp in ordinary. rw -heads in ordinary. discriminate.
 - destruct (IHcert1 na0 sa0 sb0 dom cod f0 arg0 same ordinary) as [view smaller].
   exists view. change (csize view.(app_certificate_head) + csize view.(app_certificate_argument) <
     Datatypes.S (csize cert1 + csize cert2)). lia.
Qed.
End Retained.

Section Agreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_certified_application_agreement Γ Δ na sa sb A B f a nb sc sd D E g b n m T U s r
 (left : C.deep_neutral Σ Γ (tApp na sa sb A B f a) n T s)
 (right : C.deep_neutral Σ Δ (tApp nb sc sd D E g b) m U r)
 (headL : template_split_application_head f = true) (headR : template_split_application_head g = true)
 evidence (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall v, typing Σ Ξ V (tSort v) ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_neutrals : forall Ξ Ω t u residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω t u) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω t u) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ
   (tApp na sa sb A B f a) (tApp nb sc sd D E g b).
Proof.
 intro contexts.
 destruct (template_split_retained_application _ left na sa sb A B f a eq_refl
   (template_split_application_head_ordinary _ headL)) as [viewL smallerL].
 destruct (template_split_retained_application _ right nb sc sd D E g b eq_refl
   (template_split_application_head_ordinary _ headR)) as [viewR smallerR].
 destruct viewL as [nl sl tl X Y vl nf nx nX nP certL argL productL].
 destruct viewR as [nr sr tr Z W vr ng ny nZ nQ certR argR productR].
 change (csize certL + csize argL < csize left) in smallerL.
 change (csize certR + csize argR < csize right) in smallerR.
 assert (head_rep : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ f g)
     ([pack_comparison_certificate certL; pack_comparison_certificate certR], 0)).
 { split; [|reflexivity]. exists nf, ng, (tProd nl sl tl X Y), (tProd nr sr tr Z W), vl, vr, certL, certR.
   reflexivity. }
 assert (head_lower : template_partial_evidence_lt
     ([pack_comparison_certificate certL; pack_comparison_certificate certR], 0) evidence).
 { left. change (csize certL + (csize certR + 0) < comparison_forest_size evidence.1). lia. }
 destruct (earlier_neutrals Γ Δ f g _ head_rep head_lower contexts)
   as [head_answer [compared [positive negative]]].
 pose proof (shapeL := template_split_application_head_shape f na sa sb A B a headL).
 pose proof (shapeR := template_split_application_head_shape g nb sc sd D E b headR).
 pose proof (stoppedL := template_split_application_head_stopped f a headL).
 pose proof (stoppedR := template_split_application_head_stopped g b headR).
 destruct head_answer.
 - pose proof (head_conversion := positive eq_refl).
   pose proof (typedL := C.normal_derivation_typing Σ _ certL).
   pose proof (typedR := C.normal_derivation_typing Σ _ certR).
   pose proof (arg_typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ argL).
   pose proof (arg_typedR := C.deep_normal_soundness Σ _ _ _ _ _ _ argR).
   pose proof (domain := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ argL)).
   destruct (template_split_spine_argument_common wfΣ hInj Γ Δ f g nl sl tl X Y nr sr tr Z W vl vr b
     contexts head_conversion typedL typedR (C.deep_type_has_type Σ _ _ _ _ productL)
     (C.deep_type_has_type Σ _ _ _ _ productR) domain arg_typedR) as [names common].
   assert (arg_lower : csize argL + csize argR < comparison_forest_size evidence.1) by lia.
   destruct (template_split_retained_argument_agreement declarations evidence earlier_values
     Γ Δ a b X Z sl sr nX nZ nx ny argL argR contexts common arg_lower) as [answer [argument correct]].
   assert (arg_iff : answer = true <-> template_heterogeneous_conversion Σ Γ a b).
   { split.
     - intro yes. apply (template_split_conversion_heterogeneous wfΣ _ _ _ X). now apply correct.
     - intro converted. apply correct. destruct common as [common]. exact (converted _ _ arg_typedL common). }
   exists answer. split.
   + rw shapeL shapeR.
     destruct (template_partial_shortcut (Ast.tApp (trans f) [trans a]) (Ast.tApp (trans g) [trans b])) eqn:shortcut.
     * destruct (template_split_stopped_application_shortcut _ _ _ _ stoppedL stoppedR shortcut)
         as [_ arguments]. depelim arguments.
       assert (yes : answer = true).
       { eapply template_split_shortcut_answer; [exact argument|assumption]. }
       subst answer. apply template_split_neutral_shortcut. exact shortcut.
     * destruct (template_split_certified_neutral_reader wfΣ hNorm hInj translated (template_constraint_universes Σ)
         Γ f nf (tProd nl sl tl X Y) vl certL) as [V [sourceV [typedV [traceV [[sortedV sizeV] readV]]]]].
       destruct (template_split_certified_neutral_reader wfΣ hNorm hInj translated (template_constraint_universes Σ)
         Δ g ng (tProd nr sr tr Z W) vr certR) as [V' [sourceV' [typedV' [traceV' [[sortedV' sizeV'] readV']]]]].
       pose (queryL := ({| head_task_end := tProd nl sl tl X Y; head_task_red := traceV;
         head_task_stop := C.dn_whnf_prod Σ Γ nl sl tl X Y |} : template_head_task (Σ := Σ) Γ V)).
       pose (queryR := ({| head_task_end := tProd nr sr tr Z W; head_task_red := traceV';
         head_task_stop := C.dn_whnf_prod Σ Δ nr sr tr Z W |} : template_head_task (Σ := Σ) Δ V')).
       assert (lowerL : template_partial_evidence_lt
         (template_task_forest (task_head Γ V queryL), template_task_syntax (task_head Γ V queryL)) evidence).
       { left. cbn [fst]. rw template_task_forest_size.
         change (csize traceV + 1 < comparison_forest_size evidence.1). lia. }
       assert (lowerR : template_partial_evidence_lt
         (template_task_forest (task_head Δ V' queryR), template_task_syntax (task_head Δ V' queryR)) evidence).
       { left. cbn [fst]. rw template_task_forest_size.
         change (csize traceV' + 1 < comparison_forest_size evidence.1). lia. }
       eapply template_split_application; [exact shortcut|exact compared| | |].
       -- exact (readV evidence ltac:(lia) earlier_heads).
       -- exact (readV' evidence ltac:(lia) earlier_heads).
       -- eapply template_split_arguments_cons.
          ++ exact (earlier_heads Γ V queryL lowerL vl sortedV).
          ++ exact (earlier_heads Δ V' queryR lowerR vr sortedV').
          ++ change (nl.(binder_relevance) = nr.(binder_relevance)) in names.
             rw names. apply ReflectEq.eqb_refl.
          ++ eapply template_split_compare_relevance; [| |exact argument].
             ** symmetry. exact (template_binder_relevance_sort
                  (inversion_tProd (C.deep_type_has_type Σ _ _ _ _ productL)).1).
             ** symmetry. exact (template_binder_relevance_sort
                  (inversion_tProd (C.deep_type_has_type Σ _ _ _ _ productR)).1).
          ++ destruct answer; constructor.
   + split.
     * intro yes. exact (@template_application_heterogeneous_conversion _ _ wfΣ hInj Γ f g
         (mk_app_annot na sa sb A B a) (mk_app_annot nb sc sd D E b) head_conversion (proj1 arg_iff yes)).
     * intros no [agreed]. depelim agreed.
       assert (yes : answer = true).
       { apply (proj2 arg_iff). apply (template_split_conversion_heterogeneous wfΣ _ _ _ A).
         apply sq. assumption. }
       congruence.
 - exists false. split.
   + rw shapeL shapeR. apply template_split_application_heads_false; [|exact compared].
     destruct (template_partial_shortcut (Ast.tApp (trans f) [trans a]) (Ast.tApp (trans g) [trans b])) eqn:shortcut;
       [|reflexivity].
     destruct (template_split_stopped_application_shortcut _ _ _ _ stoppedL stoppedR shortcut) as [heads _].
     pose proof (accepted := template_split_neutral_shortcut declarations (template_constraint_universes Σ)
       (trans_local Γ) (trans_local Δ) (trans f) (trans g) heads).
     discriminate (graph_functional body _ _ _ compared accepted).
   + split; [discriminate|]. intros no [agreed]. depelim agreed.
     apply (negative eq_refl). apply sq. assumption.
Qed.

Theorem template_split_atomic_application_agreement Γ Δ t u evidence
 (heads : template_split_atomic_applications t u = true)
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall v, typing Σ Ξ V (tSort v) ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_neutrals : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 destruct t; try discriminate heads; destruct u; try discriminate heads.
 apply andb_true_iff in heads as [headsL headsR].
 destruct represented as [[n [m [T [U [s [r [left [right forest]]]]]]]] syntax].
 eapply (template_split_certified_application_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right headsL headsR evidence);
   [|exact earlier_heads|exact earlier_values|exact earlier_neutrals].
 rw forest. change (csize left + csize right <= csize left + (csize right + 0)). lia.
Qed.

End Agreement.
