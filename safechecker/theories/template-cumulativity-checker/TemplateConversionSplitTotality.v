(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversionBackend.
(* Distributed under the terms of the MIT license. *)
(** The two-context checker's coverage, joint induction and totality.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionTwoContextsValueCoverage] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv PCUICCases PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs TemplateConversionOrigins TemplateConversionComparisonRanks TemplateConversionTwoContexts TemplateConversionSplitValues TemplateConversionSplitTypes TemplateConversionSplitNeutrals TemplateConversionVerdicts.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison.
From Equations Require Equations.
From Stdlib Require ssreflect Logic.Eqdep_dec.
(** A typing at a sort that is not SProp makes the typed type relevant. *)
Ltac nonproof_relevant h e :=
  eexists; split; [exact h|constructor; clear -e;
    lazymatch type of e with Universes.Sort.is_sprop ?s = false => destruct s; first [reflexivity|discriminate e] end].

(** Every sort is relevant: it lives in its successor, which is never SProp. *)
Ltac sort_relevant typed :=
  lazymatch type of typed with PCUICTyping.typing ?Σ ?Γ _ (PCUICAst.tSort ?v) =>
    exists (Universes.Sort.super v); split;
    [apply (PCUICTyping.type_Sort Σ Γ v (PCUICTyping.typing_wf_local typed));
     eapply PCUICWfUniverses.typing_wf_sort; [eassumption|exact typed]
    |constructor; destruct v; reflexivity] end.

Module TemplateConversionTwoContextsValueCoverage.
Arguments existT {A P}.
(** Exhaustiveness of value dispatch at exposed, well-typed heads. *)
Import utils.
Import config BasicAst Universes Reflect.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv PCUICCases PCUICConversionBoundary PCUICAnnotatedCumulTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionComparisonRanks.TemplateConversionNeutralProgress TemplateConversionTwoContexts TemplateConversionSplitValues.TemplateConversionTwoContextsFunctionAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsRecords TemplateConversionSplitTypes.TemplateConversionTwoContextsConstructors TemplateConversionSplitTypes.TemplateConversionTwoContextsMixedTypes TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues TemplateConversionSplitValues.TemplateConversionTwoContextsValueReduction TemplateConversionSplitValues.TemplateConversionTwoContextsEtaCoverage TemplateConversionSplitValues.TemplateConversionTwoContextsConstructorMismatch TemplateConversionSplitValues.TemplateConversionTwoContextsCofixAgreement TemplateConversionSplitValues.TemplateConversionTwoContextsCofixSpines TemplateConversionSplitValues.TemplateConversionTwoContextsOpaqueValues TemplateConversionSplitValues.TemplateConversionTwoContextsLiterals TemplateConversionSplitNeutrals.TemplateConversionTwoContextsAppliedMismatch TemplateSyntaxEquality TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch PCUICSafeConversionComplete PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison.
Import Equations.
Import ssreflect Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.


Definition template_split_sorted_value {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (p : origin_view_problem (Σ := Σ)) : bool :=
 match p.(origin_request).(problem_kind), p.(origin_request).(problem_type), p.(request_origin).(origin_type) with
 | CompareValue, tSort _, tSort _ => true | _, _, _ => false end.

Section Coverage.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).
Local Abbreviation guards := (complete_view_attempt
 (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison))).

Lemma template_split_complete_positive Γ A s (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥)
 (positive : ∥ declarative_positive_type Σ Γ A ∥) :
 decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards sorted <> None.
Proof.
 destruct positive as [positive].
 eapply decide_positive_type_using_total; [|exact positive].
 unfold neutral_guard_queries_total. intros. discriminate.
Qed.

Lemma template_split_complete_opaque Γ t T (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥)
 (opaque : ∥ declarative_opaque_head Σ Γ t ∥) :
 guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards t typed <> None.
Proof.
 destruct opaque as [opaque]. eapply guarded_opaque_head_total; [|exact opaque].
 unfold neutral_guard_queries_total. intros. discriminate.
Qed.

Lemma template_split_value_neutral_present (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (left : ∥ C.whne Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (right : ∥ C.whne Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥) :
 template_split_value_neutral_frame wfΣ hInj hHeads hNorm hComparison parent evidence represented <> None.
Proof.
 unfold template_split_value_neutral_frame.
 eapply try_origin_neutral_frame_total.
 - refine {| origin_frame_nonproof := nonproof; origin_frame_positive := fun _ => positive;
     origin_frame_own_positive := fun _ => ownPositive; origin_frame_left := left;
     origin_frame_own_right := right; origin_frame_common_right := fun _ => _ |}.
   exact (origin_neutral_common (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent nonproof ownPositive right).
 - unfold neutral_guard_queries_total. intros. discriminate.
 - unfold neutral_guard_queries_total. intros. discriminate.
 - unfold neutral_guard_queries_total. intros. discriminate.
 - unfold neutral_guard_queries_total. intros. discriminate.
Qed.

Lemma template_split_residual_positive (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (typeL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (typeR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (core : PCUICChainCollapse.lift_core parent.(origin_request).(problem_type) = parent.(origin_request).(problem_type))
 (ownCore : PCUICChainCollapse.lift_core parent.(request_origin).(origin_type) = parent.(request_origin).(origin_type))
 (sorts : template_split_sorted_value parent = false)
 (functions : template_split_function_view parent = None)
 (records : template_split_record_view parent = None) :
 ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥ /\
 ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥ /\
 (forall s, parent.(origin_request).(problem_type) <> tSort s) /\
 (forall s, parent.(request_origin).(origin_type) <> tSort s).
Proof.
 pose proof (origin_type_head_agreement (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent typeL typeR core ownCore) as agreement.
 assert (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥ /\
   (forall s, parent.(origin_request).(problem_type) <> tSort s)).
 { pose proof (typed_type_head_certificate (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) _ _ _
     parent.(origin_request).(problem_type_sorted) typeL) as [[n cert]].
   destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]].
   cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
     problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
     origin_right_typed origin_type_sorted origin_contexts origin_sorts] in *. subst kind.
   unfold C.deep_type_whnf in cert. depelim cert.
   all: try solve [exfalso; cbn [PCUICChainCollapse.lift_core] in core;
     apply (f_equal PCUICSize.size) in core; cbn [PCUICSize.size] in core; exact (n_Sn _ core)].
   - destruct agreement as [agreement].
     destruct (sort_agreement_right Γ _ R (sq agreement)) as [S' shape]. subst R. discriminate sorts.
   - exfalso. destruct agreement as [agreement].
     destruct (deep_product_agreement_left agreement) as [na' [sa' [sb' [dom' [cod' [shape [names [sortsA [wsA' [sortsB [wsB' converted]]]]]]]]]]]. subst R.
     destruct (product_annotation_sorts_wf (sq wfΣ) Γ na sA sB A0 B s (sq t0)) as [wsA wsB].
     lazymatch type of functions with template_split_function_view ?p = None =>
       exact (template_split_function_view_present p na sA sB A0 B na' sa' sb' dom' cod'
         eq_refl eq_refl names sortsA wsA wsA' sortsB wsB wsB' functions) end.
   - destruct (eta_record idecl) eqn:record.
     + exfalso. destruct agreement as [agreement].
       destruct (deep_ind_agreement_left agreement)
         as [[inst' [args' [md' [id' [shape rest]]]]]|[inst' [args' [md' [id' [v' [declared' [hv' _]]]]]]]].
       2: { destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
              (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [e1 e2]. subst md' id'.
            destruct (PCUICChainCollapse.ind_var_movable _ _ _ _ hv') as [hm _].
            unfold ind_movable in hm. rw record in hm. discriminate hm. }
       subst R.
       destruct (eta_record_inv record) as [cd [ctors [indices fields]]].
       assert (declared : declared_constructor Σ (i,0) mdecl idecl cd).
       { split; [exact d|]. cbn. now rw ctors. }
       lazymatch type of records with template_split_record_view ?p = None =>
         exact (template_split_record_view_present wfΣ p i u0 args inst' args' mdecl idecl cd
           eq_refl eq_refl declared record records) end.
     + split; [|intros targetSort impossible; discriminate impossible]. apply sq. eapply dpt_ind; [exact d|exact record|].
       apply relevance_of_nonproof.
       pose proof (PCUICNormalComplete.compare_sort_is_prop (Σ := Σ)  _ _
         (proj1 (normal_sort_eqb_spec Σ _ _) ltac:(match goal with h : normal_sort_eqb _ _ _ = true |- _ => exact h end))) as relevance.
       rw -relevance. exact nonproof.
   - destruct (eta_record idecl) eqn:record.
     + exfalso. destruct agreement as [agreement].
       destruct (deep_ind_agreement_left agreement)
         as [[inst' [args' [md' [id' [shape rest]]]]]|[inst' [args' [md' [id' [v' [declared' [hv' _]]]]]]]].
       2: { destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
              (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [e1 e2]. subst md' id'.
            destruct (PCUICChainCollapse.ind_var_movable _ _ _ _ hv') as [hm _].
            unfold ind_movable in hm. rw record in hm. discriminate hm. }
       subst R.
       destruct (eta_record_inv record) as [cd [ctors [indices fields]]].
       assert (declared : declared_constructor Σ (i,0) mdecl idecl cd).
       { split; [exact d|]. cbn. now rw ctors. }
       lazymatch type of records with template_split_record_view ?p = None =>
         exact (template_split_record_view_present wfΣ p i u0 args inst' args' mdecl idecl cd
           eq_refl eq_refl declared record records) end.
     + split; [|intros targetSort impossible; discriminate impossible]. apply sq. eapply dpt_ind; [exact d|exact record|].
       apply relevance_of_nonproof.
       pose proof (PCUICNormalComplete.compare_sort_is_prop (Σ := Σ)  _ _
         (proj1 (normal_sort_eqb_spec Σ _ _) ltac:(match goal with h : normal_sort_eqb _ _ _ = true |- _ => exact h end))) as relevance.
       rw -relevance. exact nonproof.
   - split.
     + apply sq. eapply dpt_neutral; [eassumption|eassumption|apply relevance_of_nonproof; exact nonproof].
     + intros targetSort shape. subst A. eapply deep_whne_not_sort; eassumption. }
 destruct positive as [positive notSort]. split; [exact positive|]. split.
 - exact (origin_positive_own (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent nonproof agreement positive ownCore).
 - split; [exact notSort|]. intros s shape. destruct agreement as [agreement]. rw shape in agreement.
   depelim agreement.
   + eapply notSort. exact H.
   + eapply deep_whne_not_sort; eassumption.
   + match goal with l : PCUICNormalInjectivity.lift_pair _ _ _ _ |- _ => depelim l end.
Qed.

(** Logical certificates classify heads only; recursive calls continue to
    descend through the certificates retained by the original request. *)
Lemma template_split_positive_source Γ t A s
 (typed : ∥ Σ ⨾ Γ ⊢ t : A ∥) (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥)
 (nonproof : Sort.is_sprop s = false)
 (positive : ∥ declarative_positive_type Σ Γ A ∥)
 (notSort : forall S, A <> tSort S)
 (stopped : ∥ C.whnf Σ Γ t ∥) :
 (exists i k inst args v params md id cd,
   t = tConstruct i k inst args /\ A = tInd i v params /\
   declared_constructor Σ (i,k) md id cd /\ eta_record id = false) \/
 (exists ds idx args, t = mkApps (tCoFix ds idx) args) \/ ∥ C.whne Σ Γ t ∥ \/ (exists p, t = tPrim p).
Proof.
 destruct (positive_type_head (sq wfΣ) positive) as [typeHead [nonfunction nonrecord]].
 pose proof (typed_stable_normal (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   Γ t A s typed sorted nonproof typeHead stopped) as [[n [nA normal]]].
 unfold C.deep_normal_whnf in normal. depelim normal.
 - exfalso. apply (notSort S). reflexivity.
 - exfalso. apply (notSort S). reflexivity.
 - contradiction.
 - exfalso. apply (notSort S). reflexivity.
 - exfalso. apply (notSort S). reflexivity.
 - left. do 9 eexists. split; [reflexivity|]. split; [reflexivity|]. split; eassumption.
 - left. do 9 eexists. split; [reflexivity|]. split; [reflexivity|]. split; eassumption.
 - right. right. right. eexists. reflexivity.
 - right. right. right. eexists. reflexivity.
 - right. right. right. eexists. reflexivity.
 - right. right. right. eexists. reflexivity.
 - exfalso. specialize (nonrecord ind u params mdecl idecl eq_refl (proj1 d)). congruence.
 - right; left. do 3 eexists. reflexivity.
 - right; right; left. apply sq. exact (PCUICNormalComplete.normal_derivation_neutral_whne wfΣ normal2).
 - exfalso. apply (notSort S). reflexivity.
 - contradiction.
Qed.


Lemma template_split_constructor_present (parent : origin_view_problem (Σ := Σ))
 i k l inst args inst' args' v params v' params' md id cd cd'
 (shape : parent.(origin_request).(problem_left) = tConstruct i k inst args)
 (rightShape : parent.(origin_request).(problem_right) = tConstruct i l inst' args')
 (typeShape : parent.(origin_request).(problem_type) = tInd i v params)
 (ownShape : parent.(request_origin).(origin_type) = tInd i v' params')
 (declared : declared_constructor Σ (i,k) md id cd)
 (declared' : declared_constructor Σ (i,l) md id cd') (nonrecord : eta_record id = false) :
 template_split_constructor_view parent <> None.
Proof.
 assert (lookup : lookup_inductive Σ i = Some (md,id)).
 { unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
   rw (conv_boundary_ind_lookup (wfΣ := wfΣ) (proj1 declared)) (proj2 (proj1 declared)). reflexivity. }
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts osorts]].
 cbn in shape, rightShape, typeShape, ownShape. subst t u T U.
 unfold template_split_constructor_view. cbn [origin_request request_origin problem_left problem_right problem_type origin_type].
 eapply boolean_check_progress; [apply ReflectEq.eqb_refl|intro family].
 eapply boolean_check_progress; [apply ReflectEq.eqb_refl|intro resultFamily].
 eapply boolean_check_progress; [apply ReflectEq.eqb_refl|intro ownFamily].
 replace (ReflectEq.eqb_eq i i family) with (@eq_refl inductive i) by (apply UIP_dec; exact eq_dec).
 replace (ReflectEq.eqb_eq i i resultFamily) with (@eq_refl inductive i) by (apply UIP_dec; exact eq_dec).
 replace (ReflectEq.eqb_eq i i ownFamily) with (@eq_refl inductive i) by (apply UIP_dec; exact eq_dec).
 cbn [eq_rect_r].
 eapply option_pair_check_progress; [exact lookup|intro found].
 eapply option_check_progress; [exact (proj2 declared)|intro ctor].
 eapply option_check_progress; [exact (proj2 declared')|intro ctor'].
 eapply boolean_false_check_progress; [exact nonrecord|intro recordEvidence]. discriminate.
Qed.

Lemma template_split_opaque_mismatch_present (parent : origin_view_problem (Σ := Σ))
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (opaque : ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (ownOpaque : ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (mismatch : template_split_neutral_metadata_mismatch parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) ||
   template_split_applied_head_mismatch parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true) :
 template_split_opaque_mismatch_view wfΣ hInj hHeads hNorm hComparison parent <> None.
Proof.
 unfold template_split_opaque_mismatch_view.
 eapply boolean_check_progress; [exact mismatch|intro different].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards parent.(origin_request).(problem_type_sorted)) eqn:leftPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards parent.(request_origin).(origin_type_sorted)) eqn:rightPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards _ parent.(origin_request).(problem_left_typed)) eqn:leftOpaque.
 2: { exfalso. exact (template_split_complete_opaque _ _ _ _ opaque leftOpaque). }
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards _ parent.(request_origin).(origin_right_typed)) eqn:rightOpaque.
 2: { exfalso. exact (template_split_complete_opaque _ _ _ _ ownOpaque rightOpaque). }
 discriminate.
Qed.

Lemma template_split_prim_present (parent : origin_view_problem (Σ := Σ)) p p'
 (leftShape : parent.(origin_request).(problem_left) = tPrim p)
 (rightShape : parent.(origin_request).(problem_right) = tPrim p')
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥) :
 template_split_prim_view wfΣ hInj hHeads hNorm hComparison parent <> None.
Proof.
 unfold template_split_prim_view.
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts osorts]].
 cbn in leftShape, rightShape. subst t u.
 cbn [origin_request request_origin problem_left problem_right problem_type_sorted origin_type_sorted].
 cbv beta iota zeta.
 lazymatch goal with |- context [decide_positive_type_typed_using ?w ?i ?q ?n ?c ?g hs] => destruct (decide_positive_type_typed_using w i q n c g hs) eqn:leftPositive end.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 lazymatch goal with |- context [decide_positive_type_typed_using ?w ?i ?q ?n ?c ?g ownSort] => destruct (decide_positive_type_typed_using w i q n c g ownSort) eqn:rightPositive end.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 try rw leftPositive. try rw rightPositive. cbv beta iota. discriminate.
Qed.

Lemma template_split_cofix_present (parent : origin_view_problem (Σ := Σ)) ds es idx idx'
 (shape : parent.(origin_request).(problem_left) = tCoFix ds idx)
 (rightShape : parent.(origin_request).(problem_right) = tCoFix es idx')
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥) :
 template_split_cofix_view wfΣ hInj hHeads hNorm hComparison parent <> None.
Proof.
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts osorts]].
 cbn in shape, rightShape. subst t u.
 unfold template_split_cofix_view. cbn [origin_request request_origin problem_left problem_right problem_type_sorted origin_type_sorted].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards hs) eqn:leftPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards ownSort) eqn:rightPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 rw leftPositive rightPositive. discriminate.
Qed.

Lemma template_split_cofix_spines_present (parent : origin_view_problem (Σ := Σ)) ds es idx idx' a args b bs
 (shape : parent.(origin_request).(problem_left) = mkApps (tCoFix ds idx) (a :: args))
 (rightShape : parent.(origin_request).(problem_right) = mkApps (tCoFix es idx') (b :: bs))
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥) :
 template_split_cofix_spines_view wfΣ hInj hHeads hNorm hComparison parent <> None.
Proof.
 unfold template_split_cofix_spines_view.
 eapply (pair_check_progress _ _ (tCoFix ds idx) (a :: args)).
 { rw shape. apply decompose_app_mkApps. reflexivity. }
 intro leftShape.
 eapply (pair_check_progress _ _ (tCoFix es idx') (b :: bs)).
 { rw rightShape. apply decompose_app_mkApps. reflexivity. }
 intro rightSpine.
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards parent.(origin_request).(problem_type_sorted)) eqn:leftPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards parent.(request_origin).(origin_type_sorted)) eqn:rightPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 discriminate.
Qed.


Lemma template_split_constructor_left_mismatch_present (parent : origin_view_problem (Σ := Σ)) i k inst args
 (shape : parent.(origin_request).(problem_left) = tConstruct i k inst args)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (ownOpaque : ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥) :
 template_split_constructor_mismatch_view wfΣ hInj hHeads hNorm hComparison parent <> None.
Proof.
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts osorts]].
 cbn in shape. subst t.
 unfold template_split_constructor_mismatch_view.
 cbn [origin_request request_origin problem_left problem_right problem_type_sorted origin_type_sorted problem_left_typed origin_right_typed].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards hs) eqn:leftPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards ownSort) eqn:rightPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards _ own) eqn:rightOpaque.
 2: { exfalso. exact (template_split_complete_opaque _ _ _ _ ownOpaque rightOpaque). }
 rw leftPositive rightPositive rightOpaque. discriminate.
Qed.

Lemma template_split_constructor_right_mismatch_present (parent : origin_view_problem (Σ := Σ)) i k inst args
 (shape : parent.(origin_request).(problem_right) = tConstruct i k inst args)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (opaque : ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥) :
 template_split_constructor_mismatch_view wfΣ hInj hHeads hNorm hComparison parent <> None.
Proof.
 pose proof (template_split_opaque_source_tag _ _ opaque) as tags.
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts osorts]].
 cbn in shape, tags. subst u.
 unfold template_split_constructor_mismatch_view.
 cbn [origin_request request_origin problem_left problem_right problem_type_sorted origin_type_sorted problem_left_typed origin_right_typed].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards hs) eqn:leftPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards ownSort) eqn:rightPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards _ ht) eqn:leftOpaque.
 2: { exfalso. exact (template_split_complete_opaque _ _ _ _ opaque leftOpaque). }
 rw leftPositive rightPositive leftOpaque.
 destruct t; try discriminate; destruct tags as [tags|[tags|tags]]; discriminate.
Qed.
End Coverage.

Lemma template_split_cofix_neutral_different ds idx args t
 (source : template_source_neutral_type_head t) reverse :
 let left := if reverse then t else mkApps (tCoFix ds idx) args in
 let right := if reverse then mkApps (tCoFix ds idx) args else t in
 template_split_neutral_metadata_mismatch left right || template_split_applied_head_mismatch left right = true.
Proof.
 cbv beta iota zeta.
 unfold template_source_neutral_type_head, head in source.
 destruct (decompose_app t) as [h bs] eqn:spine. cbn [fst] in source.
 rw (decompose_app_inv spine).
 destruct args using rev_ind; destruct bs using rev_ind.
 - destruct reverse; destruct h; try contradiction source; reflexivity.
 - rw mkApps_app. cbn [mkApps mkApp].
   destruct reverse; reflexivity.
 - rw mkApps_app. cbn [mkApps mkApp].
   destruct reverse; destruct h; try contradiction source; reflexivity.
 - destruct reverse; apply Bool.orb_true_iff; right; unfold template_split_applied_head_mismatch;
   rw !decompose_app_mkApps; try reflexivity.
   all: destruct args; destruct bs; cbn [app]; destruct h; try contradiction source; reflexivity.
Qed.

Lemma template_split_cofix_mixed_different ds idx es idx' args reverse
 (nonempty : args <> []) :
 let left := if reverse then mkApps (tCoFix ds idx) args else tCoFix es idx' in
 let right := if reverse then tCoFix es idx' else mkApps (tCoFix ds idx) args in
 template_split_neutral_metadata_mismatch left right = true.
Proof.
 cbv beta iota zeta. destruct args using rev_ind; [contradiction|].
 rw mkApps_app. cbn [mkApps mkApp]. destruct reverse; reflexivity.
Qed.

Lemma template_split_prim_neutral_different p t
 (source : template_source_neutral_type_head t) reverse :
 let left := if reverse then t else tPrim p in
 let right := if reverse then tPrim p else t in
 template_split_neutral_metadata_mismatch left right || template_split_applied_head_mismatch left right = true.
Proof.
 cbv beta iota zeta.
 unfold template_source_neutral_type_head, head in source.
 destruct (decompose_app t) as [h bs] eqn:spine. cbn [fst] in source.
 rw (decompose_app_inv spine).
 destruct bs using rev_ind.
 - destruct reverse; destruct h; try contradiction source; reflexivity.
 - rw mkApps_app. cbn [mkApps mkApp]. destruct reverse; reflexivity.
Qed.

Lemma template_split_prim_cofix_different p ds idx args reverse :
 let left := if reverse then mkApps (tCoFix ds idx) args else tPrim p in
 let right := if reverse then tPrim p else mkApps (tCoFix ds idx) args in
 template_split_neutral_metadata_mismatch left right = true.
Proof.
 cbv beta iota zeta. destruct args using rev_ind.
 - destruct reverse; reflexivity.
 - rw mkApps_app. cbn [mkApps mkApp]. destruct reverse; reflexivity.
Qed.

Section Exhaustive.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Theorem template_split_value_classifiers_exhaustive (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (typeL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (typeR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (core : PCUICChainCollapse.lift_core parent.(origin_request).(problem_type) = parent.(origin_request).(problem_type))
 (ownCore : PCUICChainCollapse.lift_core parent.(request_origin).(origin_type) = parent.(request_origin).(origin_type))
 (sourceL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (sourceR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (sorts : template_split_sorted_value parent = false)
 (neutrals : template_split_value_neutral_frame wfΣ hInj hHeads hNorm hComparison parent evidence represented = None)
 (functions : template_split_function_view parent = None)
 (records : template_split_record_view parent = None)
 (constructors : template_split_constructor_view parent = None)
 (constructorMismatch : template_split_constructor_mismatch_view wfΣ hInj hHeads hNorm hComparison parent = None)
 (noCofix : template_split_cofix_view wfΣ hInj hHeads hNorm hComparison parent = None)
 (cofixSpines : template_split_cofix_spines_view wfΣ hInj hHeads hNorm hComparison parent = None)
 (opaqueMismatch : template_split_opaque_mismatch_view wfΣ hInj hHeads hNorm hComparison parent = None)
 (literals : template_split_prim_view wfΣ hInj hHeads hNorm hComparison parent = None) : False.
Proof.
 destruct (template_split_residual_positive wfΣ hInj hHeads hNorm hComparison parent value nonproof typeL typeR core ownCore sorts functions records)
   as [positive [ownPositive [notSort ownNotSort]]].
 assert (ownNonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 pose proof (template_split_positive_source wfΣ hInj hHeads hNorm hComparison _ _ _ _
   parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_type_sorted)
   nonproof positive notSort sourceL) as left.
 pose proof (template_split_positive_source wfΣ hInj hHeads hNorm hComparison _ _ _ _
   parent.(request_origin).(origin_right_typed) parent.(request_origin).(origin_type_sorted)
   ownNonproof ownPositive ownNotSort sourceR) as right.
 destruct left as [[i [k [inst [args [v [params [md [id [cd [shape [typeShape [declared nonrecord]]]]]]]]]]]]
   |[[ds [idx [xs shape]]]|[leftNeutral|[p shape]]]];
 destruct right as [[j [l [inst' [args' [v' [params' [md' [id' [cd' [rightShape [ownShape [declared' nonrecord']]]]]]]]]]]]
   |[[es [idx' [ys rightShape]]]|[rightNeutral|[p' rightShape]]]].
 - pose proof (origin_type_head_agreement (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent typeL typeR core ownCore) as [agreement].
   rw typeShape ownShape in agreement.
   assert (family : j = i).
   { destruct (deep_ind_agreement_left agreement)
       as [[ownInst [ownParams [md0 [id0 [same rest]]]]]
          |[ownInst [ownParams [md0 [id0 [v0 [d0 [hv0 [c1 [c2 [cmp [chain [same|[sb [s' same]]]]]]]]]]]]]]].
     - injection same as family. exact family.
     - injection same as family. exact family.
     - discriminate same. }
   subst j.
   destruct (declared_inductive_inj
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 declared))
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 declared'))) as [sameMD sameID]. subst md' id'.
   exact (template_split_constructor_present wfΣ parent
     i k l inst args inst' args' v params v' params' md id cd cd'
     shape rightShape typeShape ownShape declared declared' nonrecord constructors).
 - apply (template_split_constructor_left_mismatch_present wfΣ hInj hHeads hNorm hComparison parent i k inst args
     shape positive ownPositive); [|exact constructorMismatch].
   rw rightShape. apply sq. apply doh_cofix.
 - apply (template_split_constructor_left_mismatch_present wfΣ hInj hHeads hNorm hComparison parent i k inst args
     shape positive ownPositive); [|exact constructorMismatch].
   destruct rightNeutral as [neutral]. apply sq. now apply doh_neutral.
 - apply (template_split_constructor_left_mismatch_present wfΣ hInj hHeads hNorm hComparison parent i k inst args
     shape positive ownPositive); [|exact constructorMismatch].
   rw rightShape. apply sq. apply doh_prim.
 - apply (template_split_constructor_right_mismatch_present wfΣ hInj hHeads hNorm hComparison parent j l inst' args'
     rightShape positive ownPositive); [|exact constructorMismatch].
   rw shape. apply sq. apply doh_cofix.
 - destruct xs as [|x xs]; destruct ys as [|y ys].
   + cbn [mkApps] in shape, rightShape.
     exact (template_split_cofix_present wfΣ hInj hHeads hNorm hComparison parent ds es idx idx'
       shape rightShape positive ownPositive noCofix).
   + apply (template_split_opaque_mismatch_present wfΣ hInj hHeads hNorm hComparison parent positive ownPositive);
       [rw shape; apply sq; apply doh_cofix |rw rightShape; apply sq; apply doh_cofix| |exact opaqueMismatch].
     apply Bool.orb_true_iff. left. rw shape rightShape. cbn [mkApps].
     exact (template_split_cofix_mixed_different es idx' ds idx (y :: ys) false ltac:(discriminate)).
   + apply (template_split_opaque_mismatch_present wfΣ hInj hHeads hNorm hComparison parent positive ownPositive);
       [rw shape; apply sq; apply doh_cofix |rw rightShape; apply sq; apply doh_cofix| |exact opaqueMismatch].
     apply Bool.orb_true_iff. left. rw shape rightShape. cbn [mkApps].
     exact (template_split_cofix_mixed_different ds idx es idx' (x :: xs) true ltac:(discriminate)).
   + exact (template_split_cofix_spines_present wfΣ hInj hHeads hNorm hComparison parent ds es idx idx'
       x xs y ys shape rightShape positive ownPositive cofixSpines).
 - apply (template_split_opaque_mismatch_present wfΣ hInj hHeads hNorm hComparison parent positive ownPositive);
     [rw shape; apply sq; apply doh_cofix|destruct rightNeutral as [n]; apply sq; now apply doh_neutral| |exact opaqueMismatch].
   rw shape. destruct rightNeutral as [n].
   apply (template_split_cofix_neutral_different ds idx xs _ (template_certified_source_neutral_head _ _ n) false).
 - apply (template_split_opaque_mismatch_present wfΣ hInj hHeads hNorm hComparison parent positive ownPositive);
     [rw shape; apply sq; apply doh_cofix|rw rightShape; apply sq; apply doh_prim| |exact opaqueMismatch].
   apply Bool.orb_true_iff. left. rw shape rightShape.
   exact (template_split_prim_cofix_different p' ds idx xs true).
 - apply (template_split_constructor_right_mismatch_present wfΣ hInj hHeads hNorm hComparison parent j l inst' args'
     rightShape positive ownPositive); [|exact constructorMismatch].
   destruct leftNeutral as [neutral]. apply sq. now apply doh_neutral.
 - apply (template_split_opaque_mismatch_present wfΣ hInj hHeads hNorm hComparison parent positive ownPositive);
     [destruct leftNeutral as [n]; apply sq; now apply doh_neutral|rw rightShape; apply sq; apply doh_cofix| |exact opaqueMismatch].
   rw rightShape. destruct leftNeutral as [n].
   apply (template_split_cofix_neutral_different es idx' ys _ (template_certified_source_neutral_head _ _ n) true).
 - exact (template_split_value_neutral_present wfΣ hInj hHeads hNorm hComparison parent evidence represented
     nonproof positive ownPositive leftNeutral rightNeutral neutrals).
 - apply (template_split_opaque_mismatch_present wfΣ hInj hHeads hNorm hComparison parent positive ownPositive);
     [destruct leftNeutral as [n]; apply sq; now apply doh_neutral|rw rightShape; apply sq; apply doh_prim| |exact opaqueMismatch].
   rw rightShape. destruct leftNeutral as [n].
   apply (template_split_prim_neutral_different p' _ (template_certified_source_neutral_head _ _ n) true).
 - apply (template_split_constructor_right_mismatch_present wfΣ hInj hHeads hNorm hComparison parent j l inst' args'
     rightShape positive ownPositive); [|exact constructorMismatch].
   rw shape. apply sq. apply doh_prim.
 - apply (template_split_opaque_mismatch_present wfΣ hInj hHeads hNorm hComparison parent positive ownPositive);
     [rw shape; apply sq; apply doh_prim|rw rightShape; apply sq; apply doh_cofix| |exact opaqueMismatch].
   apply Bool.orb_true_iff. left. rw shape rightShape.
   exact (template_split_prim_cofix_different p es idx' ys false).
 - apply (template_split_opaque_mismatch_present wfΣ hInj hHeads hNorm hComparison parent positive ownPositive);
     [rw shape; apply sq; apply doh_prim|destruct rightNeutral as [n]; apply sq; now apply doh_neutral| |exact opaqueMismatch].
   rw shape. destruct rightNeutral as [n].
   apply (template_split_prim_neutral_different p _ (template_certified_source_neutral_head _ _ n) false).
 - exact (template_split_prim_present wfΣ hInj hHeads hNorm hComparison parent p p' shape rightShape positive ownPositive literals).
Qed.
End Exhaustive.
End TemplateConversionTwoContextsValueCoverage.

(** * [TemplateConversionTwoContextsJoint] *)
From MetaRocq.PCUIC Require PCUICSize.
From MetaRocq.SafeChecker Require TemplateConversionHeadRanks TemplateConversionPrincipalReaders PCUICCertifiedComparisonOrder.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
From Partial Require Partial PFix.
From Stdlib Require Lia.
Module TemplateConversionTwoContextsJoint.
Arguments existT {A P}.
(** Inference and comparison share the retained certificate forest. Readers
    keep their own contexts and all head queries use the same induction. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICSize.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaders.TemplateConversionPrincipalOrder TemplateConversionPrincipalReaders.TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalReaders.TemplateConversionCertifiedReader PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionSplitNeutrals.TemplateConversionTwoContextsReader PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress TemplateConversionPartialProofs.TemplateConversionPartialTypes TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsTypeValues TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues TemplateConversionSplitValues.TemplateConversionTwoContextsFunctionAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsApplications TemplateConversionSplitValues.TemplateConversionTwoContextsOrdinarySpines TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts TemplateConversionSplitTypes.TemplateConversionTwoContextsConstructors TemplateConversionSplitTypes.TemplateConversionTwoContextsRecords TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch TemplateConversionSplitValues.TemplateConversionTwoContextsFixAgreement TemplateConversionSplitValues.TemplateConversionTwoContextsCofixAgreement TemplateConversionSplitValues.TemplateConversionTwoContextsRecursiveSpines TemplateConversionSplitValues.TemplateConversionTwoContextsCofixSpines TemplateConversionSplitNeutrals.TemplateConversionTwoContextsAppliedMismatch TemplateConversionSplitValues.TemplateConversionTwoContextsOpaqueValues TemplateConversionSplitValues.TemplateConversionTwoContextsLiterals TemplateConversionSplitTypes.TemplateConversionTwoContextsMixedTypes TemplateConversionSplitTypes.TemplateConversionTwoContextsMixedTypeValues TemplateConversionSplitTypes.TemplateConversionTwoContextsTypeReduction TemplateConversionSplitValues.TemplateConversionTwoContextsCases TemplateConversionSplitValues.TemplateConversionTwoContextsNeutralCoverage TemplateConversionSplitValues.TemplateConversionTwoContextsValueTypeReduction TemplateConversionSplitValues.TemplateConversionTwoContextsValueReduction TemplateConversionSplitValues.TemplateConversionTwoContextsFunctionReduction TemplateConversionSplitValues.TemplateConversionTwoContextsEtaCoverage TemplateConversionSplitValues.TemplateConversionTwoContextsConstructorMismatch TemplateConversionTwoContextsValueCoverage PCUICSafeConversionComplete.
Import Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Induction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations)
 (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.
Variable core_progress : template_partial_obligation (Σ := Σ) -> Prop.

Definition template_split_principal_progress (request : template_principal_obligation (Σ := Σ)) : Prop :=
 match request with
 | principal_core q => core_progress q
 | principal_read Γ f =>
     exists T, ∥ template_principal_source (Σ := Σ) Γ f T * (Σ ⨾ Γ ⊢ f : T) ∥ /\
       graph body (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans T))
 | principal_apply Γ T args =>
     exists R, ∥ template_principal_spine (Σ := Σ) Γ T args R ∥ /\
       orec_returns body (template_split_import (TemplatePartial.p_apply_type TemplatePartial.call_whnf
         (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args))) (Some (trans R))
 end.

(** Only the core comparison/evaluation cases remain obligations of the
    caller. The inference and spine cases are proved here, using the same
    recursive hypothesis that handles singleton guards. *)
Theorem template_split_principal_simulation_induction
 (head_progress : forall Γ U (query : template_head_task (Σ := Σ) Γ U),
   core_progress (partial_evaluation (task_head Γ U query)) ->
   forall u, Σ ⨾ Γ ⊢ U : tSort u ->
   graph body (split_local (request_whnf (trans_local Γ) (trans U))) (Some (trans query.(head_task_end))))
 (step : forall parent evidence, template_partial_represents parent evidence ->
   (forall child residual, template_principal_represents child residual ->
      template_partial_evidence_lt residual evidence -> template_split_principal_progress child) ->
   core_progress parent) :
 forall request, ∥ {evidence & template_principal_represents request evidence} ∥ ->
   template_split_principal_progress request.
Proof.
 assert (progress : forall evidence request,
   template_principal_represents request evidence -> template_split_principal_progress request).
 { intro evidence. induction (template_partial_evidence_well_founded evidence)
     as [evidence accessible earlier].
   intros request represented. destruct request as [parent|Γ f|Γ T args].
   - apply (step parent evidence represented). intros child residual selected lower.
     exact (earlier residual lower child selected).
   - cbn [template_principal_represents] in represented.
     destruct represented as [n [A [s [cert ->]]]].
     destruct (template_split_certified_neutral_reader wfΣ hNorm hInj translated universes Γ f n A s cert)
       as [T [source [typed [W [s0 [ex [trace [[sorted smaller] read]]]]]]]].
     exists T. split; [exact (sq (source, typed))|].
     apply (read ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typedU. apply (head_progress Δ U query) with (u := u); [|exact typedU].
     exact (earlier _ lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl).
   - cbn [template_principal_represents] in represented.
     destruct represented as [h [n [A [cert ->]]]].
     exists A. split; [exact (sq (template_certified_spine_source _ cert))|].
     apply (template_split_certified_spine_reader wfΣ hNorm hInj translated universes Γ h T args n A cert
       ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typed. apply (head_progress Δ U query) with (u := u); [|exact typed].
     exact (earlier _ lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl). }
 intros request [[evidence represented]]. exact (progress evidence request represented).
Qed.
End Induction.

Section Joint.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.
Local Abbreviation universes := (template_universes Σ).
Context (head_rule : forall Γ t (parent : template_head_task (Σ := Σ) Γ t),
  (forall child, template_task_lt child (task_head Γ t parent) ->
    template_partial_head_call_progress
      (model := template_split_local_model declarations universes) child) ->
  template_partial_head_call_progress
    (model := template_split_local_model declarations universes) (task_head Γ t parent)).


Definition template_split_joint_core (request : template_partial_obligation (Σ := Σ)) : Prop :=
 match request with
 | partial_evaluation task => template_partial_head_call_progress (declarations := declarations) (model := template_split_local_model declarations universes) task
 | partial_comparison (simulation_types p) =>
     template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p
 | partial_comparison (simulation_value p) =>
     match p.(origin_request).(problem_kind) with
     | CompareValue => template_split_value_agreement declarations p
     | CompareNeutral => template_split_neutral_agreement (Σ := Σ) declarations
         p.(origin_request).(problem_context) p.(request_origin).(origin_context)
         p.(origin_request).(problem_left) p.(origin_request).(problem_right)
     end
 | partial_neutral Γ t u => template_split_neutral_agreement (Σ := Σ) declarations Γ Γ t u
 | partial_neutral_between Γ Δ t u => template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u
 end.

Definition template_split_request_shortcut (request : template_partial_obligation (Σ := Σ)) : bool :=
 match request with
 | partial_evaluation _ => false
 | partial_comparison (simulation_value p) =>
     template_partial_shortcut (trans p.(origin_request).(problem_left)) (trans p.(origin_request).(problem_right))
 | partial_comparison (simulation_types p) =>
     template_partial_shortcut (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left))
 | partial_neutral _ t u | partial_neutral_between _ _ t u =>
     template_partial_shortcut (trans t) (trans u)
 end.

Definition template_split_request_stuck (request : template_partial_obligation (Σ := Σ)) : Prop :=
 match request with
 | partial_comparison (simulation_value p) => p.(origin_request).(problem_kind) = CompareNeutral ->
     template_stuck_shape p.(origin_request).(problem_left) = true /\
     template_stuck_shape p.(origin_request).(problem_right) = true
 | partial_neutral _ t u | partial_neutral_between _ _ t u =>
     template_stuck_shape t = true /\ template_stuck_shape u = true
 | _ => True
 end.

(** Represented neutral requests carry neutral certificates on both sides, so
    both sides have stuck shapes. *)
Lemma template_split_represents_stuck request evidence
 (represented : template_partial_represents (Σ := Σ) request evidence) : template_split_request_stuck request.
Proof.
 destruct request as [[p|p]|task|Γ t u|Γ Δ t u]; cbn [template_split_request_stuck]; try exact I.
 - intro kind. destruct represented as [[l [r [_ [hl hr]]]] _].
   unfold view_problem_represents in hl, hr.
   cbn [simulation_left simulation_right origin_problem problem_kind problem_left problem_context] in hl, hr.
   rw kind in hl. rw kind in hr.
   destruct hl as [n [A [s [cl _]]]]. destruct hr as [m [B [s' [cr _]]]].
   split; [exact (template_neutral_stuck_shape wfΣ cl)|exact (template_neutral_stuck_shape wfΣ cr)].
 - destruct represented as [[n [m [A [B [s [r [l [rr _]]]]]]]] _].
   split; [exact (template_neutral_stuck_shape wfΣ l)|exact (template_neutral_stuck_shape wfΣ rr)].
 - destruct represented as [[n [m [A [B [s [r [l [rr _]]]]]]]] _].
   split; [exact (template_neutral_stuck_shape wfΣ l)|exact (template_neutral_stuck_shape wfΣ rr)].
Qed.

Lemma template_split_shortcut_core_agreement request
 (stuck : template_split_request_stuck request)
 (accepted : template_split_request_shortcut request = true) : template_split_joint_core request.
Proof.
 destruct request as [[p|p]|task|Γ t u|Γ Δ t u]; try discriminate accepted.
 - cbn [template_split_joint_core template_split_request_stuck] in *.
   destruct p.(origin_request).(problem_kind) eqn:kind.
   + exact (template_split_shortcut_value_agreement wfΣ hInj hHeads hNorm hComparison declarations p accepted).
   + destruct (stuck eq_refl) as [sl sr].
     exact (template_split_shortcut_neutral_agreement wfΣ hInj hHeads hNorm hComparison declarations _ _ _ _ sl sr accepted).
 - exact (template_split_shortcut_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p accepted).
 - destruct stuck as [sl sr].
   exact (template_split_shortcut_neutral_agreement wfΣ hInj hHeads hNorm hComparison declarations _ _ _ _ sl sr accepted).
 - destruct stuck as [sl sr].
   exact (template_split_shortcut_neutral_agreement wfΣ hInj hHeads hNorm hComparison declarations _ _ _ _ sl sr accepted).
Qed.

Lemma template_split_joint_value p (value : p.(origin_request).(problem_kind) = CompareValue) :
 template_split_joint_core (partial_comparison (simulation_value p)) ->
 template_split_value_agreement declarations p.
Proof. unfold template_split_joint_core. now rw value. Qed.


(** Every type request is covered, including reduction to mixed or neutral
    heads. Recursive calls use only the original retained forest. *)
Lemma template_split_types_dispatch (p : template_type_origin (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_types p)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations universes backend)
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_neutrals : forall Γ Δ t u residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p.
Proof.
 destruct (template_partial_shortcut (trans p.(types_left).(problem_left))
   (trans p.(types_right).(problem_left))) eqn:probe.
 { exact (template_split_shortcut_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p probe). }
 destruct (template_split_exposed_type_heads p.(types_left).(problem_left)
   p.(types_right).(problem_left)) eqn:heads.
 { exact (template_split_exposed_types_agreement wfΣ hInj hHeads hNorm hComparison translated
     p heads evidence represented earlier_heads earlier_types earlier_values). }
 destruct (template_split_neutral_type_view wfΣ hInj hHeads hNorm hComparison p)
   as [[left_head right_head]|] eqn:neutral.
 { exact (template_split_neutral_types_agreement wfΣ hInj hHeads hNorm hComparison declarations
     p evidence represented left_head right_head earlier_heads earlier_neutrals). }
 destruct (template_split_mixed_type_view wfΣ hInj hHeads hNorm hComparison p)
   as [mixed_frame|] eqn:mixed.
 { exact (template_split_mixed_types_agreement wfΣ hInj hHeads hNorm hComparison declarations
     p mixed_frame evidence represented earlier_heads). }
 apply (template_split_reducing_types_agreement wfΣ hInj hHeads hNorm hComparison declarations
   p evidence represented probe); [|exact earlier_heads|exact earlier_types].
 intros left right.
 assert (supported : template_simulation_supported (simulation_types p)).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 assert (earlier : forall child, template_simulation_lt (simulation_types child) (simulation_types p) ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child).
 { intros child lower.
   destruct (template_partial_comparison_lower _ _ lower) as [_ select].
   destruct (select evidence represented) as [residual [selected smaller]].
   exact (earlier_types child residual selected smaller). }
 destruct (template_split_stopped_types_covered wfΣ hInj hHeads hNorm hComparison p left right)
   as [[s [s' [X lifted]]]|[[s [s' [X lifted]]]|covered]].
 - exact (template_split_type_lift_left_agreement wfΣ hInj hHeads hNorm hComparison declarations
     p s s' X lifted (sq left) supported earlier).
 - exact (template_split_type_lift_right_agreement wfΣ hInj hHeads hNorm hComparison declarations
     p s s' X lifted (sq right) supported earlier).
 - destruct covered as [covered|[covered|covered]]; congruence.
Qed.

Lemma template_split_neutral_dispatch Γ Δ t u evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall S, Σ ⨾ Ξ ⊢ V : S -> is_relevant typing Σ Ξ S ->
   graph (@template_split_body declarations universes backend)
     (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 pose (sorted_heads := fun Ξ V query lower v typed => earlier_heads Ξ V query lower (tSort v) typed ltac:(sort_relevant typed)).
 destruct (template_split_neutral_metadata_mismatch t u) eqn:mismatch.
 { exact (template_split_neutral_metadata_rejection declarations Γ Δ t u shortcut mismatch). }
 destruct (template_split_applied_head_mismatch t u) eqn:applied_mismatch.
 { exact (template_split_applied_head_rejection wfΣ declarations Γ Δ t u shortcut applied_mismatch). }
 destruct (template_split_bare_fixpoints t u) eqn:recursive.
 { exact (template_split_retained_fix_agreement wfΣ hInj hHeads hNorm hComparison declarations
     Γ Δ t u evidence represented shortcut recursive mismatch earlier_types earlier_values). }
 destruct (template_split_case_heads t u) eqn:cases.
 { exact (template_split_retained_cases_agreement wfΣ hInj hHeads hNorm hComparison declarations translated
     Γ Δ t u evidence represented shortcut cases mismatch earlier_heads earlier_types earlier_values earlier). }
 destruct (template_split_applied_fixpoints t u) eqn:recursive_spines.
 { exact (template_split_retained_fix_spines_agreement wfΣ hInj hHeads hNorm hComparison declarations
     Γ Δ t u evidence represented recursive_spines sorted_heads earlier_types earlier_values). }
 destruct (template_split_simple_neutrals t u) eqn:heads.
 - unfold template_split_simple_neutrals in heads.
   destruct t; try discriminate heads; destruct u; try discriminate heads.
   all: try solve [eapply template_split_atomic_neutral_mismatch;
     [reflexivity|reflexivity|discriminate]].
   + apply template_split_relative_agreement.
   + apply template_split_constant_agreement. exact wfΣ.
   + eapply (template_split_retained_projection_agreement wfΣ hInj hNorm declarations
       Γ Δ _ _ _ _ _ _ _ _ _ _ evidence represented). exact earlier.
 - destruct (template_split_ordinary_applications t u) eqn:applications.
   + exact (template_split_ordinary_spines_agreement wfΣ hInj hNorm translated Γ Δ t u evidence
       applications represented sorted_heads earlier_values earlier).
   + destruct (template_split_retained_neutrals_covered Γ Δ t u evidence represented)
       as [covered|[covered|[covered|[covered|[covered|[covered|covered]]]]]]; congruence.
Qed.

Lemma template_split_neutral_mode_represents p evidence
 (neutral : p.(origin_request).(problem_kind) = CompareNeutral)
 (represented : template_partial_represents (partial_comparison (simulation_value p)) evidence) :
 template_partial_represents (Σ := Σ) (partial_neutral_between
   p.(origin_request).(problem_context) p.(request_origin).(origin_context)
   p.(origin_request).(problem_left) p.(origin_request).(problem_right)) evidence.
Proof.
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 split; [|exact syntax].
 cbn [simulation_left simulation_right] in left_rep, right_rep.
 unfold view_problem_represents in left_rep, right_rep.
 cbn [origin_problem problem_kind problem_context problem_left] in right_rep.
 rw neutral in left_rep, right_rep.
 destruct left_rep as [n [A [s [left_cert left_same]]]].
 destruct right_rep as [m [B [r [right_cert right_same]]]].
 exists n, m, A, B, s, r, left_cert, right_cert. now rw -left_same -right_same.
Qed.

(** Head evaluation, principal inference, application of inferred types,
    SProp values, assigned-type reduction, and type comparison including reduction
    (also for value requests at sorts), and neutral variables/constants/projections
    are proved by the induction itself. Recognized neutral values at positive
    types descend to the neutral cases. Exposed function requests descend to
    their own eta bodies, including exact-erasure shortcuts. Ordinary application spines and pairs of neutral types descend through
    their retained certificates. Record eta and exposed nonrecord constructors
    compose their dependent argument comparisons; all successful structural shortcuts are sound in every mode.
    Neutral cases compare parameters, scrutinees, returns and branches under
    their two original contexts. Bare and applied fix/cofix heads use their original recursive blocks and
    dependent spines. Incompatible opaque heads reject before inference.
    Every retained neutral shape is covered; neutral-mode requests use the neutral runtime entry point.
    Assigned types reduce through retained traces, and subjects reduce to
    smaller endpoint forests at types without function or record eta.
    Value classifiers cover all residual exposed subjects. *)
Theorem template_split_joint_induction :
 forall request, ∥ {evidence & template_principal_represents request evidence} ∥ ->
 template_split_principal_progress (declarations := declarations) universes template_split_joint_core request.
Proof.
 apply (template_split_principal_simulation_induction wfΣ hNorm hInj translated universes
   template_split_joint_core).
 - intros Γ U query ready u typed. apply (ready (tSort u) typed).
   exists (Sort.super u). split;
     [exact (type_Sort Σ Γ u (typing_wf_local typed) (PCUICWfUniverses.typing_wf_sort wfΣ typed))|].
   constructor. destruct u; reflexivity.
 - intros parent evidence represented earlier.
   assert (neutral_ready : forall Γ Δ t u,
     template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence ->
     template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u).
   { intros Γ Δ t u selected.
     destruct (template_partial_shortcut (trans t) (trans u)) eqn:probe.
     { destruct (template_split_represents_stuck _ evidence selected) as [sl sr].
       exact (template_split_shortcut_neutral_agreement wfΣ hInj hHeads hNorm hComparison declarations Γ Δ t u sl sr probe). }
     apply (template_split_neutral_dispatch Γ Δ t u evidence selected probe).
     - intros Ξ V query smaller S typed.
       exact (earlier (principal_core (partial_evaluation (task_head Ξ V query)))
         (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query))
         eq_refl smaller S typed).
     - intros child residual selected' smaller.
       exact (earlier (principal_core (partial_comparison (simulation_types child))) residual selected' smaller).
     - intros child residual kind selected' smaller. apply (template_split_joint_value child kind).
       exact (earlier (principal_core (partial_comparison (simulation_value child))) residual selected' smaller).
     - intros Ξ Ω x y residual selected' smaller.
       exact (earlier (principal_core (partial_neutral_between Ξ Ω x y)) residual selected' smaller).
   }
   destruct (template_split_request_shortcut parent) eqn:probe.
   { exact (template_split_shortcut_core_agreement parent (template_split_represents_stuck parent evidence represented) probe). }
   destruct parent as [request|task|Γ t u|Γ Δ t u].
   + destruct request as [p|p].
     * cbn [template_split_joint_core]. destruct p.(origin_request).(problem_kind) eqn:value.
       -- destruct (Sort.is_sprop p.(origin_request).(problem_sort)) eqn:proof_sort.
          ++ exact (template_split_irrelevant_value_agreement wfΣ hInj hNorm declarations p proof_sort).
          ++ apply (template_split_value_assigned_types_agreement wfΣ hInj hHeads hNorm hComparison declarations
               p evidence represented value proof_sort probe).
             { intros Γ t query smaller T typed.
               exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                 (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                 eq_refl smaller T typed). }
             { intros child residual kind selected smaller. apply (template_split_joint_value child kind).
               exact (earlier (principal_core (partial_comparison (simulation_value child))) residual selected smaller). }
             intros assigned_left_head assigned_right_head.
             assert (lift_earlier : forall child, child.(origin_request).(problem_kind) = CompareValue ->
               origin_forest_lt child p -> template_split_value_agreement declarations child).
             { intros child kind lower.
               destruct (template_partial_comparison_lower _ _ (template_simulation_origin_lower _ _ lower)) as [_ select].
               destruct (select evidence represented) as [residual [selected smaller]].
               apply (template_split_joint_value child kind).
               exact (earlier (principal_core (partial_comparison (simulation_value child))) residual selected smaller). }
             assert (lift_supported : origin_forest_supported p).
             { apply sq. exists evidence.1. exact (proj1 represented). }
             assert (core_or : (exists s s' X, p.(origin_request).(problem_type) = tUp s s' X) \/
               PCUICChainCollapse.lift_core p.(origin_request).(problem_type) = p.(origin_request).(problem_type)).
             { destruct (problem_type (origin_request p)); try (right; reflexivity). left; do 3 eexists; reflexivity. }
             destruct core_or as [[ls [ls' [lX lifted]]]|core].
             { eapply (template_split_value_common_lift_agreement) with (parent := p) (s := ls) (s' := ls');
                 first [exact lifted|exact (sq assigned_left_head)|exact value|exact proof_sort|exact lift_supported|exact lift_earlier|exact wfΣ|exact hInj|exact hNorm|exact hHeads|exact hComparison|exact translated|eassumption]. }
             assert (own_or : (exists s s' Y, p.(request_origin).(origin_type) = tUp s s' Y) \/
               PCUICChainCollapse.lift_core p.(request_origin).(origin_type) = p.(request_origin).(origin_type)).
             { destruct (origin_type (request_origin p)); try (right; reflexivity). left; do 3 eexists; reflexivity. }
             destruct own_or as [[ls [ls' [lY lifted]]]|ownCore].
             { eapply (template_split_value_own_lift_agreement) with (parent := p) (s := ls) (s' := ls');
                 first [exact lifted|exact (sq assigned_right_head)|exact value|exact proof_sort|exact lift_supported|exact lift_earlier|exact wfΣ|exact hInj|exact hNorm|exact hHeads|exact hComparison|exact translated|eassumption]. }
             apply (template_split_value_subjects_agreement wfΣ hInj hHeads hNorm declarations p evidence
               represented value proof_sort probe assigned_left_head assigned_right_head).
             { intros Γ t query smaller T typed.
               exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                 (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                 eq_refl smaller T typed). }
             { intros child residual kind selected smaller. apply (template_split_joint_value child kind).
               exact (earlier (principal_core (partial_comparison (simulation_value child))) residual selected smaller). }
             intro subjects_ready.
             destruct (template_split_sorted_value p) eqn:heads.
             ** unfold template_split_sorted_value in heads. rw value in heads.
                destruct p.(origin_request).(problem_type) eqn:shape; try discriminate heads;
                  destruct p.(request_origin).(origin_type) eqn:own_shape; try discriminate heads.
                apply (template_split_sorted_value_from_types wfΣ hInj hHeads hNorm hComparison
                  p _ _ value shape own_shape).
                apply (template_split_types_dispatch
                  (template_split_value_type_origin p _ _ value shape own_shape) evidence represented).
                --- intros Γ t query smaller T typed.
                    exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                      (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                      eq_refl smaller T typed).
                --- intros child residual selected smaller.
                    exact (earlier (principal_core (partial_comparison (simulation_types child)))
                      residual selected smaller).
                --- intros child residual kind selected smaller.
                    apply (template_split_joint_value child kind).
                    exact (earlier (principal_core (partial_comparison (simulation_value child)))
                      residual selected smaller).
                --- intros Γ Δ x y residual selected smaller.
                    exact (earlier (principal_core (partial_neutral_between Γ Δ x y)) residual selected smaller).
             ** destruct (template_split_value_neutral_frame wfΣ hInj hHeads hNorm hComparison p evidence represented)
                  as [frame|] eqn:framed.
                --- apply (template_split_positive_neutral_value_agreement wfΣ hInj hHeads hNorm hComparison translated
                      p evidence represented value frame).
                    +++ intros Γ t query smaller T typed.
                        exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                          (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                          eq_refl smaller T typed).
                    +++ intros Γ Δ t u residual selected smaller.
                        exact (earlier (principal_core (partial_neutral_between Γ Δ t u)) residual selected smaller).
                --- destruct (template_split_function_view p)
                      as [function_frame|] eqn:functions.
                    +++ apply (template_split_function_frame_agreement wfΣ hInj hHeads hNorm hComparison declarations
                          p evidence represented value proof_sort function_frame).
                        *** intros Γ t query smaller T typed.
                            exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                              (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                              eq_refl smaller T typed).
                        *** intros child residual kind selected smaller.
                            apply (template_split_joint_value child kind).
                            exact (earlier (principal_core (partial_comparison (simulation_value child)))
                              residual selected smaller).
                    +++ destruct (template_split_record_view p)
                          as [record_frame|] eqn:records.
                        { apply (template_split_record_frame_agreement wfΣ hInj hHeads hNorm hComparison translated
                            p record_frame value proof_sort probe evidence represented).
                          - intros Γ t query smaller T typed.
                            exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                              (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                              eq_refl smaller T typed).
                          - intros child residual kind selected smaller.
                            apply (template_split_joint_value child kind).
                            exact (earlier (principal_core (partial_comparison (simulation_value child)))
                              residual selected smaller). }
                        destruct (template_split_residual_subjects_stopped wfΣ hInj hHeads hNorm hComparison translated p
                          (sq assigned_left_head) (sq assigned_right_head) core ownCore functions records subjects_ready)
                          as [subject_left_head subject_right_head].
                        destruct (template_split_constructor_view p) as [constructor_frame|] eqn:constructors.
                        { apply (template_split_constructor_frame_agreement wfΣ hInj hHeads hNorm hComparison translated
                            p value proof_sort constructor_frame evidence represented).
                          - intros Γ t query smaller T typed.
                            exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                              (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                              eq_refl smaller T typed).
                          - intros child residual selected smaller.
                            exact (earlier (principal_core (partial_comparison (simulation_types child)))
                              residual selected smaller).
                          - intros child residual kind selected smaller.
                            apply (template_split_joint_value child kind).
                            exact (earlier (principal_core (partial_comparison (simulation_value child)))
                              residual selected smaller). }
                        destruct (template_split_constructor_mismatch_view wfΣ hInj hHeads hNorm hComparison p)
                          as [constructor_mismatch_frame|] eqn:constructor_mismatch.
                        { apply (template_split_constructor_mismatch_frame_agreement wfΣ hInj hHeads hNorm hComparison translated
                            p evidence represented value proof_sort probe constructor_mismatch_frame).
                          intros Γ t query smaller T typed.
                          exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                            (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                            eq_refl smaller T typed). }
                        destruct (template_split_cofix_view wfΣ hInj hHeads hNorm hComparison p)
                          as [cofix_frame|] eqn:cofixpoints.
                        { apply (template_split_cofix_frame_agreement wfΣ hInj hHeads hNorm hComparison translated
                            p value proof_sort probe cofix_frame evidence represented).
                          - intros Γ t query smaller T typed.
                            exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                              (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                              eq_refl smaller T typed).
                          - intros child residual selected smaller.
                            exact (earlier (principal_core (partial_comparison (simulation_types child)))
                              residual selected smaller).
                          - intros child residual kind selected smaller.
                            apply (template_split_joint_value child kind).
                            exact (earlier (principal_core (partial_comparison (simulation_value child)))
                              residual selected smaller). }
                        destruct (template_split_cofix_spines_view wfΣ hInj hHeads hNorm hComparison p)
                          as [cofix_spines_frame|] eqn:cofix_spines.
                        { apply (template_split_cofix_spines_frame_agreement wfΣ hInj hHeads hNorm hComparison translated
                            p value proof_sort probe cofix_spines_frame evidence represented).
                          - intros Γ t query smaller T typed.
                            exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                              (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                              eq_refl smaller T typed).
                          - intros child residual selected smaller.
                            exact (earlier (principal_core (partial_comparison (simulation_types child)))
                              residual selected smaller).
                          - intros child residual kind selected smaller.
                            apply (template_split_joint_value child kind).
                            exact (earlier (principal_core (partial_comparison (simulation_value child)))
                              residual selected smaller). }
                        destruct (template_split_prim_view wfΣ hInj hHeads hNorm hComparison p)
                          as [prim_frame|] eqn:literals.
                        { apply (template_split_prim_frame_agreement wfΣ hInj hHeads hNorm hComparison translated
                            p value proof_sort probe prim_frame evidence represented).
                          - intros child residual kind selected smaller.
                            apply (template_split_joint_value child kind).
                            exact (earlier (principal_core (partial_comparison (simulation_value child)))
                              residual selected smaller).
                          - intros Γ t query smaller T typed.
                            exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                              (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                              eq_refl smaller T typed). }
                        destruct (template_split_opaque_mismatch_view wfΣ hInj hHeads hNorm hComparison p)
                          as [opaque_frame|] eqn:opaque_mismatch.
                        { apply (template_split_opaque_mismatch_frame_agreement wfΣ hInj hHeads hNorm hComparison translated
                            p value proof_sort probe opaque_frame evidence represented).
                          intros Γ t query smaller T typed.
                          exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                            (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                            eq_refl smaller T typed). }
                        exfalso.
                        exact (template_split_value_classifiers_exhaustive wfΣ hInj hHeads hNorm hComparison
                          p evidence represented value proof_sort (sq assigned_left_head) (sq assigned_right_head) core ownCore
                          subject_left_head subject_right_head heads framed functions records constructors
                          constructor_mismatch cofixpoints cofix_spines opaque_mismatch literals).
       -- pose proof (selected := template_split_neutral_mode_represents p evidence value represented).
          exact (neutral_ready _ _ _ _ selected).
     * apply (template_split_types_dispatch p evidence represented).
       -- intros Γ t query smaller T typed.
          exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
            (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
            eq_refl smaller T typed).
       -- intros child residual selected smaller.
          exact (earlier (principal_core (partial_comparison (simulation_types child)))
            residual selected smaller).
       -- intros child residual kind selected smaller.
          apply (template_split_joint_value child kind).
          exact (earlier (principal_core (partial_comparison (simulation_value child)))
            residual selected smaller).
       -- intros Γ Δ t u residual selected smaller.
          exact (earlier (principal_core (partial_neutral_between Γ Δ t u)) residual selected smaller).
   + destruct task as [Γ t parent|Γ A B s parent|Γ t u A s parent].
     * cbn [template_partial_represents] in represented. subst evidence.
       apply (head_rule).
       intros child lower.
       apply (earlier (principal_core (partial_evaluation child))
         (template_task_forest child, template_task_syntax child) eq_refl).
       unfold template_partial_evidence_lt. cbv beta iota zeta delta [fst snd].
       rw !template_task_forest_size.
       exact lower.
     * cbn [template_partial_represents] in represented. subst evidence.
       destruct parent as [n m left right].
       pose (p := template_partial_guard_origin wfΣ Γ A B s s
         (sq (C.deep_type_has_type Σ _ _ _ _ left))
         (sq (C.deep_type_has_type Σ _ _ _ _ right))).
       assert (selected : template_principal_represents
         (principal_core (partial_comparison (simulation_types p)))
         ([pack_comparison_certificate left; pack_comparison_certificate right], 0)).
       { split; [apply template_partial_guard_represents|reflexivity]. }
       assert (lower : template_partial_evidence_lt
         ([pack_comparison_certificate left; pack_comparison_certificate right], 0)
         (template_task_forest (task_types Γ A B s
           {| type_task_left := left; type_task_right := right |}),
          template_task_syntax (task_types Γ A B s
           {| type_task_left := left; type_task_right := right |}))).
       { right. split; [reflexivity|].
         change (0 < size A + size B). destruct A; cbn [size]; lia. }
       pose proof (ready := earlier _ _ selected lower).
       change (template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p) in ready.
       unfold template_split_type_agreement in ready.
       destruct ready as [answer [graphed agrees]].
       apply template_backend_local_compare.
       enough (same : answer = normal_form_eqb Σ n m) by (subst answer; exact graphed).
       pose proof (verdict := TemplateConversionComparisonRanks.TemplateConversionSingletonProgress.template_type_forms_verdict wfΣ hInj hNorm hComparison
         Γ A B n m s s left right).
       pose proof (hA := C.deep_type_has_type Σ _ _ _ _ left).
       pose proof (hB := C.deep_type_has_type Σ _ _ _ _ right).
       destruct answer, (normal_form_eqb Σ n m) eqn:forms; try reflexivity; exfalso.
       { destruct (proj1 agrees eq_refl) as [chain].
         pose proof (converted := PCUICNormalComparisonInduction.chain_conversion_at_sort
           wfΣ hNorm hInj hComparison chain hA hB (PCUICNormalForms.normal_sort_eqb_refl _ s)).
         pose proof (proj2 verdict (sq converted)). congruence. }
       { destruct (proj1 verdict eq_refl) as [converted].
         pose proof (proj2 agrees (sq (PCUICConversionChain.chain_cons (s; converted)
           (PCUICConversionChain.chain_nil _ _ _)))). discriminate. }
     * exact I.
   + exact (neutral_ready Γ Γ t u represented).
   + exact (neutral_ready Γ Δ t u represented).
Qed.
End Joint.
End TemplateConversionTwoContextsJoint.

(** * [TemplateConversionTwoContextsTotal] *)
From Partial Require Util.
Module TemplateConversionTwoContextsTotal.
Arguments existT {A P}.
(** The direct, unannotated comparison terminates on well-typed inputs and
    agrees with declarative conversion and the certified checker. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaders.TemplateConversionPrincipalOrder TemplateConversionTwoContexts TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsJoint PCUICSafeConversionView PCUICSafeConversionComplete.
Import Util Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Totality.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Instance completed_backend : template_split_backend declarations universes :=
  template_completed_backend declarations universes.
Local Instance completed_source_reader : template_split_source_reader Σ declarations universes
    (template_completed_backend declarations universes) :=
  template_completed_source_reader wfΣ declarations translated universes.
Let completed_view := template_completed_environment_view wfΣ declarations translated.
Let completed_head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body wfΣ hInj hHeads hNorm hComparison translated
  (model := TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.template_split_local_model declarations universes) (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated).

(** Independent binder contexts and assigned types are retained throughout
    the proof. The runtime request contains only their Template erasures. *)
Theorem template_split_value_total (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (origin_forest_supported_value (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent value)
   as [[forest represented]].
 apply (template_split_joint_value wfΣ hInj hHeads hNorm hComparison parent value).
 apply (template_split_joint_induction wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule
   (principal_core (partial_comparison (simulation_value parent)))).
 apply sq. exists (forest,0). split; [exact represented|reflexivity].
Qed.

Theorem isconv_template_split_total {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer,
 isconv_template_split declarations universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
   problem_type := A; problem_sort := s; problem_kind := CompareValue;
   problem_left_typed := left; problem_right_typed := right; problem_type_sorted := sorted |}).
 destruct (template_split_value_total (origin_own_request problem) eq_refl) as [answer [computed agrees]].
 exists answer. split; [|exact agrees].
 apply template_split_graph_value. exact computed.
Qed.

Corollary isconv_template_split_defined {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 defined (isconv_template_split declarations universes (trans_local Γ) (trans A) s (trans t) (trans u)).
Proof.
 destruct (isconv_template_split_total left right sorted) as [answer [[terminates result] agrees]].
 exact terminates.
Qed.
End Totality.
End TemplateConversionTwoContextsTotal.

(** * [TemplateConversionTwoContextsReaderTotal] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses PCUICAlphaAdmissible PCUICAnnotatedSpine PCUICContextSubst PCUICClosedTyp PCUICLiftSubst PCUICSubstitution PCUICCtxInst PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.Template Require AstUtils.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateConversionSimulations PCUICRaiseInterpolation PCUICRaiseLift.
From Stdlib Require ssrbool.
Module TemplateConversionTwoContextsReaderTotal.
Arguments existT {A P}.
(** Initial type and sort inference on established PCUIC sources. Source
    syntax controls inference; the joint theorem supplies type exposure. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICSize PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses PCUICAlphaAdmissible PCUICAnnotatedSpine PCUICContextSubst PCUICClosedTyp PCUICLiftSubst PCUICSubstitution PCUICCases PCUICGlobalEnv PCUICCtxInst PCUICTelescopeWf.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction PCUICNormalComplete PCUICComputationalNormalSound.
Import PCUICArityRaise PCUICNormalSound PCUICRaiseInterpolation.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaders.TemplateConversionPrincipalOrder PartialFixpoint TemplateConversionFoundations.TemplateConversionBlock TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionSimulations.TemplateConversionSyntactic TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress TemplateConversionPartialProofs.TemplateConversionPartialReduction TemplateConversionPartialProofs.TemplateConversionPartialGraph TemplateConversionVerdicts.TemplateConversionLocalModel TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsReader TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel TemplateConversionTwoContextsJoint TemplateConversionTwoContextsTotal.
Import Util Partial PFix.
Import Equations.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Operations.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Local Instance completed_operations_backend : template_split_backend declarations universes :=
  template_completed_backend declarations universes.
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).

Lemma template_split_sort_read Γ A X s
 (read : graph body (split_local (request_infer Γ A)) (Some X))
 (exposed : graph body (split_local (request_whnf Γ X)) (Some (Ast.tSort s))) :
 graph body (split_local (request_sort Γ A)) (Some s).
Proof.
 apply (orec_returns_graph body (split_local (request_sort Γ A))).
 change (exec (TemplatePartial.step declarations universes (request_sort Γ A)) (Some s)).
 cbn [TemplatePartial.step TemplatePartial.whnf_share].
 eapply template_split_import_action_bind; [apply template_split_import_infer; exact read|].
 eapply template_split_import_action_bind; [apply template_split_import_head; exact exposed|constructor].
Qed.

Lemma template_split_apply_type_prefix Γ A B args C
 (nonempty : args <> [])
 (prefix : forall H, graph body (split_local (request_whnf Γ B)) (Some H) ->
   graph body (split_local (request_whnf Γ A)) (Some H))
 (continued : exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf Γ B args) (Some C)) :
 exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf Γ A args) (Some C).
Proof.
 destruct args as [|a args]; [contradiction|]. cbn [TemplatePartial.p_apply_type] in continued |- *.
 destruct (template_split_import_action_bind_inv declarations universes _ _ _ continued)
   as [[failed impossible]|[H [read rest]]]; [discriminate impossible|].
 destruct H; try (apply (orec_returns_ret_inv body) in rest; discriminate rest).
 eapply template_split_import_action_bind.
 - apply template_split_import_head, prefix.
   exact (template_split_import_call_inv declarations universes (request_whnf Γ B) _ read).
 - exact rest.
Qed.

Lemma template_split_apply_telescope tel : forall s T σ args C Γ,
 template_source_telescope tel s T σ args = Some C ->
 exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ)
   (trans (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))) (map trans args)) (Some (trans C)).
Proof.
 induction tel as [|[na [value|] A sa] tel ih]; intros s T σ args C Γ computed;
   destruct args as [|a args].
 all: try solve [cbn [template_source_telescope] in computed; injection computed as <-; constructor].
 - discriminate computed.
 - rw template_telescope_product_cons.
   cbn [mkProd_or_LetIn subst0 subst trans].
   eapply template_split_apply_type_prefix; [discriminate| |].
   + intros H exposed. apply template_split_whnf_step.
     cbn [TemplatePartial.whnf_step]. apply template_split_import_head.
     exact exposed.
   + change (exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ)
       (Ast.subst0 [trans (subst0 σ value)] (trans (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))))
       (map trans (a :: args))) (Some (trans C))).
     rw -(trans_subst (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) [subst0 σ value] 0).
     rw /subst1 -(subst_app_simpl [subst0 σ value] σ 0).
     exact (ih s T (subst0 σ value :: σ) (a :: args) C Γ computed).
 - rw template_telescope_product_cons.
   cbn [mkProd_or_LetIn subst0 subst trans map].
   eapply (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_apply_type_cons declarations universes
     (model := template_backend_local_model declarations universes (backend := completed_operations_backend))).
   + apply (template_generic_whnf_leaf declarations universes
       (model := template_split_local_model declarations universes)); exact I.
   + rw -(trans_subst (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) [a] 0).
     rw /subst1 -(subst_app_simpl [a] σ 0).
     exact (ih s T (a :: σ) args C Γ computed).
Qed.
Lemma template_completed_immediate_inference Γ t A
 (immediate : template_partial_immediate_reader t)
 (computed : template_immediate_type declarations Γ t = Some A) :
 graph body (split_local (request_infer Γ t)) (Some A).
Proof.
 apply (orec_returns_graph body (split_local (request_infer Γ t))).
 change (exec
   (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer Γ t) (Some A)).
 destruct t; cbn [template_partial_immediate_reader] in immediate; try contradiction.
 all: try match type of immediate with ex _ => destruct immediate as [indices indices_ready] end.
 all: cbn [template_immediate_type] in computed.
 all: cbn [TemplatePartial.p_infer_step TemplatePartial.action_bind
   TemplatePartial.lift_option orec_bind].
 all: try (rw indices_ready in computed |- *).
 all: repeat match type of computed with
   | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate computed
   end.
 all: try (rw computed; constructor).
 all: try (injection computed as <-); constructor.
Qed.
End Operations.

(** Source heads whose inference reads the environment. *)
Definition template_split_leaf (t : term) : Prop :=
 match t with
 | tConst _ _ | tInd _ _ _ | tConstruct _ _ _ _ | tCase _ _ _ _ | tPrim _ | tNat _ _ | tStr _ _ _ => True
 | _ => False
 end.

Section Totality.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (environment : template_environment_view Σ declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Context (head_rule : forall Γ t (parent : template_head_task (Σ := Σ) Γ t),
  (forall child, template_task_lt child (task_head Γ t parent) ->
    template_partial_head_call_progress
      (model := template_split_local_model declarations universes) child) ->
  template_partial_head_call_progress
    (model := template_split_local_model declarations universes) (task_head Γ t parent)).
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).
(** The leaves read off the environment, where backends may differ. *)
Context (leaves : forall Γ t T, typing Σ Γ t T -> template_split_leaf t ->
  {X : term & typing Σ Γ t X *
    graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}).

Lemma template_backend_sort_read Γ A X s
 (read : graph body (split_local (request_infer Γ A)) (Some X))
 (exposed : graph body (split_local (request_whnf Γ X)) (Some (Ast.tSort s))) :
 graph body (split_local (request_sort Γ A)) (Some s).
Proof.
 apply (orec_returns_graph body (split_local (request_sort Γ A))). template_split_unfold backend.
 change (exec (TemplatePartial.step declarations universes (request_sort Γ A)) (Some s)).
 cbn [TemplatePartial.step TemplatePartial.whnf_share].
 eapply (template_backend_import_action_bind declarations universes); [apply (template_backend_import_infer declarations universes); exact read|].
 eapply (template_backend_import_action_bind declarations universes); [apply (template_backend_import_head declarations universes); exact exposed|constructor].
Qed.

Theorem template_backend_type_head_total Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
 {H : term & (Σ ⨾ Γ ⊢ A ≡ H : tSort s) * C.whnf Σ Γ H *
   graph body (split_local (request_whnf (trans_local Γ) (trans A))) (Some (trans H))}.
Proof.
 pose (query := template_query_of_typing wfΣ hNorm Γ A s sorted).
 pose (task := {| head_task_end := query.(query_head); head_task_red := template_query_steps query;
   head_task_stop := template_query_head_normal query |}).
 assert (supported : ∥ {evidence & template_principal_represents
   (principal_core (partial_evaluation (task_head Γ A task))) evidence} ∥).
 { apply sq. exists (template_task_forest (task_head Γ A task), template_task_syntax (task_head Γ A task)). reflexivity. }
 pose proof (template_split_joint_induction wfΣ hInj hHeads hNorm hComparison environment head_rule
   (principal_core (partial_evaluation (task_head Γ A task))) supported) as progress.
 exists query.(query_head). split; [split|].
 - exact (template_query_conversion query).
 - exact (template_query_head_normal query).
 - exact (progress _ sorted ltac:(sort_relevant sorted)).
Qed.

(** Any head task of a term of relevant type: the whnf request reaches its endpoint. *)
Theorem template_backend_head_task_total Γ t (task : template_head_task (Σ := Σ) Γ t) A (typed : Σ ⨾ Γ ⊢ t : A)
 (relevant : is_relevant typing Σ Γ A) :
 graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans task.(head_task_end))).
Proof.
 assert (supported : ∥ {evidence & template_principal_represents
   (principal_core (partial_evaluation (task_head Γ t task))) evidence} ∥).
 { apply sq. exists (template_task_forest (task_head Γ t task), template_task_syntax (task_head Γ t task)).
   reflexivity. }
 pose proof (template_split_joint_induction wfΣ hInj hHeads hNorm hComparison environment head_rule
   (principal_core (partial_evaluation (task_head Γ t task))) supported) as progress.
 exact (progress _ typed relevant).
Qed.

(** The same for a value: a term whose type's sort is not [SProp] has a
    weak head normal form certificate, and the whnf request reaches it. *)
Theorem template_backend_value_head_total Γ t A s (typed : Σ ⨾ Γ ⊢ t : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s)
 (relevant : Sort.is_sprop s = false) :
 {H : term & (Σ ⨾ Γ ⊢ t ≡ H : A) * C.whnf Σ Γ H *
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans H))}.
Proof.
 assert (relA : is_relevant typing Σ Γ A) by nonproof_relevant sorted relevant.
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t A s typed sorted) as [nA [n cert]].
 unfold C.deep_normal in cert. depelim cert.
 all: try (cbn in relevant; discriminate relevant).
 match goal with reduced : C.certified_derivation _ (C.nj_red_term _ _ _ _ _) |- _ => depelim reduced end.
 match goal with red : C.certified_derivation _ (C.nj_red _ _ ?w), stop : C.certified_derivation _ (C.nj_whnf _ ?w),
   conv : convSpec0 _ _ _  _ ?w _ |- _ =>
   pose (task := {| head_task_end := w; head_task_red := red; head_task_stop := stop |});
   assert (supported : ∥ {evidence & template_principal_represents
     (principal_core (partial_evaluation (task_head Γ t task))) evidence} ∥);
   [apply sq; exists (template_task_forest (task_head Γ t task), template_task_syntax (task_head Γ t task)); reflexivity|];
   pose proof (template_split_joint_induction wfΣ hInj hHeads hNorm hComparison environment head_rule
     (principal_core (partial_evaluation (task_head Γ t task))) supported) as progress;
   exists w; split; [split|];
   [exact (conversion_retype wfΣ conv typed)|exact stop|exact (progress _ typed relA)]
 end.
Qed.

(** Readers up to elaboration (note 47). Inference reads the erasure of a
    source term, so its answer is the type of some elaboration [t'] of the
    term with the same erasure, and that type raises to every type of the
    source term. *)
Definition template_backend_reader_complete Γ t T : Type :=
 {t' : term & {X : term & (trans t' = trans t) * (Σ ⨾ Γ ⊢ t' : X) * Raise Σ Γ X T *
   graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}}.
Definition template_backend_sort_complete Γ A s : Type :=
 {A' : term & {k : sort & (trans A' = trans A) * (Σ ⨾ Γ ⊢ A' : tSort k) *
   leq_sort (global_ext_constraints Σ) k s *
   graph body (split_local (request_sort (trans_local Γ) (trans A))) (Some k)}}.

(** Elaborations at every type between the inferred and the assigned type
    (plan step 2 (iii)): no eta expansion is needed. *)
Definition template_backend_interpolates Γ t X T : Type :=
 forall P sP, Σ ⨾ Γ ⊢ P : tSort sP -> Raise Σ Γ X P -> Raise Σ Γ P T ->
 {t'' : term & (trans t'' = trans t) * (Σ ⨾ Γ ⊢ t'' : P)}.
Definition template_backend_reader_full Γ t T : Type :=
 {t' : term & {X : term & (trans t' = trans t) * (Σ ⨾ Γ ⊢ t' : X) * Raise Σ Γ X T *
   graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X)) *
   template_backend_interpolates Γ t X T}}.

Lemma template_backend_reader_forget {Γ t T} :
 template_backend_reader_full Γ t T -> template_backend_reader_complete Γ t T.
Proof. intros [t' [X [r _]]]. exact (t'; (X; r)). Qed.

Lemma template_backend_interpolates_chain {Γ t t' X T} : trans t' = trans t ->
 Σ ⨾ Γ ⊢ t' : X -> PCUICConversionChain.Chain Σ Γ X T -> template_backend_interpolates Γ t X T.
Proof.
 intros same inferred ch P sP hP r r'.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX hX].
 exists t'. split; [exact same|].
 exact (PCUICChainCollapse.chain_retype wfΣ
   (interpolate_chain wfΣ hNorm hInj hComparison hX hP r r' ch) inferred).
Qed.

Lemma template_backend_interpolates_sort {Γ t t' X T x} : trans t' = trans t ->
 Σ ⨾ Γ ⊢ t' : X -> PCUICConversionChain.Chain Σ Γ X (tSort x) -> template_backend_interpolates Γ t X T.
Proof.
 intros same inferred ch P sP hP r _.
 destruct (interpolate_sort wfΣ hNorm hInj inferred ch r) as [c h].
 exists (tUp x c t'). split; [exact same|exact h].
Qed.

Lemma template_backend_reader_same {Γ t T X} (typed : Σ ⨾ Γ ⊢ t : T) (inferred : Σ ⨾ Γ ⊢ t : X)
 (read : graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))) :
 template_backend_reader_full Γ t T.
Proof.
 pose proof (PCUICConversionChain.chain_sym
   (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typed inferred)) as ch.
 exists t, X. split; [split; [split; [split; [reflexivity|exact inferred]|]|exact read]|].
 - exact (raise_chain _ _ _ _ ch).
 - exact (template_backend_interpolates_chain eq_refl inferred ch).
Qed.

Lemma template_backend_reader_sort {Γ A s} (typed : Σ ⨾ Γ ⊢ A : tSort s)
 (reader : template_backend_reader_complete Γ A (tSort s)) : template_backend_sort_complete Γ A s.
Proof.
 destruct reader as [A' [X [[[same inferredA] raised] read]]].
 destruct (raise_to_sort wfΣ hNorm hInj (typing_wf_local typed) (typing_wf_sort wfΣ typed) raised)
   as [a [toSort below]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredA) as [sx sortedX].
 destruct (template_backend_type_head_total _ _ _ sortedX) as [H [[converted normal] exposed]].
 destruct (chain_target_sorted_any wfΣ toSort sx sortedX) as [sa hS].
 pose proof (chain := PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym toSort)
   (PCUICConversionChain.chain_cons (sx; converted) (PCUICConversionChain.chain_nil _ _ _))).
 pose proof (agree := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj hS ltac:(apply C.dn_whnf_sort) normal chain).
 depelim agree.
 2: { exfalso. match goal with e : PCUICChainCollapse.lift_core (tSort _) = _ |- _ => discriminate e end. }
 match goal with c : convSpec0 _ _ _  _ _ _ |- _ => rename c into core end.
 cbn [PCUICChainCollapse.lift_core] in core.
 assert (target : {k : sort & (trans H = Ast.tSort k) * convSpec0 typing Σ Γ  (tSort a) (tSort k) (tSort r)}).
 { destruct H; cbn [PCUICChainCollapse.lift_core] in core;
     try solve [destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj normal core) as [k [shape _]]; discriminate shape].
   all: try solve [match type of core with convSpec0 _ _ _  _ (tSort ?k) _ => exists k end; split; [reflexivity|exact core]].
   all: depelim normal.
     all: try (match goal with w : C.certified_derivation _ (C.nj_whne _ (tUp _ _ _)) |- _ => depelim w end).
     all: try (match goal with e : _ = mkApps _ ?l |- _ =>
       exfalso; clear -e; induction l using rev_ind;
       [cbn in e; discriminate e|rw PCUICAstUtils.mkApps_app in e; cbn in e; discriminate e] end).
     all: try first
       [ match type of core with convSpec0 _ _ _  _ (tSort ?k) _ => exists k; split; [reflexivity|exact core] end
       | match goal with w : _ |- _ =>
           destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj (C.dn_whnf_ne _ _ _ w) core) as [kk [shape _]];
           first [discriminate shape|subst; exfalso; exact (PCUICChainCollapse.certified_whne_not_sort w)] end
       | destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj (C.dn_whnf_ind _ _ _ _ _) core) as [kk [shape _]];
         discriminate shape
       ].
   all: try (match goal with e : _ = mkApps _ ?l |- _ =>
       exfalso; clear -e; induction l using rev_ind;
       [cbn in e; discriminate e|rw PCUICAstUtils.mkApps_app in e; cbn in e; discriminate e] end). }
 destruct target as [k [shape core']].
 destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj (C.dn_whnf_sort Σ Γ k) core') as [k' [ek cmp]].
 injection ek as <-.
 exists A', k. split; [split; [split; [exact same|]|]|].
 - eapply type_Conv; [exact (PCUICChainCollapse.chain_retype wfΣ toSort inferredA)
     |exact (conv_typing wfΣ _  _ _ _ core').2|exact core'].
 - transitivity a; [|exact below]. apply eq_leq_sort. symmetry. exact cmp.
 - rw shape in exposed. exact (template_backend_sort_read _ _ _ _ read exposed).
Qed.

Lemma template_backend_reader_product {Γ f na sa sb A B}
 (typed : Σ ⨾ Γ ⊢ f : tProd na sa sb A B)
 (reader : template_backend_reader_full Γ f (tProd na sa sb A B)) :
 {f' : term & {X : term & {na' : aname & {sa' : sort & {sb' : sort & {A' : term & {B' : term &
   (trans f' = trans f) * (Σ ⨾ Γ ⊢ f' : tProd na' sa' sb' A' B') *
   PCUICConversionChain.Chain Σ Γ A A' *
   (forall a, Σ ⨾ Γ ⊢ a : A -> Raise Σ Γ (subst0 [a] B') (subst0 [a] B)) *
   graph body (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans X)) *
   graph body (split_local (request_whnf (trans_local Γ) (trans X)))
     (Some (trans (tProd na' sa' sb' A' B'))) *
   (PCUICConversionChain.Chain Σ Γ X (tProd na' sa' sb' A' B') * Raise Σ Γ X (tProd na sa sb A B) *
    template_backend_interpolates Γ f X (tProd na sa sb A B))}}}}}}}.
Proof.
 destruct reader as [f' [X [[[[same inferred] raised] read] interp]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 destruct (template_backend_type_head_total _ _ _ sortedX) as [H [[converted normal] exposed]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sp sortedP].
 pose proof (sortedH := (conv_typing wfΣ _  _ _ _ converted).2).
 pose proof (toH := PCUICConversionChain.chain_cons (sx; converted) (PCUICConversionChain.chain_nil Σ Γ H)).
 pose proof (rH := raise_chain_left Σ (PCUICConversionChain.chain_sym toH) raised).
 destruct (raise_prod_target wfΣ hNorm hInj sortedH normal rH) as (na' & sa' & sb' & A' & B' & ->).
 destruct (raise_prod_inv wfΣ hNorm hInj sortedH sortedP rH) as [domains codomains].
 exists f', X, na', sa', sb', A', B'.
 split; [split; [split; [split; [split; [split; [exact same|]|exact domains]|exact codomains]|exact read]|exact exposed]|].
 - exact (PCUICChainCollapse.chain_retype wfΣ toH inferred).
 - split; [split; [exact toH|exact raised]|exact interp].
Qed.

Lemma template_backend_reader_inductive {Γ c ind u args md id}
 (declared : declared_inductive Σ ind md id) (projections : id.(ind_projs) <> [])
 (typed : Σ ⨾ Γ ⊢ c : tInd ind u args)
 (reader : template_backend_reader_complete Γ c (tInd ind u args)) :
 {X : term & {v : Instance.t & {bs : list term &
   (Σ ⨾ Γ ⊢ c : tInd ind v bs) *
   graph body (split_local (request_infer (trans_local Γ) (trans c))) (Some (trans X)) *
   graph body (split_local (request_whnf (trans_local Γ) (trans X))) (Some (trans (tInd ind v bs)))}}}.
Proof.
 destruct reader as [c' [X [[[same inferred'] raised] read]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [si sortedI].
 pose proof (toInd := raise_ind_chain wfΣ hNorm hInj sortedI raised).
 pose proof (inferred := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym toInd) typed).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred') as [sx sortedX].
 destruct (template_backend_type_head_total _ _ _ sortedX) as [H [[converted normal] exposed]].
 pose proof (chain := PCUICConversionChain.chain_trans
   (PCUICConversionChain.chain_sym toInd)
   (PCUICConversionChain.chain_cons (sx; converted) (PCUICConversionChain.chain_nil _ _ _))).
 pose proof (agree := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sortedI
   (C.dn_whnf_ind Σ Γ ind u args) normal chain).
 depelim agree.
 2: { exfalso. match goal with e : PCUICChainCollapse.lift_core (tInd _ _ _) = tInd _ _ _ |- _ => cbn in e; injection e as e' _ _; subst end.
      match goal with hv : @eq (option (list Variance.t)) _ (Some _) |- _ => rename hv into hvar end.
      match goal with d0 : declared_inductive _ _ mdecl idecl |- _ => rename d0 into dvar end.
      destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) dvar)) as [e1 e2]. subst.
      exact (projections (ind_movable_no_projs _ _ _ (PCUICChainCollapse.ind_var_movable _ _ _ _ hvar).1)). }
 match goal with c : convSpec0 _ _ _  _ _ _ |- _ => rename c into core end.
 cbn [PCUICChainCollapse.lift_core] in core.
 (* The weak head normal type of [c] is an inductive, possibly under one
    outer lift that [trans] erases. *)
 assert (target : {v : Instance.t & {bs : list term &
   (trans H = trans (tInd ind v bs)) * convSpec0 typing Σ Γ  (tInd ind u args) (tInd ind v bs) (tSort r)}}).
 { destruct H; cbn [PCUICChainCollapse.lift_core] in core.
   all: try (match type of normal with C.whnf _ _ (tUp _ _ _) => depelim normal end).
   all: try (match goal with w : C.whne _ _ (tUp _ _ _) |- _ => depelim w end).
   all: try (match goal with w : C.certified_derivation _ (C.nj_whne _ (tUp _ _ _)) |- _ => depelim w end).
   all: try (match goal with e : _ = mkApps _ ?l |- _ =>
       exfalso; clear -e; induction l using rev_ind;
       [cbn in e; discriminate e|rw PCUICAstUtils.mkApps_app in e; cbn in e; discriminate e] end).
   all: match type of core with convSpec0 _ _ _  _ ?R _ =>
     assert (wR : C.whnf Σ Γ R) by first
       [ assumption | eapply C.dn_whnf_ne; eassumption | apply C.dn_whnf_ind | apply C.dn_whnf_sort ] end.
   all: destruct (type_ctor_inj_ind_left hInj Γ  ind u args _ si r r (C.dn_whnf_ind _ _ _ _ _) wR sortedI
          (conv_typing wfΣ _  _ _ _ core).2 core)
     as [[v [bs [md1 [id1 [shape rest]]]]]|[v1 [bs1 [md1 [id1 [v2 [dvar [hvar _]]]]]]]].
   all: try solve [exfalso;
     destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) dvar)) as [emd eid]; subst md1 id1;
     exact (projections (ind_movable_no_projs _ _ _ (PCUICChainCollapse.ind_var_movable _ _ _ _ hvar).1))].
   all: try discriminate shape.
   all: try (injection shape; intros; subst).
   all: subst.
   all: try (match goal with w : C.certified_derivation _ (C.nj_whne _ (tInd _ _ _)) |- _ =>
       exfalso; depelim w end).
   all: try (match goal with w : C.whne _ _ (tInd _ _ _) |- _ => exfalso; depelim w end).
   all: try (match goal with e : _ = mkApps _ ?l |- _ =>
       exfalso; clear -e; induction l using rev_ind;
       [cbn in e; discriminate e|rw PCUICAstUtils.mkApps_app in e; cbn in e; discriminate e] end).
   all: eexists _, _; split; [reflexivity|exact core]. }
 destruct target as [v [bs [shape core']]].
 exists X, v, bs. split; [split; [|exact read]|rewrite <- shape; exact exposed].
 eapply type_Conv; [exact typed|exact (conv_typing wfΣ _  _ _ _ core').2|exact core'].
Qed.


Lemma template_backend_reader_immediate Γ t T (typed : Σ ⨾ Γ ⊢ t : T)
 (immediate : template_partial_immediate_reader (trans t))
 (shared : template_split_shared_request (split_local (request_infer (trans_local Γ) (trans t))) = true)
 (reader : template_immediate_complete Σ declarations Γ t) : template_backend_reader_full Γ t T.
Proof.
 destruct reader as [X [inferred computed]]. apply (template_backend_reader_same typed inferred).
 exact (template_split_immediate_inference declarations universes _ _ _ immediate shared computed).
Qed.

Lemma template_backend_reader_leaf Γ t T (typed : Σ ⨾ Γ ⊢ t : T) (leaf : template_split_leaf t) :
 template_backend_reader_full Γ t T.
Proof.
 destruct (leaves Γ t T typed leaf) as [X [inferred computed]].
 exact (template_backend_reader_same typed inferred computed).
Qed.

(** Inference recurses only into source subterms. The normalization calls
    needed to expose their inferred types have already been proved total.
    At binders the answer is read on an elaboration whose cached types are
    the inferred ones; at a lift the answer is the type of the lifted term. *)
Theorem template_backend_reader_full_total t : forall Γ T, Σ ⨾ Γ ⊢ t : T -> template_backend_reader_full Γ t T.
Proof.
 revert t. refine (well_founded_induction_type (well_founded_ltof term size) _ _).
 intros t ih Γ T typed. pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|s|s s' A|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|ds k|ds k|prim|P0 sl f| native_ind native_value | ]; try contradiction.
 - exact (template_backend_reader_immediate _ _ _ typed I eq_refl (template_rel_immediate_complete wfΣ declarations typed)).
 - exact (template_backend_reader_immediate _ _ _ typed I eq_refl (template_sort_immediate_complete wfΣ declarations typed)).
 - destruct (PCUICConversionBoundary.inversion_tUp typed) as [lifted [wide below]].
   destruct (ih A ltac:(unfold ltof; cbn; lia) Γ _ lifted) as [A' [X [[[[same inferred] raised] read] _]]].
   pose proof (lift := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _
     (type_Up Σ Γ A s s' lifted wide below) typed).
   exists A', X. split; [split; [split; [split; [exact same|exact inferred]|]|exact read]|].
   2:{ destruct (raise_to_sort wfΣ hNorm hInj (typing_wf_local lifted) (typing_wf_sort wfΣ lifted) raised)
         as [x [chX _]].
       exact (template_backend_interpolates_sort (t := tUp s s' A) ltac:(cbn [trans]; exact same) inferred chX). }
   exact (raise_up wfΣ hNorm hInj (typing_wf_local lifted) (typing_wf_sort wfΣ lifted) wide below lift raised).
 - destruct (inversion_tProd typed) as [judge codomain].
   pose proof (original := type_Prod _ _ _ _ _ _ _ judge codomain).
   destruct judge as [_ [sx [domain [[same relevance]]]]]. cbn in same. subst sx.
   destruct (template_backend_reader_sort domain (template_backend_reader_forget (ih A ltac:(unfold ltof; cbn; lia) Γ _ domain)))
     as [A' [ka [[[sameA typedA] belowA] completeA]]].
   destruct (template_backend_reader_sort codomain (template_backend_reader_forget (ih B ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ codomain)))
     as [B' [kb [[[sameB typedB] belowB] completeB]]].
   pose proof (domains := TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_type_chain wfΣ hInj hHeads hNorm hComparison
     (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement wfΣ hInj hNorm
        A' A Γ Γ _ _ sameA typedA domain) typedA domain).
   assert (relevanceA : isSortRel ka na.(binder_relevance)).
   { rw (leq_relevance_eq belowA). exact relevance. }
   assert (judgeA : lift_typing typing Σ Γ (j_vass_s na A' ka)).
   { split; [exact tt|]. exists ka. split; [exact typedA|now split]. }
   assert (contextA : wf_local Σ (Γ ,, vass na ka A')).
   { constructor; [exact (typing_wf_local typedA)|exact judgeA]. }
   pose proof (move := normal_ctx_move_vass_chain wfΣ (normal_ctx_move_refl (typing_wf_local typedA))
     contextA (typing_wf_local typedB) domains).
   pose proof (typedB' := normal_ctx_move_typing wfΣ move typedB).
   exists (tProd na ka kb A' B'), (tSort (Sort.sort_of_product ka kb)).
   split; [split; [split; [split|]|]|].
   5:{ apply (template_backend_interpolates_sort (t' := tProd na ka kb A' B') (x := Sort.sort_of_product ka kb)).
       - cbn [trans]. now rw sameA sameB.
       - exact (type_Prod _ _ _ _ _ _ _ judgeA typedB').
       - apply PCUICConversionChain.chain_nil. }
   + cbn [trans]. now rw sameA sameB.
   + exact (type_Prod _ _ _ _ _ _ _ judgeA typedB').
   + eapply raise_sort; [apply PCUICConversionChain.chain_nil
       |exact (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ original typed)
       |apply wf_sort_product; [exact (typing_wf_sort wfΣ domain)|exact (typing_wf_sort wfΣ codomain)]
       |exact (leq_sort_product_mon _ _ _ _ _ belowA belowB)].
   + apply (orec_returns_graph body (split_local (request_infer _ _))).
     template_split_unfold backend.
     change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
       TemplatePartial.infer (trans_local Γ) (trans (tProd na sa sb A B))) (Some (trans (tSort (Sort.sort_of_product ka kb))))).
     cbn [trans TemplatePartial.p_infer_step].
     eapply (template_backend_import_action_bind declarations universes); [apply (template_backend_import_sort declarations universes); exact completeA|].
     eapply (template_backend_import_action_bind declarations universes).
     * apply (template_backend_import_sort declarations universes). rw -(trans_local_assumption na sa A Γ). exact completeB.
     * constructor.
 - destruct (inversion_tLambda typed) as [judge [cached typedBody]].
   pose proof (original := type_Lambda _ _ _ _ _ _ _ _ judge cached typedBody).
   destruct (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ typedBody) as [b' [X [[[[same inferred] raised] read] interpB]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
   exists (tLambda na sa sX A X b'), (tProd na sa sX A X).
   split; [split; [split; [split|]|]|].
   5:{ intros P sP hP r r'.
       pose proof (raise_chain_right Σ r' (PCUICConversionChain.chain_sym
         (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ original typed))) as r''.
       destruct (annotated_typing_boundary (wfΣ := wfΣ) original) as [sAB hAB].
       pose proof (type_Prod Σ Γ na A X sa sX judge sortedX) as hAX.
       destruct (interpolate_product wfΣ hNorm hInj hComparison hAX hAB hP r r'')
         as [P1 [sP1 [hP1 [rX1 [rP1 cP]]]]].
       destruct (interpB P1 sP1 hP1 rX1 rP1) as [b'' [sameb hb'']].
       exists (tLambda na sa sP1 A P1 b''). split; [cbn [trans]; now rw sameb|].
       exact (PCUICChainCollapse.chain_retype wfΣ cP (type_Lambda _ _ _ _ _ _ _ _ judge hP1 hb'')). }
   + cbn [trans]. now rw same.
   + exact (type_Lambda _ _ _ _ _ _ _ _ judge sortedX inferred).
   + eapply raise_prod; [apply PCUICConversionChain.chain_nil|apply PCUICConversionChain.chain_nil
       |exact (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ original typed)|exact raised].
   + apply (orec_returns_graph body (split_local (request_infer _ _))).
     template_split_unfold backend.
     change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
       TemplatePartial.infer (trans_local Γ) (trans (tLambda na sa sb A B b))) (Some (trans (tProd na sa sX A X)))).
     cbn [trans TemplatePartial.p_infer_step TemplatePartial.action_map].
     eapply (template_backend_import_action_bind declarations universes).
     * apply (template_backend_import_infer declarations universes). rw -(trans_local_assumption na sa A Γ). exact read.
     * constructor.
 - destruct (inversion_tLetIn typed) as [sortB [judge [cached typedBody]]].
   pose proof (original := type_LetIn _ _ _ _ _ _ _ _ _ judge cached typedBody).
   destruct judge as [value [sx [domain [[same relevance]]]]]. cbn in same. subst sx.
   destruct (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vdef na sa a A) _ typedBody) as [b' [X [[[[same inferred] raised] read] interpB]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
   exists (tLetIn na sa a A b' X), (subst0 [a] X).
   split; [split; [split; [split|]|]|].
   5:{ intros P sP hP r r'.
       pose proof (raise_chain_right Σ r' (PCUICConversionChain.chain_sym
         (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ original typed))) as r''.
       destruct (annotated_typing_boundary (wfΣ := wfΣ) typedBody) as [sB hB].
       destruct (raise_interpolate wfΣ hNorm hInj hComparison (Γ' := [vdef na sa a A]) (Δ := []) (s := [a])
         (PCUICSubslet.subslet_def_tip (na := na) (sT := sa) value) sortedX hB hP raised r r'')
         as [Pb [sPb [hPb [rXPb [rPbB cPb]]]]].
       destruct (interpB Pb sPb hPb rXPb rPbB) as [b'' [sameb hb'']].
       exists (tLetIn na sa a A b'' Pb). split; [cbn [trans]; now rw sameb|].
       assert (judge : lift_typing typing Σ Γ
         (Judge (Some a) A (Some sa) (Some na.(binder_relevance)))).
       { split; [exact value|]. exists sa. split; [exact domain|now split]. }
       exact (PCUICChainCollapse.chain_retype wfΣ cPb (type_LetIn _ _ _ _ _ _ _ _ _ judge hPb hb'')). }
   + cbn [trans]. now rw same.
   + assert (judge : lift_typing typing Σ Γ
       (Judge (Some a) A (Some sa) (Some na.(binder_relevance)))).
     { split; [exact value|]. exists sa. split; [exact domain|now split]. }
     exact (type_LetIn _ _ _ _ _ _ _ _ _ judge sortedX inferred).
   + eapply raise_chain_right; [|exact (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ original typed)].
     exact (raise_substitution wfΣ (Δ := []) (PCUICSubslet.subslet_def_tip (na := na) (sT := sa) value) raised).
   + apply (orec_returns_graph body (split_local (request_infer _ _))).
     template_split_unfold backend.
     change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
       TemplatePartial.infer (trans_local Γ) (trans (tLetIn na sa a A b B))) (Some (trans (subst0 [a] X)))).
     cbn [trans TemplatePartial.p_infer_step TemplatePartial.action_map].
     eapply (template_backend_import_action_bind declarations universes).
     * apply (template_backend_import_infer declarations universes). rw -(trans_local_definition na sa a A Γ). exact read.
     * rw trans_subst. constructor.
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   pose proof (original := type_App _ _ _ _ _ _ _ _ _ domain codomain function argument).
   destruct (template_backend_reader_product function (ih f ltac:(unfold ltof; cbn; lia) Γ _ function))
     as [f' [X [na' [sa' [sb' [A' [B' [[[[[[same newFunction] domains] codomains] read] exposed] [[chX raisedF] interpF]]]]]]]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) newFunction) as [sp sortedP].
   destruct (inversion_tProd sortedP) as [judge' codomain'].
   exists (tApp na' sa' sb' A' B' f' a), (subst0 [a] B').
   split; [split; [split; [split|]|]|].
   5:{ intros P sP hP r r'.
       pose proof (raise_chain_right Σ r' (PCUICConversionChain.chain_sym
         (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ original typed))) as r''.
       pose proof (raise_chain_left Σ (PCUICConversionChain.chain_sym chX) raisedF) as rP.
       destruct (annotated_typing_boundary (wfΣ := wfΣ) function) as [sAB hAB].
       pose proof (typing_wf_local codomain') as wA'.
       pose proof (typing_wf_local (snd (inversion_tProd hAB))) as wA.
       destruct (raise_prod_codomain wfΣ hNorm hInj sortedP hAB wA' rP) as [_ rB].
       pose proof (normal_ctx_transport_vass_chain (na' := na) (s' := sa) wfΣ wA'
         (PCUICConversionChain.chain_sym domains)) as tr.
       pose proof (fst (snd tr) [] _ _ (snd (inversion_tProd hAB))) as hB.
       pose proof (PCUICChainCollapse.chain_retype wfΣ domains argument) as argument'.
       destruct (raise_interpolate wfΣ hNorm hInj hComparison (Γ' := [vass na' sa' A']) (Δ := []) (s := [a])
         (PCUICSubslet.subslet_ass_tip argument') codomain' hB hP rB r r'')
         as [Pb [sPb [hPb [rB'Pb [rPbB cPb]]]]].
       pose proof (type_Prod Σ Γ na' A' Pb sa' sPb judge' hPb) as hPf.
       pose proof (raise_prod _ _ _ _ na' sa' sb' A' B' na' sa' sPb A' Pb chX
         (PCUICConversionChain.chain_nil _ _ _) (PCUICConversionChain.chain_nil _ _ _) rB'Pb) as rXPf.
       pose proof (raise_prod _ _ _ _ na' sa' sPb A' Pb na sa sb A B
         (PCUICConversionChain.chain_nil _ _ _) domains (PCUICConversionChain.chain_nil _ _ _)
         (PCUICRaiseJoin.raise_move_vass wfΣ wA domains rPbB)) as rPfT.
       destruct (interpF _ _ hPf rXPf rPfT) as [f'' [samef hf'']].
       exists (tApp na' sa' sPb A' Pb f'' a). split; [cbn [trans]; now rw samef|].
       exact (PCUICChainCollapse.chain_retype wfΣ cPb
         (type_App _ _ _ _ _ _ _ _ _ judge' hPb hf'' argument')). }
   + cbn [trans]. now rw same.
   + exact (type_App _ _ _ _ _ _ _ _ _ judge' codomain' newFunction
       (PCUICChainCollapse.chain_retype wfΣ domains argument)).
   + eapply raise_chain_right; [exact (codomains a argument)|].
     exact (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ original typed).
   + cbn [trans]. rw trans_subst. exact (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_infer_mkApp declarations universes
     (model := template_backend_local_model declarations universes (backend := backend))
     _ _ _ _ _ _ _ read exposed).
 - exact (template_backend_reader_leaf _ _ _ typed I).
 - exact (template_backend_reader_leaf _ _ _ typed I).
 - exact (template_backend_reader_leaf _ _ _ typed I).
 - exact (template_backend_reader_leaf _ _ _ typed I).
 - destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   assert (projections : id.(ind_projs) <> []).
   { intro none. pose proof (proj1 (proj2 declared)) as nth. rw none in nth. destruct (proj_arg _); discriminate nth. }
   destruct (template_backend_reader_inductive (proj1 (proj1 declared)) projections scrutinee (template_backend_reader_forget (ih c ltac:(unfold ltof; cbn; lia) Γ _ scrutinee)))
     as [X [v [args [[newScrutinee read] exposed]]]].
   destruct (template_projection_retyping wfΣ hInj hNorm typed declared newScrutinee) as [count inferred].
   apply (template_backend_reader_same typed inferred).
   exact (TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress.template_generic_infer_projection environment universes
     (model := template_backend_local_model _ universes (backend := backend))
     _ _ _ _ _ _ _ _ _ _ _ _ _ declared count read exposed).
 - exact (template_backend_reader_immediate _ _ _ typed I eq_refl (template_fix_immediate_complete wfΣ declarations typed)).
 - exact (template_backend_reader_immediate _ _ _ typed I eq_refl (template_cofix_immediate_complete wfΣ declarations typed)).
 - exact (template_backend_reader_leaf _ _ _ typed I).
 - destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
     as (na & sA & sB & A & B & s & sT & sU & -> & hf & hT & hc & wide & below & hU).
   destruct (ih f ltac:(unfold ltof; cbn; lia) Γ _ hf) as [f' [X [[[[same inferred] raised] read] _]]].
   pose proof (lift := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _
     (type_UpA Σ Γ na sA sB A B s sl sT sU f hf hT hc (PCUICTyping.typing_tUpA_relevant typed) wide below hU) typed).
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX hX].
   exists f', X. split; [split; [split; [split; [exact same|exact inferred]|]|exact read]|].
   2:{ intros P sP hP r _.
       destruct (PCUICRaiseLift.raise_lift wfΣ hNorm hInj hComparison inferred hP r)
         as [t'' [h [->|[Q [b ->]]]]].
       - exists f'. split; [exact same|exact h].
       - exists (up_at Q b f'). split; [|exact h].
         rw TemplateConversionSimulations.TemplateConversionReduction.trans_up_at. exact same. }
   exact (raise_chain_right Σ
     (PCUICRaiseLift.raise_arity_up wfΣ hNorm hInj _ _ _ _ _ _ _ hX hT hc wide below raised) lift).
 - exact (template_backend_reader_leaf _ _ _ typed I).
 - exact (template_backend_reader_leaf _ _ _ typed I).
Qed.

Theorem template_backend_reader_total t Γ T (typed : Σ ⨾ Γ ⊢ t : T) : template_backend_reader_complete Γ t T.
Proof. exact (template_backend_reader_forget (template_backend_reader_full_total t Γ T typed)). Qed.

Theorem template_backend_sort_total {Γ A s} (typed : Σ ⨾ Γ ⊢ A : tSort s) :
 template_backend_sort_complete Γ A s.
Proof. exact (template_backend_reader_sort typed (template_backend_reader_total _ _ _ typed)). Qed.
End Totality.

Section Completed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Instance completed_backend : template_split_backend declarations universes :=
  template_completed_backend declarations universes.
Local Instance completed_source_reader : template_split_source_reader Σ declarations universes
    (template_completed_backend declarations universes) :=
  template_completed_source_reader wfΣ declarations translated universes.
Let completed_view := template_completed_environment_view wfΣ declarations translated.
Let completed_head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body wfΣ hInj hHeads hNorm hComparison translated
  (model := TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.template_split_local_model declarations universes) (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).
Definition template_split_leaf_reader Γ t : Type :=
 {X : term & (Σ ⨾ Γ ⊢ t : X) *
   graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}.

Lemma template_split_immediate_leaf Γ t (reader : template_immediate_complete Σ declarations Γ t)
 (immediate : template_partial_immediate_reader (trans t)) : template_split_leaf_reader Γ t.
Proof.
 destruct reader as [X [inferred computed]]. exists X. split; [exact inferred|].
 exact (template_completed_immediate_inference declarations universes _ _ _ immediate computed).
Qed.

Lemma template_split_prim_reader_total Γ p A
 (typed : Σ ⨾ Γ ⊢ tPrim p : A) : template_split_leaf_reader Γ (tPrim p).
Proof.
 destruct (inversion_tPrim typed) as (c & cd & wfΓ & hc & hd & hinv & hyps).
 exists (prim_type p c). split; [exact (type_Prim _ _ _ _ _ wfΓ hc hd hinv hyps)|].
 apply (orec_returns_graph body (split_local (request_infer _ _))).
 change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
   TemplatePartial.infer (trans_local Γ) (trans (tPrim p))) (Some (trans (prim_type p c)))).
 unfold primitive_constant in hc.
 destruct p as [tag m]; destruct m as [i|fl|st|a]; cbn in hc.
 - change (trans (tPrim (primInt; primIntModel i))) with (Ast.tInt i).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn [trans option_map]. constructor.
 - change (trans (tPrim (primFloat; primFloatModel fl))) with (Ast.tFloat fl).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn [trans option_map]. constructor.
 - change (trans (tPrim (primString; primStringModel st))) with (Ast.tString st).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn [trans option_map]. constructor.
 - change (trans (tPrim (primArray; primArrayModel a)))
     with (Ast.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type))).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn zeta. cbn [trans option_map]. constructor.
Qed.

Lemma template_split_inductive_reader_total Γ ind inst args A
 (typed : Σ ⨾ Γ ⊢ tInd ind inst args : A) : template_split_leaf_reader Γ (tInd ind inst args).
Proof.
 destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared consistent) as [telescopeWf sortWf].
 pose proof (bodySorted := type_Sort Σ (Γ ,,, ind_telescope md id inst)
   (subst_instance inst id.(ind_sort)) telescopeWf sortWf).
 pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
 destruct (template_source_telescope_typed wfΣ Γ _ _ _ args instances aritySorted)
   as [X [types computed]].
 change (convSpec0 typing Σ Γ  X (tSort (subst_instance inst id.(ind_sort)))
   (tSort (Sort.super (subst_instance inst id.(ind_sort))))) in types.
 assert (original : typing Σ Γ (tInd ind inst args) (tSort (subst_instance inst id.(ind_sort)))).
 { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
 exists X. split.
 - eapply type_Conv; [exact original|exact (conv_typing wfΣ _  _ _ _ types).1|now apply conv_Sym].
 - cbn [trans]. eapply (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_infer_mkApps declarations universes
     (model := template_backend_local_model declarations universes (backend := completed_backend))).
   + apply (template_completed_immediate_inference declarations universes (trans_local Γ)
       (trans (tInd ind inst [])) _ I).
     exact (template_immediate_bare_inductive wfΣ translated Γ ind inst md id declared).
   + rw (template_inductive_arity wfΣ declared).
     pose proof (applied := template_split_apply_telescope declarations universes
       (List.rev (ind_telescope md id inst)) _ _ [] args X Γ computed).
     now rw rev_involutive subst_empty in applied.
Qed.

Lemma template_split_constructor_reader_total Γ ind k inst args A
 (typed : Σ ⨾ Γ ⊢ tConstruct ind k inst args : A) : template_split_leaf_reader Γ (tConstruct ind k inst args).
Proof.
 destruct (inversion_tConstruct typed) as [md [id [cd [context [declared [consistent instances]]]]]].
 pose proof (bodySorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared consistent).
 pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
 destruct (template_source_telescope_typed wfΣ Γ _ _ _ args instances aritySorted)
   as [X [types computed]].
 rw (cstr_concl_subst consistent (ctx_inst_context_subst instances)) in types.
 assert (original : typing Σ Γ (tConstruct ind k inst args) (cstr_node_type ind md cd inst args)).
 { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
 exists X. split.
 - eapply type_Conv; [exact original|exact (conv_typing wfΣ _  _ _ _ types).1|now apply conv_Sym].
 - cbn [trans]. eapply (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_infer_mkApps declarations universes
     (model := template_backend_local_model declarations universes (backend := completed_backend))).
   + apply (template_completed_immediate_inference declarations universes (trans_local Γ)
       (trans (tConstruct ind k inst [])) _ I).
     exact (template_immediate_constructor_type wfΣ translated Γ ind k inst md id cd declared consistent).
   + rw (template_constructor_arity wfΣ declared).
     pose proof (applied := template_split_apply_telescope declarations universes
       (List.rev (cstr_telescope ind md cd inst)) _ _ [] args X Γ computed).
     now rw rev_involutive subst_empty in applied.
Qed.

Lemma template_split_completed_leaves Γ t T (typed : Σ ⨾ Γ ⊢ t : T) (leaf : template_split_leaf t) :
 template_split_leaf_reader Γ t.
Proof.
 destruct t; try contradiction.
 - exact (template_split_immediate_leaf _ _ (template_constant_immediate_complete wfΣ translated typed) I).
 - exact (template_split_inductive_reader_total _ _ _ _ _ typed).
 - exact (template_split_constructor_reader_total _ _ _ _ _ _ typed).
 - exact (template_split_immediate_leaf _ _ (template_case_immediate_complete wfΣ translated typed) ltac:(eexists; reflexivity)).
 - exact (template_split_prim_reader_total _ _ _ typed).
 - destruct (TemplateAnnotationSearch.principal_type_complete wfΣ typed) as [X [computed inferred]].
   cbn [TemplateAnnotationSearch.principal_type] in computed. injection computed as <-.
   exists (tInd ind [] []). split;[exact inferred|].
   apply (orec_returns_graph body (split_local (request_infer _ _))).
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (Ast.tNat ind value))
     (Some (Ast.tInd ind []))).
   cbn [TemplatePartial.p_infer_step].
   rw (TemplateNatLiteralInference.template_nat_literal_type_complete Σ declarations Γ ind value T translated typed).
   constructor.
 - (* a string literal is inferred at String *)
   destruct (TemplateAnnotationSearch.principal_type_complete wfΣ typed) as [X [computed inferred]].
   cbn [TemplateAnnotationSearch.principal_type] in computed. injection computed as <-.
   eexists. split;[exact inferred|].
   apply (orec_returns_graph body (split_local (request_infer _ _))).
   constructor.

Qed.

Definition template_split_reader_complete Γ t T : Type :=
 template_backend_reader_complete (Σ := Σ) (declarations := declarations) (backend := completed_backend) Γ t T.
Definition template_split_sort_complete Γ A s : Type :=
 template_backend_sort_complete (Σ := Σ) (declarations := declarations) (backend := completed_backend) Γ A s.
Definition template_split_reader_full Γ t T : Type :=
 template_backend_reader_full (Σ := Σ) (declarations := declarations) (backend := completed_backend) Γ t T.

Theorem template_split_type_head_total Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
 {H : term & (Σ ⨾ Γ ⊢ A ≡ H : tSort s) * C.whnf Σ Γ H *
   graph body (split_local (request_whnf (trans_local Γ) (trans A))) (Some (trans H))}.
Proof. exact (template_backend_type_head_total wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule Γ A s sorted). Qed.

Theorem template_split_head_task_total Γ t (task : template_head_task (Σ := Σ) Γ t) A (typed : Σ ⨾ Γ ⊢ t : A)
 (relevant : is_relevant typing Σ Γ A) :
 graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans task.(head_task_end))).
Proof. exact (template_backend_head_task_total wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule Γ t task A typed relevant). Qed.

Theorem template_split_value_head_total Γ t A s (typed : Σ ⨾ Γ ⊢ t : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s)
 (relevant : Sort.is_sprop s = false) :
 {H : term & (Σ ⨾ Γ ⊢ t ≡ H : A) * C.whnf Σ Γ H *
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans H))}.
Proof. exact (template_backend_value_head_total wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule Γ t A s typed sorted relevant). Qed.

Theorem template_split_reader_full_total t Γ T (typed : Σ ⨾ Γ ⊢ t : T) : template_split_reader_full Γ t T.
Proof. exact (template_backend_reader_full_total wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule template_split_completed_leaves t Γ T typed). Qed.

Theorem template_split_reader_total t Γ T (typed : Σ ⨾ Γ ⊢ t : T) : template_split_reader_complete Γ t T.
Proof. exact (template_backend_reader_total wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule template_split_completed_leaves t Γ T typed). Qed.

Theorem template_split_sort_total {Γ A s} (typed : Σ ⨾ Γ ⊢ A : tSort s) :
 template_split_sort_complete Γ A s.
Proof. exact (template_backend_sort_total wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule template_split_completed_leaves typed). Qed.
End Completed.
End TemplateConversionTwoContextsReaderTotal.


Export TemplateConversionTwoContextsValueCoverage TemplateConversionTwoContextsJoint TemplateConversionTwoContextsTotal TemplateConversionTwoContextsReaderTotal.
