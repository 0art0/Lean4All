(* Distributed under the terms of the MIT license. *)
(** Exhaustiveness of value dispatch at exposed, well-typed heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
 PCUICGlobalEnv PCUICCases PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialOrder TemplateConversionTypeOrigins TemplateConversionNeutralProgress TemplateConversionTwoContexts
 TemplateConversionTwoContextsFunctionAgreement TemplateConversionTwoContextsRecords
 TemplateConversionTwoContextsConstructors TemplateConversionTwoContextsMixedTypes
 TemplateConversionTwoContextsNeutralValues TemplateConversionTwoContextsValueReduction
 TemplateConversionTwoContextsEtaCoverage TemplateConversionTwoContextsConstructorMismatch
 TemplateConversionTwoContextsCofixAgreement TemplateConversionTwoContextsCofixSpines
 TemplateConversionTwoContextsOpaqueValues TemplateConversionTwoContextsAppliedMismatch
 TemplateSyntaxEquality TemplateConversionTwoContextsNeutralMismatch PCUICSafeConversionComplete PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.


Definition template_split_sorted_value {cf : checker_flags} {Σ : global_env_ext}
 (p : origin_view_problem (Σ := Σ)) : bool :=
 match p.(origin_request).(problem_kind), p.(origin_request).(problem_type), p.(request_origin).(origin_type) with
 | CompareValue, tSort _, tSort _ => true | _, _, _ => false end.

Section Coverage.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).
Local Abbreviation guards := (complete_view_attempt
 (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison))).

Lemma template_split_complete_positive Γ A s (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (positive : ∥ declarative_positive_type Σ Γ A ∥) :
 decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards sorted <> None.
Proof.
 destruct positive as [positive].
 eapply decide_positive_type_using_total; [|exact positive].
 unfold neutral_guard_queries_total. intros. discriminate.
Qed.

Lemma template_split_complete_opaque Γ t T (typed : ∥ typing Σ Γ t T ∥)
 (opaque : ∥ declarative_opaque_head Σ Γ t ∥) :
 guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards t typed <> None.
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
 template_split_value_neutral_frame wfΣ hInj hNorm hComparison parent evidence represented <> None.
Proof.
 unfold template_split_value_neutral_frame.
 eapply try_origin_neutral_frame_total.
 - refine {| origin_frame_nonproof := nonproof; origin_frame_positive := fun _ => positive;
     origin_frame_own_positive := fun _ => ownPositive; origin_frame_left := left;
     origin_frame_own_right := right; origin_frame_common_right := fun _ => _ |}.
   exact (origin_neutral_common (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent nonproof ownPositive right).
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
 (sorts : template_split_sorted_value parent = false)
 (functions : template_split_function_view parent = None)
 (records : template_split_record_view parent = None) :
 ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥ /\
 ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥ /\
 (forall s, parent.(origin_request).(problem_type) <> tSort s) /\
 (forall s, parent.(request_origin).(origin_type) <> tSort s).
Proof.
 pose proof (origin_type_head_agreement (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent typeL typeR) as agreement.
 assert (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥ /\
   (forall s, parent.(origin_request).(problem_type) <> tSort s)).
 { pose proof (typed_type_head_certificate (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) _ _ _
     parent.(origin_request).(problem_type_sorted) typeL) as [[n cert]].
   destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts]].
   cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
     problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
     origin_right_typed origin_type_sorted origin_contexts] in *. subst kind.
   unfold C.deep_type_whnf in cert. depelim cert.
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
       destruct (deep_ind_agreement_left agreement) as [inst' [args' [md' [id' [shape rest]]]]]. subst R.
       destruct (eta_record_inv record) as [cd [ctors [indices fields]]].
       assert (declared : declared_constructor Σ (i,0) mdecl idecl cd).
       { split; [exact d|]. cbn. now rw ctors. }
       lazymatch type of records with template_split_record_view ?p = None =>
         exact (template_split_record_view_present wfΣ p i u0 args inst' args' mdecl idecl cd
           eq_refl eq_refl declared record records) end.
     + split; [|intros targetSort impossible; discriminate impossible]. apply sq. eapply dpt_ind; [exact d|exact record|].
       apply relevance_of_nonproof.
       pose proof (PCUICNormalComplete.compare_sort_is_prop (Σ := Σ) Conv _ _
         (proj1 (normal_sort_eqb_spec Σ _ _) e)) as relevance.
       rw -relevance. exact nonproof.
   - split.
     + apply sq. eapply dpt_neutral; [eassumption|eassumption|apply relevance_of_nonproof; exact nonproof].
     + intros targetSort shape. subst A. eapply deep_whne_not_sort; eassumption. }
 destruct positive as [positive notSort]. split; [exact positive|]. split.
 - exact (origin_positive_own (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent nonproof agreement positive).
 - split; [exact notSort|]. intros s shape. destruct agreement as [agreement]. rw shape in agreement.
   depelim agreement.
   + eapply notSort. exact H.
   + eapply deep_whne_not_sort; eassumption.
Qed.

(** Logical certificates classify heads only; recursive calls continue to
    descend through the certificates retained by the original request. *)
Lemma template_split_positive_source Γ t A s
 (typed : ∥ typing Σ Γ t A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (nonproof : Sort.is_sprop s = false)
 (positive : ∥ declarative_positive_type Σ Γ A ∥)
 (notSort : forall S, A <> tSort S)
 (stopped : ∥ C.whnf Σ Γ t ∥) :
 (exists i k inst args v params md id cd,
   t = tConstruct i k inst args /\ A = tInd i v params /\
   declared_constructor Σ (i,k) md id cd /\ eta_record id = false) \/
 (exists ds idx args, t = mkApps (tCoFix ds idx) args) \/ ∥ C.whne Σ Γ t ∥.
Proof.
 destruct (positive_type_head (sq wfΣ) positive) as [typeHead [nonfunction nonrecord]].
 pose proof (typed_stable_normal (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   Γ t A s typed sorted nonproof typeHead stopped) as [[n [nA normal]]].
 unfold C.deep_normal_whnf in normal. depelim normal.
 - exfalso. apply (notSort S). reflexivity.
 - exfalso. apply (notSort S). reflexivity.
 - contradiction.
 - exfalso. apply (notSort S). reflexivity.
 - left. do 9 eexists. split; [reflexivity|]. split; [reflexivity|]. split; eassumption.
 - exfalso. specialize (nonrecord ind u params mdecl idecl eq_refl (proj1 d)). congruence.
 - right; left. do 3 eexists. reflexivity.
 - right; right. apply sq. exact (PCUICNormalComplete.normal_derivation_neutral_whne wfΣ normal2).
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
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts]].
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
 template_split_opaque_mismatch_view wfΣ hInj hNorm hComparison parent <> None.
Proof.
 unfold template_split_opaque_mismatch_view.
 eapply boolean_check_progress; [exact mismatch|intro different].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards parent.(origin_request).(problem_type_sorted)) eqn:leftPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards parent.(request_origin).(origin_type_sorted)) eqn:rightPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards _ parent.(origin_request).(problem_left_typed)) eqn:leftOpaque.
 2: { exfalso. exact (template_split_complete_opaque _ _ _ _ opaque leftOpaque). }
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards _ parent.(request_origin).(origin_right_typed)) eqn:rightOpaque.
 2: { exfalso. exact (template_split_complete_opaque _ _ _ _ ownOpaque rightOpaque). }
 discriminate.
Qed.

Lemma template_split_cofix_present (parent : origin_view_problem (Σ := Σ)) ds es idx idx'
 (shape : parent.(origin_request).(problem_left) = tCoFix ds idx)
 (rightShape : parent.(origin_request).(problem_right) = tCoFix es idx')
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥) :
 template_split_cofix_view wfΣ hInj hNorm hComparison parent <> None.
Proof.
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts]].
 cbn in shape, rightShape. subst t u.
 unfold template_split_cofix_view. cbn [origin_request request_origin problem_left problem_right problem_type_sorted origin_type_sorted].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards hs) eqn:leftPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards ownSort) eqn:rightPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 rw leftPositive rightPositive. discriminate.
Qed.

Lemma template_split_cofix_spines_present (parent : origin_view_problem (Σ := Σ)) ds es idx idx' a args b bs
 (shape : parent.(origin_request).(problem_left) = mkApps (tCoFix ds idx) (a :: args))
 (rightShape : parent.(origin_request).(problem_right) = mkApps (tCoFix es idx') (b :: bs))
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥) :
 template_split_cofix_spines_view wfΣ hInj hNorm hComparison parent <> None.
Proof.
 unfold template_split_cofix_spines_view.
 eapply (pair_check_progress _ _ (tCoFix ds idx) (a :: args)).
 { rw shape. apply decompose_app_mkApps. reflexivity. }
 intro leftShape.
 eapply (pair_check_progress _ _ (tCoFix es idx') (b :: bs)).
 { rw rightShape. apply decompose_app_mkApps. reflexivity. }
 intro rightSpine.
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards parent.(origin_request).(problem_type_sorted)) eqn:leftPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards parent.(request_origin).(origin_type_sorted)) eqn:rightPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 discriminate.
Qed.


Lemma template_split_constructor_left_mismatch_present (parent : origin_view_problem (Σ := Σ)) i k inst args
 (shape : parent.(origin_request).(problem_left) = tConstruct i k inst args)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (ownOpaque : ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥) :
 template_split_constructor_mismatch_view wfΣ hInj hNorm hComparison parent <> None.
Proof.
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts]].
 cbn in shape. subst t.
 unfold template_split_constructor_mismatch_view.
 cbn [origin_request request_origin problem_left problem_right problem_type_sorted origin_type_sorted problem_left_typed origin_right_typed].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards hs) eqn:leftPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards ownSort) eqn:rightPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards _ own) eqn:rightOpaque.
 2: { exfalso. exact (template_split_complete_opaque _ _ _ _ ownOpaque rightOpaque). }
 rw leftPositive rightPositive rightOpaque. discriminate.
Qed.

Lemma template_split_constructor_right_mismatch_present (parent : origin_view_problem (Σ := Σ)) i k inst args
 (shape : parent.(origin_request).(problem_right) = tConstruct i k inst args)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (opaque : ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥) :
 template_split_constructor_mismatch_view wfΣ hInj hNorm hComparison parent <> None.
Proof.
 pose proof (template_split_opaque_source_tag _ _ opaque) as tags.
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts]].
 cbn in shape, tags. subst u.
 unfold template_split_constructor_mismatch_view.
 cbn [origin_request request_origin problem_left problem_right problem_type_sorted origin_type_sorted problem_left_typed origin_right_typed].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards hs) eqn:leftPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ positive leftPositive). }
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards ownSort) eqn:rightPositive.
 2: { exfalso. exact (template_split_complete_positive _ _ _ _ ownPositive rightPositive). }
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards _ ht) eqn:leftOpaque.
 2: { exfalso. exact (template_split_complete_opaque _ _ _ _ opaque leftOpaque). }
 rw leftPositive rightPositive leftOpaque.
 destruct t; try discriminate; destruct tags; discriminate.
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

Section Exhaustive.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Theorem template_split_value_classifiers_exhaustive (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (typeL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (typeR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (sourceL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (sourceR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (sorts : template_split_sorted_value parent = false)
 (neutrals : template_split_value_neutral_frame wfΣ hInj hNorm hComparison parent evidence represented = None)
 (functions : template_split_function_view parent = None)
 (records : template_split_record_view parent = None)
 (constructors : template_split_constructor_view parent = None)
 (constructorMismatch : template_split_constructor_mismatch_view wfΣ hInj hNorm hComparison parent = None)
 (noCofix : template_split_cofix_view wfΣ hInj hNorm hComparison parent = None)
 (cofixSpines : template_split_cofix_spines_view wfΣ hInj hNorm hComparison parent = None)
 (opaqueMismatch : template_split_opaque_mismatch_view wfΣ hInj hNorm hComparison parent = None) : False.
Proof.
 destruct (template_split_residual_positive wfΣ hInj hNorm hComparison parent value nonproof typeL typeR sorts functions records)
   as [positive [ownPositive [notSort ownNotSort]]].
 assert (ownNonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 pose proof (template_split_positive_source wfΣ hInj hNorm hComparison _ _ _ _
   parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_type_sorted)
   nonproof positive notSort sourceL) as left.
 pose proof (template_split_positive_source wfΣ hInj hNorm hComparison _ _ _ _
   parent.(request_origin).(origin_right_typed) parent.(request_origin).(origin_type_sorted)
   ownNonproof ownPositive ownNotSort sourceR) as right.
 destruct left as [[i [k [inst [args [v [params [md [id [cd [shape [typeShape [declared nonrecord]]]]]]]]]]]]
   |[[ds [idx [xs shape]]]|leftNeutral]];
 destruct right as [[j [l [inst' [args' [v' [params' [md' [id' [cd' [rightShape [ownShape [declared' nonrecord']]]]]]]]]]]]
   |[[es [idx' [ys rightShape]]]|rightNeutral]].
 - pose proof (origin_type_head_agreement (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent typeL typeR) as [agreement].
   rw typeShape ownShape in agreement.
   destruct (deep_ind_agreement_left agreement) as [ownInst [ownParams [md0 [id0 [same rest]]]]].
   injection same as family. subst j.
   destruct (declared_inductive_inj
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 declared))
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 declared'))) as [sameMD sameID]. subst md' id'.
   exact (template_split_constructor_present wfΣ parent
     i k l inst args inst' args' v params v' params' md id cd cd'
     shape rightShape typeShape ownShape declared declared' nonrecord constructors).
 - apply (template_split_constructor_left_mismatch_present wfΣ hInj hNorm hComparison parent i k inst args
     shape positive ownPositive); [|exact constructorMismatch].
   rw rightShape. apply sq. apply doh_cofix.
 - apply (template_split_constructor_left_mismatch_present wfΣ hInj hNorm hComparison parent i k inst args
     shape positive ownPositive); [|exact constructorMismatch].
   destruct rightNeutral as [neutral]. apply sq. now apply doh_neutral.
 - apply (template_split_constructor_right_mismatch_present wfΣ hInj hNorm hComparison parent j l inst' args'
     rightShape positive ownPositive); [|exact constructorMismatch].
   rw shape. apply sq. apply doh_cofix.
 - destruct xs as [|x xs]; destruct ys as [|y ys].
   + cbn [mkApps] in shape, rightShape.
     exact (template_split_cofix_present wfΣ hInj hNorm hComparison parent ds es idx idx'
       shape rightShape positive ownPositive noCofix).
   + apply (template_split_opaque_mismatch_present wfΣ hInj hNorm hComparison parent positive ownPositive);
       [rw shape; apply sq; apply doh_cofix |rw rightShape; apply sq; apply doh_cofix| |exact opaqueMismatch].
     apply Bool.orb_true_iff. left. rw shape rightShape. cbn [mkApps].
     exact (template_split_cofix_mixed_different es idx' ds idx (y :: ys) false ltac:(discriminate)).
   + apply (template_split_opaque_mismatch_present wfΣ hInj hNorm hComparison parent positive ownPositive);
       [rw shape; apply sq; apply doh_cofix |rw rightShape; apply sq; apply doh_cofix| |exact opaqueMismatch].
     apply Bool.orb_true_iff. left. rw shape rightShape. cbn [mkApps].
     exact (template_split_cofix_mixed_different ds idx es idx' (x :: xs) true ltac:(discriminate)).
   + exact (template_split_cofix_spines_present wfΣ hInj hNorm hComparison parent ds es idx idx'
       x xs y ys shape rightShape positive ownPositive cofixSpines).
 - apply (template_split_opaque_mismatch_present wfΣ hInj hNorm hComparison parent positive ownPositive);
     [rw shape; apply sq; apply doh_cofix|destruct rightNeutral as [n]; apply sq; now apply doh_neutral| |exact opaqueMismatch].
   rw shape. destruct rightNeutral as [n].
   apply (template_split_cofix_neutral_different ds idx xs _ (template_certified_source_neutral_head _ _ n) false).
 - apply (template_split_constructor_right_mismatch_present wfΣ hInj hNorm hComparison parent j l inst' args'
     rightShape positive ownPositive); [|exact constructorMismatch].
   destruct leftNeutral as [neutral]. apply sq. now apply doh_neutral.
 - apply (template_split_opaque_mismatch_present wfΣ hInj hNorm hComparison parent positive ownPositive);
     [destruct leftNeutral as [n]; apply sq; now apply doh_neutral|rw rightShape; apply sq; apply doh_cofix| |exact opaqueMismatch].
   rw rightShape. destruct leftNeutral as [n].
   apply (template_split_cofix_neutral_different es idx' ys _ (template_certified_source_neutral_head _ _ n) true).
 - exact (template_split_value_neutral_present wfΣ hInj hNorm hComparison parent evidence represented
     nonproof positive ownPositive leftNeutral rightNeutral neutrals).
Qed.
End Exhaustive.
