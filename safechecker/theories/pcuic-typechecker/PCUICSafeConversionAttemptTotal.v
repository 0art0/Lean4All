(* Distributed under the terms of the MIT license. *)
(** * Progress of paired conversion requests *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICGlobalEnv PCUICWfUniverses PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComplete PCUICNormalSound PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadComparison PCUICSafeConversionHeadProgress PCUICConversionCongruence.
Section NeutralAssembly.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Definition origin_neutral_components_progress (guards : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ)) (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) : Prop :=
 try_origin_neutral_application_optional wfΣ hInj hHeads hNorm hComparison parent neutral supported later <> None \/
 try_origin_case_optional wfΣ hInj hHeads hNorm hComparison guards parent supported later <> None \/
 try_origin_projection_optional wfΣ hInj hHeads hNorm hComparison guards parent supported later <> None \/
 try_origin_recursive_optional wfΣ hInj hHeads hNorm hComparison guards parent supported later <> None.
Lemma origin_case_family_progress (guards : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ)) (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 ci p c brs md id (shape : parent.(origin_request).(problem_left) = tCase ci p c brs)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (heads : neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true)
 (data : neutral_metadata_agree (Σ := Σ) parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true) :
 origin_neutral_components_progress guards parent neutral supported later.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]].
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts] in *.
 subst t kind. destruct u; cbn [neutral_heads_eqb] in heads; try discriminate heads.
 apply eqb_eq in heads. subst indn.
 cbn [neutral_metadata_agree] in data. apply andb_true_iff in data. destruct data as [instances sorts].
 lazymatch type of hu with
 | ∥ typing _ _ (tCase _ ?p' ?c' ?brs') _ ∥ =>
   assert (lengths : #|brs'| = #|brs|) by
     (pose proof (case_right_branches wfΣ eq_refl declared ht) as [leftBranches];
      pose proof (case_right_branches wfΣ eq_refl declared hu) as [rightBranches];
      exact (eq_trans (eq_sym (All2i_length _ _ _ _ rightBranches)) (All2i_length _ _ _ _ leftBranches)));
   right; left;
   lazymatch goal with
   | |- try_origin_case_optional ?w ?inj ?quot ?norm ?comp ?g ?parent ?sup ?next <> None =>
     exact (try_origin_case_neutral_total w inj quot norm comp g parent ci p c brs p' c' brs' md id
       eq_refl eq_refl declared (proj1 (normal_instance_eqb_spec Σ _ _) instances)
       (eqb_eq _ _ sorts) lengths eq_refl nonproof sup next later_total
       (el_compare_total w inj quot norm comp (fun _ _ _ _ _ _ _ _ => None) parent sup next later_total))
   end
 end.
Qed.
Lemma origin_fix_family_progress (guards : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ)) (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (sourceFix : PCUICNormalSyntax.isFixApp parent.(origin_request).(problem_left) = true)
 (heads : neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true) :
 origin_neutral_components_progress guards parent neutral supported later.
Proof.
 assert (rightFix : PCUICNormalSyntax.isFixApp parent.(origin_request).(problem_right) = true).
 { rewrite <- (neutral_heads_fix_agree _ _ heads). exact sourceFix. }
 unfold PCUICNormalSyntax.isFixApp, head in sourceFix, rightFix.
 destruct (decompose_app parent.(origin_request).(problem_left)) as [l argsL] eqn:leftSpine.
 destruct l; try discriminate sourceFix.
 destruct (decompose_app parent.(origin_request).(problem_right)) as [r argsR] eqn:rightSpine.
 destruct r; try discriminate rightFix.
 right; right; right.
 exact (try_origin_recursive_optional_fix_total wfΣ hInj hHeads hNorm hComparison guards parent supported later later_total
     (el_compare_total wfΣ hInj hHeads hNorm hComparison guards parent supported later later_total)
     (el_compare_total wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later later_total)
   mfix idx argsL mfix0 idx0 argsR leftSpine rightSpine heads
   (try_origin_neutral_frame_neutral_total wfΣ hInj hHeads hNorm hComparison guards parent neutral nonproof supported)).
Qed.
Lemma origin_neutral_components_total (guards : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ)) (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (different : parent.(origin_request).(problem_left) <> parent.(origin_request).(problem_right))
 (no_leaf : try_origin_leaf wfΣ hInj hHeads hNorm parent = None)
 (no_rejection : reject_origin_neutral_agreement parent = None) :
 origin_neutral_components_progress guards parent neutral supported later.
Proof.
 pose proof (origin_supported_neutrals wfΣ parent neutral supported) as [head ownHead].
 pose proof (reject_origin_neutral_none parent no_rejection) as [heads [metadata annotations]].
 pose proof (reject_neutral_metadata_none _ _ _ metadata) as data.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]].
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts] in *.
 subst kind. destruct head as [head]. unfold TypingCertificates.whne in head. depelim head.
 all: try solve [lazymatch goal with
 | |- origin_neutral_components_progress ?g ?parent ?mode ?sup ?next =>
   apply (origin_fix_family_progress g parent mode nonproof sup next later_total);
   [cbn [origin_request problem_left]; unfold PCUICNormalSyntax.isFixApp; rewrite ?head_mkApps; reflexivity
   |exact heads]
 end].
 (** The quotient eliminators stuck on their matched argument are applications too; their function is the
     five (four) node spine on the eliminator constant, so the application attempt covers them. *)
 all: lazymatch type of ht with
 | ∥ typing _ _ (mkApps (tConst ?c ?ui) [?n1; ?n2; ?n3; ?n4; ?n5; ?n6]) _ ∥ =>
   destruct u; try solve [cbn in heads; discriminate heads];
   lazymatch type of hu with
   | ∥ typing _ _ (tApp ?na' ?sa' ?sb' ?dom' ?cod' ?f' ?arg') _ ∥ =>
     assert (ownNonfix : PCUICNormalSyntax.isFixApp f' = false) by
       (pose proof (neutral_heads_fix_agree _ _ heads) as agree;
        change (tApp na' sa' sb' dom' cod' f' arg') with (mkApp (mk_app_annot na' sa' sb' dom' cod' arg') f') in agree;
        unfold PCUICNormalSyntax.isFixApp in agree |- *;
        rewrite head_tapp, head_mkApps in agree; cbn in agree; exact (eq_sym agree));
     assert (present : app_annotations_compatible n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) na' sa' sb' = true) by
       (destruct (app_annotations_compatible n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) na' sa' sb') eqn:missing; [reflexivity|exfalso];
        assert (rejected : reject_application_annotations ht hu <> None) by
          (unfold reject_application_annotations; cbn beta iota zeta;
           eapply boolean_false_check_progress; [exact missing|intros; discriminate]);
        exact (rejected annotations));
     destruct (binder_sorts_agree (Σ := Σ) n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) na' sa' sb')
       as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|] eqn:checked;
     [left;
      lazymatch goal with
      | |- try_origin_neutral_application_optional ?w ?inj ?quot ?norm ?comp ?parent ?mode ?sup ?next <> None =>
        exact (try_origin_neutral_application_optional_total w inj quot norm comp parent
          n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod)
          (mkApps (tConst c ui) [n1; n2; n3; n4; n5]) n6.(aa_arg)
          na' sa' sb' dom' cod' f' arg' eq_refl eq_refl
          annots sortsA wsA wsA' sortsB wsB wsB' eq_refl ownNonfix mode sup next later_total)
      end
     |left;
      lazymatch goal with
      | |- try_origin_neutral_application_optional ?w ?inj ?quot ?norm ?comp ?parent ?mode ?sup ?next <> None =>
        exact (try_origin_neutral_application_chained_total w inj quot norm comp parent
          n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod)
          (mkApps (tConst c ui) [n1; n2; n3; n4; n5]) n6.(aa_arg)
          na' sa' sb' dom' cod' f' arg' eq_refl eq_refl
          checked present eq_refl ownNonfix mode sup next later_total)
      end]
   end
 | ∥ typing _ _ (mkApps (tConst ?c ?ui) [?n1; ?n2; ?n3; ?n4; ?n5]) _ ∥ =>
   destruct u; try solve [cbn in heads; discriminate heads];
   lazymatch type of hu with
   | ∥ typing _ _ (tApp ?na' ?sa' ?sb' ?dom' ?cod' ?f' ?arg') _ ∥ =>
     assert (ownNonfix : PCUICNormalSyntax.isFixApp f' = false) by
       (pose proof (neutral_heads_fix_agree _ _ heads) as agree;
        change (tApp na' sa' sb' dom' cod' f' arg') with (mkApp (mk_app_annot na' sa' sb' dom' cod' arg') f') in agree;
        unfold PCUICNormalSyntax.isFixApp in agree |- *;
        rewrite head_tapp, head_mkApps in agree; cbn in agree; exact (eq_sym agree));
     assert (present : app_annotations_compatible n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) na' sa' sb' = true) by
       (destruct (app_annotations_compatible n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) na' sa' sb') eqn:missing; [reflexivity|exfalso];
        assert (rejected : reject_application_annotations ht hu <> None) by
          (unfold reject_application_annotations; cbn beta iota zeta;
           eapply boolean_false_check_progress; [exact missing|intros; discriminate]);
        exact (rejected annotations));
     destruct (binder_sorts_agree (Σ := Σ) n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) na' sa' sb')
       as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|] eqn:checked;
     [left;
      lazymatch goal with
      | |- try_origin_neutral_application_optional ?w ?inj ?quot ?norm ?comp ?parent ?mode ?sup ?next <> None =>
        exact (try_origin_neutral_application_optional_total w inj quot norm comp parent
          n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod)
          (mkApps (tConst c ui) [n1; n2; n3; n4]) n5.(aa_arg)
          na' sa' sb' dom' cod' f' arg' eq_refl eq_refl
          annots sortsA wsA wsA' sortsB wsB wsB' eq_refl ownNonfix mode sup next later_total)
      end
     |left;
      lazymatch goal with
      | |- try_origin_neutral_application_optional ?w ?inj ?quot ?norm ?comp ?parent ?mode ?sup ?next <> None =>
        exact (try_origin_neutral_application_chained_total w inj quot norm comp parent
          n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod)
          (mkApps (tConst c ui) [n1; n2; n3; n4]) n5.(aa_arg)
          na' sa' sb' dom' cod' f' arg' eq_refl eq_refl
          checked present eq_refl ownNonfix mode sup next later_total)
      end]
   end
 | _ => idtac
 end.
 - destruct u; cbn [neutral_heads_eqb] in heads; try discriminate heads.
   exfalso. apply different. now rewrite (eqb_eq _ _ heads).
 - destruct u; cbn [neutral_heads_eqb] in heads; try discriminate heads.
   apply eqb_eq in heads. subst.
   cbn [neutral_metadata_agree] in data. exfalso.
   lazymatch goal with
   | declared : declared_constant _ ?name ?decl,
     equal : normal_form_eqb _ (normal_instance ?inst) (normal_instance ?inst') = true,
     failed : try_origin_leaf ?w ?inj ?quot ?norm ?p = None |- _ =>
       exact (try_origin_leaf_const_total w inj quot norm p name inst inst' decl eq_refl eq_refl declared
         (proj1 (normal_instance_eqb_spec Σ inst inst') equal) failed)
   end.
 - destruct u; cbn [neutral_heads_eqb] in heads; try discriminate heads.
   lazymatch type of hu with
   | ∥ typing _ _ (tApp ?na' ?sa' ?sb' ?dom' ?cod' ?f' ?arg') _ ∥ =>
     assert (ownNonfix : PCUICNormalSyntax.isFixApp f' = false) by
       (rewrite <- (neutral_heads_fix_agree f f' heads); exact e);
     assert (present : app_annotations_compatible na sA sB na' sa' sb' = true) by
       (destruct (app_annotations_compatible na sA sB na' sa' sb') eqn:missing; [reflexivity|exfalso];
        assert (rejected : reject_application_annotations ht hu <> None) by
          (unfold reject_application_annotations; cbn beta iota zeta;
           eapply boolean_false_check_progress; [exact missing|intros; discriminate]);
        exact (rejected annotations));
     destruct (binder_sorts_agree (Σ := Σ) na sA sB na' sa' sb')
       as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|] eqn:checked;
     [left;
      lazymatch goal with
      | |- try_origin_neutral_application_optional ?w ?inj ?quot ?norm ?comp ?parent ?mode ?sup ?next <> None =>
        exact (try_origin_neutral_application_optional_total w inj quot norm comp parent
          na sA sB A0 B f a na' sa' sb' dom' cod' f' arg' eq_refl eq_refl
          annots sortsA wsA wsA' sortsB wsB wsB' e ownNonfix mode sup next later_total)
      end
     |left;
      lazymatch goal with
      | |- try_origin_neutral_application_optional ?w ?inj ?quot ?norm ?comp ?parent ?mode ?sup ?next <> None =>
        exact (try_origin_neutral_application_chained_total w inj quot norm comp parent
          na sA sB A0 B f a na' sa' sb' dom' cod' f' arg' eq_refl eq_refl
          checked present e ownNonfix mode sup next later_total)
      end]
   end.
 - lazymatch goal with |- origin_neutral_components_progress ?g ?parent ?mode ?sup ?next =>
     exact (origin_case_family_progress g parent mode nonproof sup next later_total ci p c brs mdecl idecl eq_refl d heads data)
   end.
 - lazymatch goal with
   | raw : TypingCertificates.irrelevant_case_data _ _ ?ci ?p ?c ?brs
     |- origin_neutral_components_progress ?g ?parent ?mode ?sup ?next =>
     exact (origin_case_family_progress g parent mode nonproof sup next later_total ci p c brs
       raw.(TypingCertificates.ic_mdecl) raw.(TypingCertificates.ic_idecl) eq_refl raw.(TypingCertificates.ic_declared) heads data)
   end.
 - lazymatch goal with
   | declared : declared_inductive _ _ ?md ?id
     |- origin_neutral_components_progress ?g ?parent ?mode ?sup ?next =>
     exact (origin_case_family_progress g parent mode nonproof sup next later_total ci p c brs md id eq_refl declared heads data)
   end.
 - destruct u; cbn [neutral_heads_eqb] in heads; try discriminate heads.
   apply andb_true_iff in heads. destruct heads as [same scrutineeHeads].
   apply eqb_eq in same. subst p0.
   cbn [neutral_metadata_agree] in data. apply andb_true_iff in data. destruct data as [instances sorts].
   pose proof ht as [source].
   destruct (PCUICAnnotatedProjection.annotated_projection_inversion source) as [md [id [cd [pd [declared rest]]]]].
   lazymatch type of hu with
   | ∥ typing _ _ (tProj _ ?inst' ?pars' ?ps' ?c') _ ∥ =>
     assert (ws : wf_sort Σ ps') by
       (pose proof (proj_node_data wfΣ declared hu) as [[_ [_ [_ [_ [fieldType _]]]]]];
        pose proof wfΣ as [w]; exact (typing_wf_sort w fieldType));
     right; right; left;
     lazymatch goal with
     | |- try_origin_projection_optional ?w ?inj ?quot ?norm ?comp ?g ?parent ?sup ?next <> None =>
       exact (try_origin_projection_neutral_total w inj quot norm comp g parent p u0 pars s0 c inst' pars' ps' c'
         md id cd pd eq_refl eq_refl declared (proj1 (normal_instance_eqb_spec Σ _ _) instances)
         (proj1 (normal_sort_eqb_spec Σ _ _) sorts) ws eq_refl nonproof sup next later_total)
     end
   end.
Qed.
End NeutralAssembly.

Lemma option_map_none_inv {X Y : Type} (f : X -> Y) value : option_map f value = None -> value = None.
Proof. destruct value; [discriminate|reflexivity]. Qed.
Lemma option_choice_none {X Y : Type} (value : option X) (next : X -> Y) fallback :
 (match value with Some x => Some (next x) | None => fallback end) = None -> value = None /\ fallback = None.
Proof. destruct value; [discriminate|intro failed; now split]. Qed.
Section ValueFailures.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Record value_dispatch_stopped (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) : Prop := {
 stopped_type_steps : try_origin_type_steps wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None;
 stopped_peel : try_origin_peel_lift wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None;
 stopped_peel_common : try_origin_peel_common_lift wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None;
 stopped_shapes : try_head_shapes wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_right_typed) parent.(origin_request).(problem_type_sorted) = None;
 stopped_var_cores : try_origin_var_cores wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None;
 stopped_neutral_rejection : try_origin_neutral_rejection wfΣ hInj hHeads hNorm hComparison guards parent nonproof = None;
 stopped_head_rejection : try_origin_head_rejection wfΣ hInj hHeads hNorm hComparison guards parent nonproof = None;
 stopped_neutral_value : try_origin_value_neutral wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None;
 stopped_products : try_origin_products_optional wfΣ hInj hHeads hNorm hComparison parent value nonproof supported later = None;
 stopped_lifts : try_origin_lifts_optional wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None;
 stopped_prim : try_origin_prim_optional wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None;
 stopped_function : try_origin_function_optional wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None;
 stopped_constructor : try_origin_constructor_optional wfΣ hInj hHeads hNorm hComparison parent value nonproof supported later = None;
 stopped_inductive : try_origin_inductive_optional wfΣ hInj hHeads hNorm hComparison parent value nonproof supported later = None;
 stopped_record : try_origin_record_optional wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None;
 stopped_recursive : try_origin_recursive_optional wfΣ hInj hHeads hNorm hComparison guards parent supported later = None
}.
Lemma value_heads_stopped (finish : typed_view_attempt (Σ := Σ) -> typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : typed_view_attempt (Σ := Σ) -> forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent) value nonproof guards
 (failed : try_origin_value_heads wfΣ hInj hHeads hNorm hComparison finish parent later supported value nonproof guards = None) :
 let type_guards := try_origin_type_guards wfΣ hInj hNorm guards parent value nonproof supported (later guards) in
 let all_guards := try_origin_own_type_guards wfΣ hInj hNorm type_guards parent value nonproof supported (later type_guards) in
 value_dispatch_stopped all_guards parent value nonproof supported (later all_guards).
Proof.
 cbv beta iota zeta. unfold try_origin_value_heads in failed. cbv beta iota zeta in failed.
 apply option_map_none_inv in failed.
 repeat (apply option_choice_none in failed; destruct failed as [? failed]).
 constructor; assumption.
Qed.
Lemma type_steps_cached_stopped guards parent value nonproof supported later
 (failed : try_origin_type_steps wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None) :
 try_origin_type_steps_cached wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None.
Proof.
 unfold try_origin_type_steps in failed.
 apply option_choice_none in failed. exact (proj1 failed).
Qed.
End ValueFailures.

Section PositiveValueProgress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
(** A product is as relevant as its codomain. *)
Lemma product_codomain_relevance {Γ na sa sb A B S}
    (typed : ∥ typing Σ Γ (tProd na sa sb A B) (tSort S) ∥) :
  relevance_of_sort S = relevance_of_sort sb.
Proof.
 destruct wfΣ as [w], hInj as [inj], hNorm as [norm], typed as [typed].
 pose proof (parts := PCUICAlphaAdmissible.inversion_tProd typed).
 pose proof (principal := type_Prod Σ Γ na A B sa sb parts.1 parts.2).
 rewrite (compare_sort_relevance  _ _ (PCUICChainCollapse.sort_of_type_compare w norm inj typed principal)).
 destruct sa, sb; reflexivity.
Qed.

(** Two nodes of one movable block, possibly lifted, are answered by the walk. *)
Lemma var_pair_dispatch_not_stopped (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (leftHead : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (rightHead : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right))
 (typeGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (ownTypeGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (agreement : ∥ deep_type_ctor_agree Σ parent.(origin_request).(problem_context)  parent.(origin_request).(problem_type) parent.(request_origin).(origin_type) ∥)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (pair : var_pair (Σ := Σ) (PCUICChainCollapse.lift_core parent.(origin_request).(problem_left))
    (PCUICChainCollapse.lift_core parent.(origin_request).(problem_right)))
 (stopped : value_dispatch_stopped wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later) : False.
Proof.
 destruct stopped as [no_type_steps no_peel no_peel_common no_shapes no_var_cores no_neutral_rejection no_tag no_neutral no_products no_lifts no_prim no_function no_constructor no_inductive no_record no_recursive].
 pose proof (positive_type_head wfΣ positive) as [typeHead [nonfunction nonrecord]].
 pose proof (typed_stable_normal wfΣ hInj hHeads hNorm hComparison _ _ _ _ parent.(origin_request).(problem_left_typed)
   parent.(origin_request).(problem_type_sorted) nonproof typeHead leftHead) as [[n [nA normal]]].
 assert (tagL : source_head_tag parent.(origin_request).(problem_left) = 3 \/ source_head_tag parent.(origin_request).(problem_left) = 8).
 { pose proof pair as pair'.
   destruct pair' as [i [ul [ur [al [ar [md [id [v rest]]]]]]]].
   assert (el : PCUICChainCollapse.lift_core parent.(origin_request).(problem_left) = tInd i ul al) by apply rest.
   clear -el. revert el. generalize (problem_left (origin_request parent)). intros t0 el.
   destruct t0; cbn [PCUICChainCollapse.lift_core] in el; try discriminate el; cbn [source_head_tag]; auto. }
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]].
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts] in *.
 subst kind. unfold TypingCertificates.deep_normal_whnf in normal. depelim normal.
 all: try solve [destruct (sort_agreement_right Γ _ R agreement) as [S' ownShape]; subst R;
   lazymatch type of no_var_cores with
   | try_origin_var_cores ?w ?inj ?quot ?norm ?comp ?g ?p ?mode ?np ?sup ?next = None =>
     exact (try_origin_var_cores_total w inj quot norm comp g p _ S' eq_refl eq_refl mode np sup next later_total
       pair leftHead rightHead leftGuards rightGuards no_var_cores)
   end].
 all: try solve [cbn [source_head_tag] in tagL; destruct tagL as [tagL|tagL]; discriminate tagL].
 all: try contradiction.
 all: try solve [rewrite cofix_source_head_tag in tagL; destruct tagL as [tagL|tagL]; discriminate tagL].
 all: pose proof wfΣ as [wellformed].
 all: try solve [match goal with
   d : declared_constructor _ _ _ _ _, e : eta_record _ = true |- _ =>
     rewrite (nonrecord _ _ _ _ _ eq_refl (proj1 d)) in e; discriminate e end].
 all: match goal with h : TypingCertificates.certified_derivation _ (TypingCertificates.nj_neutral _ _ _ _ _) |- _ =>
   pose proof (neutral_source_head_tag _ _ (PCUICNormalComplete.normal_derivation_neutral_whne wellformed h)) as sourceTag end.
 all: rewrite sourceTag in tagL; destruct tagL as [tagL|tagL]; discriminate tagL.
Qed.

Lemma positive_dispatch_not_stopped (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (leftHead : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (rightHead : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right))
 (typeGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (ownTypeGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (agreement : ∥ deep_type_ctor_agree Σ parent.(origin_request).(problem_context)  parent.(origin_request).(problem_type) parent.(request_origin).(origin_type) ∥)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (stopped : value_dispatch_stopped wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later) : False.
Proof.
 assert (ownNonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite (origin_relevance wfΣ hInj hNorm parent.(request_origin)). exact nonproof. }
 destruct (var_pair_test wfΣ (PCUICChainCollapse.lift_core parent.(origin_request).(problem_left)) (PCUICChainCollapse.lift_core parent.(origin_request).(problem_right))) as [pair|distinct].
 { exact (var_pair_dispatch_not_stopped guards parent value nonproof supported later later_total
     leftHead rightHead leftGuards rightGuards typeGuards ownTypeGuards agreement positive ownPositive pair stopped). }
 destruct stopped as [no_type_steps no_peel no_peel_common no_shapes no_var_cores no_neutral_rejection no_tag no_neutral no_products no_lifts no_prim no_function no_constructor no_inductive no_record no_recursive].
 pose proof (failed_head_tags_agree wfΣ hInj hHeads hNorm hComparison guards parent nonproof positive ownPositive leftHead rightHead leftGuards rightGuards typeGuards ownTypeGuards distinct no_tag) as tags.
 pose proof (positive_type_head wfΣ positive) as [typeHead [nonfunction nonrecord]].
 pose proof (typed_stable_normal wfΣ hInj hHeads hNorm hComparison _ _ _ _ parent.(origin_request).(problem_left_typed)
   parent.(origin_request).(problem_type_sorted) nonproof typeHead leftHead) as [[n [nA normal]]].
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]].
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts] in *.
 subst kind. unfold TypingCertificates.deep_normal_whnf in normal. depelim normal.
 all: try (match goal with hc : primitive_constant _ _ = Some _ |- _ =>
   cbn [source_head_tag] in tags;
   destruct (source_prim_tag_shape u (eq_sym tags)) as [p' same]; subst u;
   lazymatch type of no_prim with
   | try_origin_prim_optional ?w ?inj ?quot ?norm ?comp ?g ?p ?mode ?np ?sup ?next = None =>
     exact (try_origin_prim_optional_total w inj quot norm comp g p _ _ eq_refl eq_refl mode np sup next later_total
       positive ownPositive typeGuards ownTypeGuards no_prim)
   end end).
 - cbn [source_head_tag] in tags.
   destruct (source_sort_tag_shape u (eq_sym tags)) as [sortRight same]. subst u.
   exact (head_shapes_sorts_total wfΣ hInj hHeads hNorm hComparison Γ _ _ _ _ ht hu hs no_shapes).
 - cbn [source_head_tag] in tags.
   destruct (source_prod_tag_shape u (eq_sym tags)) as [na' [sa' [sb' [dom' [cod' same]]]]]. subst u.
   pose proof (failed_head_formers_agree wfΣ hInj hHeads hNorm hComparison Γ _ _ _ _ ht hu hs no_shapes) as metadata.
   cbn [type_formers_disagree] in metadata. apply negb_false_iff in metadata.
   apply andb_true_iff in metadata. destruct metadata as [names domainSorts].
   destruct (product_annotation_sorts_wf wfΣ Γ na sA sB A0 B S ht) as [wsA wsB].
   destruct (product_annotation_sorts_wf wfΣ Γ na' sa' sb' dom' cod' S hu) as [wsA' wsB'].
   destruct (sort_agreement_right Γ S R agreement) as [S' ownShape]. subst R.
   destruct (binder_sorts_agree (Σ := Σ) na sA sB na' sa' sb')
     as [[annots [sortsA [wA [wA' [sortsB [wB wB']]]]]]|] eqn:agree.
   + lazymatch type of no_products with
     | try_origin_products_optional ?w ?inj ?quot ?norm ?comp ?p ?mode ?np ?sup ?next = None =>
       exact (try_origin_products_optional_total w inj quot norm comp p na sA sB A0 B na' sa' sb' dom' cod' S S'
         eq_refl eq_refl eq_refl eq_refl annots sortsA wA wA' sortsB wB wB' mode np sup next later_total no_products)
     end.
   + assert (compatible : app_annotations_compatible na sA sB na' sa' sb' = true).
     { unfold app_annotations_compatible.
       destruct (eq_binder_annot_dec na na') as [_|different];
         [|exfalso; apply different; unfold eq_binder_annot; exact (eqb_eq _ _ names)].
       rewrite domainSorts. cbn [andb].
       rewrite <- (product_codomain_relevance ht), <- (product_codomain_relevance hu). apply eqb_refl. }
     lazymatch type of no_products with
     | try_origin_products_optional ?w ?inj ?quot ?norm ?comp ?p ?mode ?np ?sup ?next = None =>
       exact (try_origin_products_chained_total w inj quot norm comp p na sA sB A0 B na' sa' sb' dom' cod' S S'
         eq_refl eq_refl eq_refl eq_refl agree compatible mode np sup next later_total no_products)
     end.
 - contradiction.
 - cbn [source_head_tag] in tags.
   destruct (source_ind_tag_shape u (eq_sym tags)) as [ind' [inst' [args' same]]]. subst u.
   pose proof (failed_head_formers_agree wfΣ hInj hHeads hNorm hComparison Γ _ _ _ _ ht hu hs no_shapes) as metadata.
   cbn [type_formers_disagree] in metadata. apply negb_false_iff in metadata.
   apply andb_true_iff in metadata. destruct metadata as [family instances]. apply eqb_eq in family. subst ind'.
   lazymatch type of ht with
   | ∥ typing _ _ (tInd ?ind ?inst ?args) (tSort ?S) ∥ =>
     destruct (sort_agreement_right Γ S R agreement) as [S' ownShape]; subst R;
     lazymatch goal with
     | declared : declared_inductive _ ind ?md ?id,
       failed : try_origin_inductive_optional ?w ?inj ?quot ?norm ?comp ?parent ?mode ?np ?sup ?next = None |- _ =>
       rewrite (node_instance_eqb_declared wfΣ _ _ declared) in instances;
       unfold PCUICDeepNormal.iota_instance_eqb in instances;
       destruct (ind_var ind md id) as [v|] eqn:movable;
       [exfalso; apply distinct; cbn [PCUICChainCollapse.lift_core];
        exists ind, inst, inst', args, args', md, id, v; repeat split; try assumption; apply declared|];
       exact (try_origin_inductive_optional_total w inj quot norm comp parent ind inst args inst' args' md id S S'
         eq_refl eq_refl eq_refl eq_refl declared (proj1 (normal_instance_eqb_spec Σ _ _) instances)
         mode np sup next later_total failed)
     end
   end.
 - cbn [source_head_tag] in tags.
   destruct (source_ind_tag_shape u (eq_sym tags)) as [ind' [inst' [args' same]]]. subst u.
   pose proof (failed_head_formers_agree wfΣ hInj hHeads hNorm hComparison Γ _ _ _ _ ht hu hs no_shapes) as metadata.
   cbn [type_formers_disagree] in metadata. apply negb_false_iff in metadata.
   apply andb_true_iff in metadata. destruct metadata as [family instances]. apply eqb_eq in family. subst ind'.
   exfalso. apply distinct. cbn [PCUICChainCollapse.lift_core].
   match goal with
   | declared : declared_inductive _ ?ind ?md ?id, hv : ind_var _ _ _ = Some ?v |- var_pair (tInd _ ?ul ?al) (tInd _ ?ur ?ar) =>
     exists ind, ul, ur, al, ar, md, id, v; repeat split; try assumption; apply declared
   end.
 - cbn [source_head_tag] in tags.
   destruct agreement as [agreement].
   assert (ownNode : exists ownInst ownParams, R = tInd i ownInst ownParams).
   { destruct (deep_ind_agreement_left agreement)
       as [[ownInst [ownParams [md0 [id0 [ownShape rest]]]]]
          |[ownInst [ownParams [md0 [id0 [v0 [dd [hv [c1 [c2 [cv [ch [ownShape|[sb [sb' ownShape]]]]]]]]]]]]]]].
     - now exists ownInst, ownParams.
     - now exists ownInst, ownParams.
     - exfalso. subst R. destruct (positive_type_head wfΣ ownPositive) as [_ [ownNonfunction _]].
       cbn in ownNonfunction. exact ownNonfunction. }
   destruct ownNode as [ownInst [ownParams ownShape]]. subst R.
   lazymatch type of no_constructor with
   | try_origin_constructor_optional ?w ?inj ?quot ?norm ?comp ?p ?mode ?np ?sup ?next = None =>
     exact (constructor_pair_not_stopped w inj quot norm comp p i k u0 args v params ownInst ownParams mdecl idecl cdecl
       eq_refl eq_refl eq_refl (eq_sym tags) d e mode np sup next later_total no_shapes no_constructor)
   end.
 - cbn [source_head_tag] in tags.
   destruct agreement as [agreement].
   assert (ownNode : exists ownInst ownParams, R = tInd i ownInst ownParams).
   { destruct (deep_ind_agreement_left agreement)
       as [[ownInst [ownParams [md0 [id0 [ownShape rest]]]]]
          |[ownInst [ownParams [md0 [id0 [v0 [dd [hv [c1 [c2 [cv [ch [ownShape|[sb [sb' ownShape]]]]]]]]]]]]]]].
     - now exists ownInst, ownParams.
     - now exists ownInst, ownParams.
     - exfalso. subst R. destruct (positive_type_head wfΣ ownPositive) as [_ [ownNonfunction _]].
       cbn in ownNonfunction. exact ownNonfunction. }
   destruct ownNode as [ownInst [ownParams ownShape]]. subst R.
   lazymatch type of no_constructor with
   | try_origin_constructor_optional ?w ?inj ?quot ?norm ?comp ?p ?mode ?np ?sup ?next = None =>
     exact (constructor_pair_not_stopped w inj quot norm comp p i k u0 args v params ownInst ownParams mdecl idecl cdecl
       eq_refl eq_refl eq_refl (eq_sym tags) d e mode np sup next later_total no_shapes no_constructor)
   end.
 - specialize (nonrecord ind u0 params mdecl idecl eq_refl (proj1 d)). congruence.
 - pose proof (cofix_source_head_tag mfix idx args) as sourceTag.
   rewrite sourceTag in tags.
   destruct (source_cofix_tag_shape u (eq_sym tags)) as [ds' [idx' [args' rightSpine]]].
   assert (leftSpine : decompose_app (mkApps (tCoFix mfix idx) args) = (tCoFix mfix idx,args)).
   { apply decompose_app_mkApps. reflexivity. }
   lazymatch type of no_recursive with
   | try_origin_recursive_optional ?w ?inj ?quot ?norm ?comp ?g ?p ?sup ?next = None =>
     exact (cofix_pair_not_stopped w inj quot norm comp g p mfix idx args ds' idx' args' leftSpine rightSpine
       eq_refl nonproof sup next later_total positive ownPositive leftGuards rightGuards typeGuards ownTypeGuards
       no_neutral_rejection no_recursive)
   end.
 - pose proof wfΣ as [wellformed].
   pose proof (PCUICNormalComplete.normal_derivation_neutral_whne wellformed normal2) as neutral.
   pose proof (neutral_source_head_tag Γ t neutral) as sourceTag. rewrite sourceTag in tags.
   assert (ownNeutral : ∥ TypingCertificates.whne Σ Δ u ∥).
   { exact (positive_neutral_of_tag wfΣ hInj hHeads hNorm hComparison Δ u R sr own ownSort ownNonproof ownPositive rightHead (eq_sym tags)). }
   lazymatch type of no_neutral with
   | try_origin_value_neutral ?w ?inj ?quot ?norm ?comp ?g ?p ?mode ?np ?sup ?next = None =>
     exact (try_origin_value_neutral_total w inj quot norm comp g p mode np sup next later_total positive ownPositive
       (sq neutral) ownNeutral leftGuards rightGuards typeGuards ownTypeGuards no_neutral)
   end.
 - cbn [source_head_tag] in tags.
   destruct (source_up_tag_shape u (eq_sym tags)) as [uS [uS' [uY same]]]. subst u.
   destruct (sort_agreement_right Γ S R agreement) as [S' ownShape]. subst R.
   lazymatch type of no_lifts with
   | try_origin_lifts_optional ?w ?inj ?quot ?norm ?comp ?g ?p ?mode ?np ?sup ?next = None =>
     exact (try_origin_lifts_optional_total w inj quot norm comp g p S S' s0 s' A0 uS uS' uY
       eq_refl eq_refl eq_refl eq_refl mode np sup next later_total leftHead rightHead leftGuards distinct rightGuards no_lifts)
   end.
 - contradiction.
Qed.
End PositiveValueProgress.

Section AssignedTypeProgress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma value_dispatch_not_stopped (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (leftHead : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (rightHead : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right))
 (typeGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (ownTypeGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (stopped : value_dispatch_stopped wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later) : False.
Proof.
 pose proof (stopped_type_steps _ _ _ _ _ _ _ _ _ _ _ stopped) as no_steps.
 pose proof (type_steps_cached_stopped wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later no_steps) as no_cached.
 destruct (origin_cached_type_heads wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later later_total typeGuards ownTypeGuards no_cached) as [typeHead ownTypeHead].
 pose proof (try_origin_peel_common_lift_stopped wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later later_total
   typeGuards typeHead (stopped_peel_common _ _ _ _ _ _ _ _ _ _ _ stopped)) as core.
 pose proof (try_origin_peel_lift_stopped wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later later_total
   ownTypeGuards ownTypeHead (stopped_peel _ _ _ _ _ _ _ _ _ _ _ stopped)) as ownCore.
 pose proof (origin_type_head_agreement wfΣ hInj hHeads hNorm hComparison parent typeHead ownTypeHead core ownCore) as agreement.
 destruct (typed_type_head_certificate wfΣ hInj hHeads hNorm hComparison _ _ _ parent.(origin_request).(problem_type_sorted) typeHead) as [[n cert]].
 assert (positiveDone : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥ -> False).
 { intro positive. pose proof (origin_positive_own wfΣ hInj hHeads hNorm hComparison parent nonproof agreement positive ownCore) as ownPositive.
   exact (positive_dispatch_not_stopped wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later later_total
     leftHead rightHead leftGuards rightGuards typeGuards ownTypeGuards agreement positive ownPositive stopped). }
 destruct stopped as [no_type_steps no_peel no_peel_common no_shapes no_var_cores no_neutral_rejection no_tag no_neutral no_products no_lifts no_prim no_function no_constructor no_inductive no_record no_recursive].
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]].
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts] in *.
 subst kind. unfold TypingCertificates.deep_type_whnf in cert. depelim cert.
 - apply positiveDone. exact (sq (dpt_sort Σ Γ _)).
 - destruct agreement as [agreement].
   destruct (deep_product_agreement_left agreement) as [na' [sa' [sb' [dom' [cod' [ownShape [annots [sortsA [wsA' [sortsB [wsB' converted]]]]]]]]]]]. subst R.
   destruct (product_annotation_sorts_wf wfΣ Γ na sA sB A0 B s (sq t0)) as [wsA wsB].
   lazymatch type of no_function with
   | try_origin_function_optional ?w ?inj ?quot ?norm ?comp ?g ?p ?mode ?np ?sup ?next = None =>
     exact (try_origin_function_optional_total w inj quot norm comp g p na sA sB A0 B na' sa' sb' dom' cod'
       eq_refl eq_refl annots sortsA wsA wsA' sortsB wsB wsB' mode np sup next later_total
       leftHead rightHead leftGuards rightGuards no_function)
   end.
 - destruct (eta_record idecl) eqn:record.
   + destruct agreement as [agreement].
     destruct (deep_ind_agreement_left agreement)
       as [[inst' [args' [md' [id' [ownShape [declared' [leftInst [rightInst [instances rest]]]]]]]]]
          |[inst' [args' [md' [id' [v0 [dd [hv rest]]]]]]]].
     2:{ exfalso. pose proof wfΣ as [wellformed].
         pose proof d as dg. pose proof dd as dg'.
         unshelve eapply declared_inductive_to_gen in dg; tea.
         unshelve eapply declared_inductive_to_gen in dg'; tea.
         destruct (declared_inductive_inj dg dg') as [-> ->].
         pose proof (ind_movable_no_eta _ _ _ (PCUICChainCollapse.ind_var_movable _ _ _ _ hv).1) as noeta.
         congruence. }
     subst R.
     destruct (eta_record_inv record) as [cd [ctors [indices fields]]].
     assert (declared : declared_constructor Σ (i,0) mdecl idecl cd).
     { split; [exact d|]. cbn. rewrite ctors. reflexivity. }
     lazymatch type of no_record with
     | try_origin_record_optional ?w ?inj ?quot ?norm ?comp ?g ?p ?mode ?np ?sup ?next = None =>
       exact (try_origin_record_optional_total w inj quot norm comp g p i u0 args inst' args' mdecl idecl cd
         eq_refl eq_refl instances declared record mode np sup next later_total leftHead rightHead leftGuards rightGuards no_record)
     end.
   + apply positiveDone. apply sq. eapply dpt_ind; [exact d|exact record|].
     apply relevance_of_nonproof.
     match goal with e : normal_sort_eqb _ _ _ = true |- _ =>
       pose proof (PCUICNormalComplete.compare_sort_is_prop (Σ := Σ)  _ _
         (proj1 (normal_sort_eqb_spec Σ _ _) e)) as relevance end.
     rewrite <- relevance. exact nonproof.
 - apply positiveDone. apply sq.
   match goal with hv : ind_var _ _ _ = Some _ |- _ =>
     pose proof (ind_movable_no_eta _ _ _ (PCUICChainCollapse.ind_var_movable _ _ _ _ hv).1) as record end.
   eapply dpt_ind; [eassumption|exact record|].
   apply relevance_of_nonproof.
     match goal with e : normal_sort_eqb _ _ _ = true |- _ =>
       pose proof (PCUICNormalComplete.compare_sort_is_prop (Σ := Σ)  _ _
         (proj1 (normal_sort_eqb_spec Σ _ _) e)) as relevance end.
     rewrite <- relevance. exact nonproof.
 - apply positiveDone. apply sq. eapply dpt_neutral; [eassumption|eassumption|apply relevance_of_nonproof; exact nonproof].
 - exfalso. cbn [PCUICChainCollapse.lift_core] in core. clear -core.
   induction A0; try discriminate core. injection core as -> -> e. match goal with IH : _ -> False |- _ => exact (IH e) end.
Qed.
End AssignedTypeProgress.

Section ValueHeadProgress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma try_origin_value_heads_total (finish : typed_view_attempt (Σ := Σ) -> typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : typed_view_attempt (Σ := Σ) -> forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent) value nonproof guards
 (later_total : forall guards child lower, later guards child lower <> None)
 (leftHead : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (rightHead : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)) :
 try_origin_value_heads wfΣ hInj hHeads hNorm hComparison finish parent later supported value nonproof guards <> None.
Proof.
 intro failed. pose proof (value_heads_stopped wfΣ hInj hHeads hNorm hComparison finish parent later supported value nonproof guards failed) as stopped.
 unshelve eapply (value_dispatch_not_stopped wfΣ hInj hHeads hNorm hComparison _ parent value nonproof supported _ _ leftHead rightHead _ _ _ _ stopped).
 - intros child lower. apply later_total.
 - apply origin_own_type_guards_preserve. apply origin_type_guards_preserve. exact leftGuards.
 - apply origin_own_type_guards_preserve. apply origin_type_guards_preserve. exact rightGuards.
 - apply origin_own_type_guards_preserve. apply origin_type_guards_coverage. intros child lower. apply later_total.
 - apply origin_own_type_guards_coverage. intros child lower. apply later_total.
Qed.
End ValueHeadProgress.

Section OriginBodyProgress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma projection_pair_steps Δ t u A s (typed : ∥ typing Σ Δ u A ∥)
 (sorted : ∥ typing Σ Δ A (tSort s) ∥) (nonproof : Sort.is_sprop s = false)
 (pair : match t,u with tProj _ _ _ _ (tConstruct _ _ _ _), tProj _ _ _ _ (tConstruct _ _ _ _) => true | _,_ => false end = true) :
 guarded_head_step_using wfΣ hInj hHeads hNorm hComparison empty_guards Δ u A typed <> None.
Proof.
 destruct t; try discriminate pair.
 lazymatch type of pair with context [match ?left with tConstruct _ _ _ _ => _ | _ => _ end] => destruct left; try discriminate pair end.
 destruct u; try discriminate pair.
 lazymatch type of pair with context [match ?right with tConstruct _ _ _ _ => _ | _ => _ end] => destruct right; try discriminate pair end.
 exact (projection_constructor_step_progress wfΣ hInj hHeads hNorm hComparison Δ _ _ _ _ _ _ _ _ A s typed sorted nonproof).
Qed.
Lemma option_map_progress {X Y : Type} (f : X -> Y) value (present : value <> None) : option_map f value <> None.
Proof. destruct value; [discriminate|contradiction]. Qed.
Lemma try_origin_guard_body_total (finish : typed_view_attempt (Σ := Σ) -> typed_view_attempt (Σ := Σ)) parent
 (recurse : forall child, origin_forest_lt child parent -> origin_forest_supported child -> typed_view_attempt (Σ := Σ) -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent) guards
 (recurse_total : forall child lower support guards, recurse child lower support guards <> None) :
 try_origin_guard_body wfΣ hInj hHeads hNorm hComparison finish parent recurse supported guards <> None.
Proof.
 unfold try_origin_guard_body. cbv beta iota zeta.
 destruct (eq_dec parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)) as [same|different]; [discriminate|].
 destruct (try_origin_leaf wfΣ hInj hHeads hNorm parent) as [answer|] eqn:leaf; [discriminate|].
 eapply kind_check_progress.
 - intro value. eapply boolean_cases_progress; [intro proofSort; discriminate|intro nonproof].
   eapply boolean_cases_progress.
   + intro projectionPair.
     assert (ownNonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
     { rewrite (origin_relevance wfΣ hInj hNorm parent.(request_origin)). exact nonproof. }
     pose proof (projection_pair_steps _ _ _ _ _ parent.(request_origin).(origin_right_typed)
       parent.(request_origin).(origin_type_sorted) ownNonproof projectionPair) as present.
     destruct (guarded_head_step_using wfΣ hInj hHeads hNorm hComparison empty_guards _ _ _ parent.(request_origin).(origin_right_typed)) as [[u [step judgement]]|] eqn:stepped.
     * apply option_map_progress.
       lazymatch goal with |- try_compare_origin_right_step ?w ?inj ?norm ?p ?next ?mode ?np ?sup ?u ?step ?judgement <> None =>
         exact (try_compare_origin_right_step_total w inj norm p next mode np sup u step judgement
           (fun child lower => recurse_total child lower _ guards)) end.
     * contradiction.
   + intro ordinaryPair.
     destruct (bilateral_ordinary_head_step wfΣ hInj hHeads hNorm hComparison _ parent.(origin_request).(problem_left_typed)) as [[u [step judgement]]|] eqn:leftStep.
     { apply option_map_progress.
       lazymatch goal with |- try_compare_origin_left_step ?w ?inj ?norm ?p ?next ?mode ?np ?sup ?u ?step ?judgement <> None =>
         exact (try_compare_origin_left_step_total w inj norm p next mode np sup u step judgement
           (fun child lower => recurse_total child lower _ guards)) end. }
     destruct (bilateral_ordinary_head_step wfΣ hInj hHeads hNorm hComparison _ parent.(request_origin).(origin_right_typed)) as [[u [step judgement]]|] eqn:rightStep.
     { apply option_map_progress.
       lazymatch goal with |- try_compare_origin_right_step ?w ?inj ?norm ?p ?next ?mode ?np ?sup ?u ?step ?judgement <> None =>
         exact (try_compare_origin_right_step_total w inj norm p next mode np sup u step judgement
           (fun child lower => recurse_total child lower _ guards)) end. }
     pose proof (bilateral_ordinary_failure wfΣ hInj hHeads hNorm hComparison _ _ _ _ leftStep) as leftStopped.
     pose proof (bilateral_ordinary_failure wfΣ hInj hHeads hNorm hComparison _ _ _ _ rightStep) as rightStopped.
     lazymatch goal with |- context [try_inspect_origin_left_guard ?w ?inj ?heads ?norm ?comp ?g ?p ?next ?sup ?np] =>
       pose proof (inspect_origin_left_stopped w inj hHeads norm comp g p next sup np
         (fun child lower => recurse_total child lower _ g) leftStopped) as leftHead;
       pose proof (inspect_origin_left_guard_coverage w inj heads norm comp g p next sup np
         (fun child lower => recurse_total child lower _ g)) as leftCoverage;
       destruct (try_inspect_origin_left_guard w inj heads norm comp g p next sup np)
         as [[[u [step judgement]]|cache]|] eqn:leftInspected
     end.
     all: try solve [apply option_map_progress;
       lazymatch goal with |- try_compare_origin_left_step ?w ?inj ?norm ?p ?next ?mode ?np ?sup ?u ?step ?judgement <> None =>
         exact (try_compare_origin_left_step_total w inj norm p next mode np sup u step judgement
           (fun child lower => recurse_total child lower _ guards)) end].
     all: lazymatch goal with |- context [try_inspect_origin_right_guard ?w ?inj ?heads ?norm ?comp ?g ?p ?next ?sup ?np] =>
       pose proof (inspect_origin_right_stopped w inj hHeads norm comp g p next sup np
         (fun child lower => recurse_total child lower _ g) rightStopped) as rightHead;
       pose proof (inspect_origin_right_guard_coverage w inj heads norm comp g p next sup np
         (fun child lower => recurse_total child lower _ g)) as rightCoverage;
       pose proof (inspect_origin_right_guard_preserves w inj heads norm comp g p next sup np _ _ leftCoverage) as carried;
       destruct (try_inspect_origin_right_guard w inj heads norm comp g p next sup np)
         as [[[u [step judgement]]|both]|] eqn:rightInspected
     end.
     all: try solve [apply option_map_progress;
       lazymatch goal with |- try_compare_origin_right_step ?w ?inj ?norm ?p ?next ?mode ?np ?sup ?u ?step ?judgement <> None =>
         exact (try_compare_origin_right_step_total w inj norm p next mode np sup u step judgement
           (fun child lower => recurse_total child lower _ _)) end].
     all: lazymatch goal with |- try_origin_value_heads ?w ?inj ?quot ?norm ?comp ?finish ?p ?next ?sup ?mode ?np ?g <> None =>
       exact (try_origin_value_heads_total w inj quot norm comp finish p next sup mode np g
         (fun guards child lower => recurse_total child lower _ guards) leftHead rightHead ltac:(assumption) rightCoverage)
     end.
 - intro neutral. eapply boolean_cases_progress; [intro proofSort; discriminate|intro nonproof].
   destruct (try_origin_neutral_rejection wfΣ hInj hHeads hNorm hComparison guards parent nonproof) as [answer|] eqn:rejection; [discriminate|].
   assert (no_rejection : reject_origin_neutral_agreement parent = None).
   { destruct (reject_origin_neutral_agreement parent) as [refuted|] eqn:checked; [|reflexivity].
     exfalso. eapply (try_origin_neutral_rejection_neutral_total wfΣ hInj hHeads hNorm hComparison guards parent neutral nonproof).
     - rewrite checked. discriminate.
     - exact rejection. }
   lazymatch goal with |- context [try_origin_neutral_application_optional ?w ?inj ?quot ?norm ?comp ?p ?mode ?sup ?next] =>
     pose proof (origin_neutral_components_total w inj quot norm comp guards p mode nonproof sup next
       (fun child lower => recurse_total child lower _ guards) different leaf no_rejection) as progress
   end.
   eapply boolean_cases_progress; [intro sameHeads|intro differentHeads; discriminate].
   destruct (try_origin_neutral_application_optional wfΣ hInj hHeads hNorm hComparison parent neutral supported _) as [answer|] eqn:application; [discriminate|].
   destruct (try_origin_case_optional wfΣ hInj hHeads hNorm hComparison guards parent supported _) as [answer|] eqn:cases; [discriminate|].
   destruct (try_origin_projection_optional wfΣ hInj hHeads hNorm hComparison guards parent supported _) as [answer|] eqn:projection; [discriminate|].
   destruct (try_origin_recursive_optional wfΣ hInj hHeads hNorm hComparison guards parent supported _) as [answer|] eqn:recursive; [discriminate|].
   exfalso. unfold origin_neutral_components_progress in progress.
   rewrite application,cases,projection,recursive in progress. tauto.
Qed.
End OriginBodyProgress.

Section AttemptTotality.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma try_solve_origin_guards_total (finish : typed_view_attempt (Σ := Σ) -> typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ)) (supported : origin_forest_supported parent) guards :
 try_solve_origin_guards wfΣ hInj hHeads hNorm hComparison finish parent supported guards <> None.
Proof.
 unfold try_solve_origin_guards, Init.Wf.Fix.
 generalize (Acc_intro_generator 1000 (origin_forest_well_founded (Σ := Σ)) parent).
 intro accessible. revert supported guards. revert parent accessible.
 fix total 2. intros parent accessible supported guards. destruct accessible as [smaller].
 cbn [Fix_F].
 eapply try_origin_guard_body_total.
 intros child lower support cache. exact (total child (smaller child lower) support cache).
Qed.
(** Every well-typed comparison returns a certified answer. Deep normalization
    supplies logical accessibility and head classification only; this theorem
    requires no executable normalization function or total completion callback. *)
Theorem try_isconv_term_view_congruence_total :
 attempt_total (try_isconv_term_view_congruence wfΣ hInj hHeads hNorm hComparison).
Proof.
 intros Γ t u A s ht hu hs. unfold try_isconv_term_view_congruence.
 destruct (try_retained_comparison_with_guards wfΣ hInj hHeads hNorm hComparison
   (try_isconv_head wfΣ hInj hHeads hNorm hComparison) Γ t u A s ht hu hs) as [answer|]; [discriminate|].
 apply option_map_progress.
 lazymatch goal with |- try_solve_origin_guards ?w ?inj ?quot ?norm ?comp ?finish ?parent ?supported ?guards <> None =>
   exact (try_solve_origin_guards_total finish parent supported guards)
 end.
Qed.
End AttemptTotality.
