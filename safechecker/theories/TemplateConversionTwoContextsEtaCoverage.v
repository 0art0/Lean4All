(* Distributed under the terms of the MIT license. *)
(** Constructor agreement of the two assigned types makes eta dispatch
    exhaustive. Residual value requests therefore have exposed subjects. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
 PCUICGlobalEnv PCUICCases PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTypeOrigins TemplateConversionNeutralProgress TemplateConversionTwoContexts
 TemplateConversionTwoContextsFunctionAgreement TemplateConversionTwoContextsRecords
 TemplateConversionTwoContextsConstructors TemplateConversionTwoContextsMixedTypes
 TemplateConversionTwoContextsNeutralValues TemplateConversionTwoContextsValueReduction
 PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_noneta_type_complete declarations A
 (nonproduct : template_split_not_product A) (nonrecord : template_split_nonrecord declarations A) :
 template_split_noneta_type declarations A = true.
Proof. destruct A; try contradiction nonproduct; now apply Bool.negb_true_iff. Qed.

Lemma template_split_neutral_type_noneta {cf : checker_flags} {Σ : global_env_ext}
 declarations Γ A (neutral : C.whne Σ Γ A) :
 template_split_noneta_type declarations (trans A) = true.
Proof.
 pose proof (template_certified_source_neutral_head _ _ neutral) as source.
 unfold template_source_neutral_type_head, head in source.
 destruct (decompose_app A) as [h args] eqn:spine. cbn [fst] in source.
 rw (decompose_app_inv spine) trans_mkApps.
 destruct h; try contradiction source; destruct args; reflexivity.
Qed.

Section Views.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_split_function_view_present (parent : origin_view_problem (Σ := Σ))
 na sa sb A B nb sa' sb' A' B'
 (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
 (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
 (annots : eq_binder_annot na nb) (sortsA : compare_sort Σ Conv sa sa')
 (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
 (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb') :
 template_split_function_view parent <> None.
Proof.
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts]].
 cbn in shape, own_shape. subst T U.
 unfold template_split_function_view. cbn [origin_request request_origin problem_type origin_type].
 destruct (binder_sorts_agree (Σ := Σ) na sa sb nb sa' sb')
   as [[names [domains [wfA [wfA' [codomains [wfB wfB']]]]]]|] eqn:metadata; [discriminate|].
 exfalso. exact (binder_sorts_agree_present annots sortsA sortsB wsA wsA' wsB wsB' metadata).
Qed.

Lemma template_split_record_view_present (parent : origin_view_problem (Σ := Σ))
 ind inst args inst' args' md id cd
 (shape : parent.(origin_request).(problem_type) = tInd ind inst args)
 (own_shape : parent.(request_origin).(origin_type) = tInd ind inst' args')
 (declared : declared_constructor Σ (ind,0) md id cd) (record : eta_record id = true) :
 template_split_record_view parent <> None.
Proof.
 assert (lookup : lookup_inductive Σ ind = Some (md,id)).
 { unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
   rw (conv_boundary_ind_lookup (wfΣ := wfΣ) (proj1 declared)) (proj2 (proj1 declared)). reflexivity. }
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts]].
 cbn in shape, own_shape. subst T U.
 unfold template_split_record_view. cbn [origin_request request_origin problem_type origin_type].
 eapply boolean_check_progress; [apply ReflectEq.eqb_refl|intro family].
 replace (ReflectEq.eqb_eq ind ind family) with (@eq_refl inductive ind) by
   (apply UIP_dec; exact eq_dec).
 cbn [eq_rect_r].
 eapply option_pair_check_progress; [exact lookup|intro found].
 eapply option_check_progress; [exact (proj2 declared)|intro constructor].
 eapply boolean_check_progress; [exact record|intro recordEvidence].
 discriminate.
Qed.
End Views.

Section Coverage.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Theorem template_split_eta_types_covered (parent : origin_view_problem (Σ := Σ))
 (typeL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (typeR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥) :
 template_split_function_view parent <> None \/ template_split_record_view parent <> None \/
 template_split_noneta_assigned_types declarations parent = true.
Proof.
 pose proof (origin_type_head_agreement (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent typeL typeR) as [agreement].
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts]].
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts] in *.
 depelim agreement.
 - right; right. reflexivity.
 - left.
   destruct (product_annotation_sorts_wf (sq wfΣ) Γ na sA sB A B s hs) as [wsA wsB].
   lazymatch goal with |- template_split_function_view ?p <> None =>
     exact (template_split_function_view_present p na sA sB A B na' sA' sB' A' B'
       eq_refl eq_refl e c wsA w c0 wsB w0) end.
 - destruct (eta_record idecl) eqn:record.
   + right; left. destruct (eta_record_inv record) as [cd [ctors [indices fields]]].
     eapply template_split_record_view_present with (md := mdecl) (id := idecl) (cd := cd);
       try reflexivity; try eassumption.
     split; [exact d|]. cbn. now rw ctors.
   + right; right. unfold template_split_noneta_assigned_types.
     apply Bool.andb_true_iff. split; apply template_split_noneta_type_complete.
     * destruct args; exact I.
     * exact (template_split_nonrecord_inductive wfΣ translated _ _ _ _ _ d record).
     * destruct args'; exact I.
     * exact (template_split_nonrecord_inductive wfΣ translated _ _ _ _ _ d record).
 - right; right. unfold template_split_noneta_assigned_types.
   apply Bool.andb_true_iff. split; eapply template_split_neutral_type_noneta; eassumption.
Qed.

Theorem template_split_residual_subjects_stopped (parent : origin_view_problem (Σ := Σ))
 (typeL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (typeR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (functions : template_split_function_view parent = None)
 (records : template_split_record_view parent = None)
 (subjects : template_split_subjects_ready declarations parent) :
 ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥ /\
 ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥.
Proof.
 destruct (template_split_eta_types_covered parent typeL typeR) as [present|[present|noneta]];
   try contradiction.
 destruct subjects as [eta|exposed]; [congruence|exact exposed].
Qed.
End Coverage.
