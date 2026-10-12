(* Distributed under the terms of the MIT license. *)
(** Positivity certificates for executable recovery in an arity environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion TemplateBidirectional
  PCUICPositivityPreservation PCUICRecursiveSubstitution
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  TemplateElaborationCompleteness TemplateTypingCompleteness TemplateFixpointCompleteness TemplateRecoveryOccurrence
  TemplateGlobalApplicationCompleteness TemplateGlobalHeadCompleteness.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Recovery.
Context {cf : checker_flags} (Σ : global_env_ext) (kn : kername) (block : mutual_inductive_body)
  (prefix_wf : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
  (settings : validation_settings (arities_env Σ kn block)).
Local Abbreviation Ψ := (arities_env Σ kn block).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
  settings.(validation_conversion_budget) settings.(validation_head_fuel) settings.(validation_guard)).

(** Erasure equality with the result is unnecessary, including when recovery
    removes casts or eta-expands a nonrecursive global head. *)
Theorem nonrecursive_recovery_positive Γ t (absent : no_block_occ kn Γ t)
    fuel Γ' hw result (found : search fuel Γ' hw (trans t) = Some result) target :
  positive_cstr_arg kn target Γ' result.π1.
Proof.
  apply (inferred_nonrecursive_argument_positive Σ kn block target prefix_wf fresh
    (sq settings.(validation_environment)) (sq settings.(validation_injectivity))
    (sq settings.(validation_normalization)) (sq settings.(validation_comparison_injectivity))
    settings.(validation_normalizer) settings.(validation_conversion_budget)
    settings.(validation_head_fuel) settings.(validation_guard) fuel Γ' hw (trans t) result found).
  rw no_ind_occ_trans. unfold no_block_occ in absent. now move/andP: absent=> [_ occurrence].
Qed.

(** Checking a constructor argument against an expected type retains the
    inferred subject, so the same certificate applies to [check_template]. *)
Theorem checked_nonrecursive_recovery_positive Γ hw raw A s
    (expected : ∥ typing Ψ Γ A (tSort s) ∥) fuel result
    (found : check_template (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_guard) fuel hw raw expected = Some result)
    (absent : template_no_ind_occ kn raw) target :
  positive_cstr_arg kn target Γ result.π1.
Proof.
  unfold check_template in found.
  destruct (search fuel Γ hw raw) as [inferred|] eqn:inferred_found;
    [|discriminate found].
  pose proof (same := check_inferred_retains_subject settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)
    settings.(validation_conversion_budget) settings.(validation_head_fuel)
    expected inferred result found).
  rw same.
  exact (inferred_nonrecursive_argument_positive Σ kn block target prefix_wf fresh
    (sq settings.(validation_environment)) (sq settings.(validation_injectivity))
    (sq settings.(validation_normalization)) (sq settings.(validation_comparison_injectivity))
    settings.(validation_normalizer) settings.(validation_conversion_budget)
    settings.(validation_head_fuel) settings.(validation_guard)
    fuel Γ hw raw inferred inferred_found absent).
Qed.

(** The bound is uniform over converted contexts and supplies the actual
    inferred term, its conversion certificate, and its positivity certificate. *)
Theorem nonrecursive_recovery_complete Γ t A target
    (recursive_compatibility : annotation_recursive_compatibility (Σ := Ψ))
    (typed : typing Ψ Γ t A) (absent : no_block_occ kn Γ t) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Ψ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Ψ) Γ' (trans t) &
      (search fuel Γ' hw (trans t) = Some result) *
      (∥ cumulSpec0 typing Ψ Γ' Conv t result.π1 A ∥ *
       positive_cstr_arg kn target Γ' result.π1)}).
Proof.
  destruct (typed_erasure_inference_complete settings recursive_compatibility typed)
    as [bound complete].
  exists bound. intros fuel enough Γ' contexts hw.
  destruct (complete fuel enough Γ' contexts hw) as [result [found subjects]].
  exists result. split; [exact found|]. split; [exact subjects|].
  exact (nonrecursive_recovery_positive Γ t absent fuel Γ' hw result found target).
Qed.

(** Saturated recursive heads retain their head and receive their arguments
    directly from inference. Occurrence preservation supplies argument absence;
    the returned typing supplies closure. *)
Lemma saturated_inductive_arguments_nonrecursive fuel Γ hw ind u declared_block declared_body
    args result
    (declared : declared_inductive Ψ ind declared_block declared_body)
    (arguments : All (no_block_occ kn Γ) args)
    (found : infer_saturated_application (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      (search fuel) Γ hw (Ast.tInd ind u) (map trans args) = Some result) :
  {recovered : list term & (result.π1 = tInd ind u recovered) *
    ((#|recovered| = #|args|) * All (no_block_occ kn Γ) recovered)}.
Proof.
  destruct (saturated_inductive_application_shape settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)
    settings.(validation_conversion_budget) settings.(validation_head_fuel)
    (search fuel) hw declared result found) as [recovered [[shape inputs] subjects]].
  exists recovered. split; [exact shape|]. split.
  - now rw -(All2_length subjects) length_map.
  - assert (raw_absent : forallb (template_no_ind_occ kn) (map trans args)).
    { rw forallb_map. apply All_forallb. eapply All_impl; [exact arguments|].
      intros t absent. rw no_ind_occ_trans. unfold no_block_occ in absent.
      now move/andP: absent=> [_ occurrence]. }
    assert (recovered_absent : forallb (no_ind_occ kn) recovered).
    { eapply argument_subjects_absent; [|exact subjects|exact raw_absent].
      exact (inference_preserves_absence settings.(validation_environment)
        settings.(validation_injectivity) settings.(validation_normalization)
        settings.(validation_comparison_injectivity) settings.(validation_normalizer)
        settings.(validation_conversion_budget) settings.(validation_head_fuel) settings.(validation_guard)
        kn (arities_recovery_telescopes_absent Σ kn block prefix_wf fresh) fuel). }
    assert (recovered_closed : forallb (closedn #|Γ|) recovered).
    { pose proof (typed := map_squash fst result.π2.π2).
      destruct typed as [typed]. pose proof (closed := subject_closed (wfΣ := settings.(validation_environment)) typed).
      now rw shape in closed. }
    clear -recovered_absent recovered_closed.
    induction recovered as [|a recovered ih] in recovered_absent, recovered_closed |- *; [constructor|].
    cbn in recovered_absent, recovered_closed.
    move/andP: recovered_absent=> [head_absent tail_absent].
    move/andP: recovered_closed=> [head_closed tail_closed].
    constructor; [unfold no_block_occ; apply/andP; now split|].
    exact (ih tail_absent tail_closed).
Qed.

(** The compatibility needed by general substitution transport is obtained
    from the actual recovered argument list, not postulated for recovery. *)
Theorem saturated_recovery_value_replacement fuel Γ hw ind declared_block declared_body
    target i args result
    (declared : declared_inductive Ψ ind declared_block declared_body)
    (arguments : All (no_block_occ kn Γ) args)
    (found : infer_saturated_application (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      (search fuel) Γ hw (Ast.tInd ind (abstract_ind_instance target))
      (map trans args) = Some result) :
  positive_value_replacement kn target i
    (tInd ind (abstract_ind_instance target) args) result.π1.
Proof.
  destruct (saturated_inductive_arguments_nonrecursive fuel Γ hw ind
    (abstract_ind_instance target) declared_block declared_body args result declared arguments found)
    as [recovered [shape [counts absent]]].
  rw shape. apply saturated_value_replacement.
  - apply All_forallb. eapply All_impl; [exact arguments|].
    intros arg occurrence. unfold no_block_occ in occurrence.
    now move/andP: occurrence=> [_ present].
  - apply All_forallb. eapply All_impl; [exact absent|].
    intros arg occurrence. unfold no_block_occ in occurrence.
    now move/andP: occurrence=> [_ present].
  - now symmetry.
Qed.

(** Substitution can now range over an arbitrary open telescope body,
    including products, nested definitions, and conclusion indices. *)
Theorem saturated_recovery_substitution_constructor fuel Γ hw ind declared_block declared_body
    target i args result body k Γ'
    (declared : declared_inductive Ψ ind declared_block declared_body)
    (arguments : All (no_block_occ kn Γ) args)
    (found : infer_saturated_application (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      (search fuel) Γ hw (Ast.tInd ind (abstract_ind_instance target))
      (map trans args) = Some result)
    (positive : positive_cstr kn target i Γ
      (subst [tInd ind (abstract_ind_instance target) args] k body))
    (closed : closedn #|Γ'| (subst [result.π1] k body)) :
  positive_cstr kn target i Γ' (subst [result.π1] k body).
Proof.
  pose proof (replacement := saturated_recovery_value_replacement fuel Γ hw ind
    declared_block declared_body target i args result declared arguments found).
  assert (replacements : All2 (positive_value_replacement kn target i)
    [tInd ind (abstract_ind_instance target) args] [result.π1]).
  { constructor; [exact replacement|constructor]. }
  exact (positive_constructor_replace_values kn target i _ _ replacements
    _ _ positive body k Γ' eq_refl closed).
Qed.

Theorem saturated_recovery_substitution_argument fuel Γ hw ind declared_block declared_body
    target args result body k Γ'
    (declared : declared_inductive Ψ ind declared_block declared_body)
    (arguments : All (no_block_occ kn Γ) args)
    (found : infer_saturated_application (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      (search fuel) Γ hw (Ast.tInd ind (abstract_ind_instance target))
      (map trans args) = Some result)
    (positive : positive_cstr_arg kn target Γ
      (subst [tInd ind (abstract_ind_instance target) args] k body))
    (closed : closedn #|Γ'| (subst [result.π1] k body)) :
  positive_cstr_arg kn target Γ' (subst [result.π1] k body).
Proof.
  pose proof (replacement := saturated_recovery_value_replacement fuel Γ hw ind
    declared_block declared_body target 0 args result declared arguments found).
  assert (replacements : All2 (positive_value_replacement kn target 0)
    [tInd ind (abstract_ind_instance target) args] [result.π1]).
  { constructor; [exact replacement|constructor]. }
  exact (positive_argument_replace_values kn target 0 _ _ replacements
    _ _ positive body k Γ' eq_refl closed).
Qed.

Theorem saturated_constructor_conclusion_positive fuel Γ hw i declared_block declared_body
    target args result
    (declared : declared_inductive Ψ (mkInd kn i) declared_block declared_body)
    (arguments : All (no_block_occ kn Γ) args)
    (found : infer_saturated_application (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      (search fuel) Γ hw (Ast.tInd (mkInd kn i) (abstract_ind_instance target))
      (map trans args) = Some result) :
  positive_cstr kn target i Γ result.π1.
Proof.
  destruct (saturated_inductive_arguments_nonrecursive fuel Γ hw (mkInd kn i)
    (abstract_ind_instance target) declared_block declared_body args result declared arguments found)
    as [recovered [shape [count absent]]].
  rw shape. now apply pos_concl.
Qed.

Theorem saturated_recursive_argument_positive fuel Γ hw ind declared_block declared_body
    target body args result
    (declared : declared_inductive Ψ ind declared_block declared_body)
    (member : mdecl_at_i kn target body ind)
    (count : #|args| = ind_realargs body)
    (arguments : All (no_block_occ kn Γ) args)
    (found : infer_saturated_application (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      (search fuel) Γ hw (Ast.tInd ind (abstract_ind_instance target)) (map trans args) = Some result) :
  positive_cstr_arg kn target Γ result.π1.
Proof.
  destruct (saturated_inductive_arguments_nonrecursive fuel Γ hw ind
    (abstract_ind_instance target) declared_block declared_body args result declared arguments found)
    as [recovered [shape [lengths absent]]].
  rw shape. apply pos_arg_concl with (idecl := body).
  - now rw lengths.
  - exact absent.
  - exact member.
Qed.

(** The public inference entry point takes the saturated path when its
    arguments have been recovered. Its result carries positivity as well as
    the usual conversion certificate. *)
Theorem recursive_head_recovery_complete fuel Γ hw ind declared_block declared_body
    target body args
    (declared : declared_inductive Ψ ind declared_block declared_body)
    (instance : consistent_instance_ext Ψ declared_block.(ind_universes)
      (abstract_ind_instance target))
    (typed : ∥ ctx_inst (typing Ψ) Γ args
      (List.rev (ind_telescope declared_block declared_body (abstract_ind_instance target))) ∥)
    (ready : All2 (argument_inference_agreement (search fuel) Γ) (map trans args) args)
    (member : mdecl_at_i kn target body ind)
    (count : #|args| = ind_realargs body)
    (arguments : All (no_block_occ kn Γ) args) :
  {result : inferred_term (Σ := Ψ) Γ
      (Ast.mkApps (Ast.tInd ind (abstract_ind_instance target)) (map trans args)) &
    (search (S fuel) Γ hw
      (Ast.mkApps (Ast.tInd ind (abstract_ind_instance target)) (map trans args)) = Some result) *
    (∥ cumulSpec0 typing Ψ Γ Conv
       (tInd ind (abstract_ind_instance target) args) result.π1
       (tSort declared_body.(ind_sort)@[abstract_ind_instance target]) ∥ *
     positive_cstr_arg kn target Γ result.π1)}.
Proof.
  destruct (saturated_inductive_complete settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)
    settings.(validation_conversion_budget) settings.(validation_head_fuel)
    (search fuel) hw declared instance typed ready) as [result [found compared]].
  pose proof (positive := saturated_recursive_argument_positive fuel Γ hw ind
    declared_block declared_body target body args result declared member count arguments found).
  destruct (map trans args) as [|raw raws].
  - cbn [Ast.mkApps infer_template]. rw found.
    exists result. split; [reflexivity|]. now split.
  - cbn [Ast.mkApps infer_template infer_application].
    eapply when_verified_complete; [reflexivity|]. intro canonical.
    cbn [Ast.isApp]. rw found. destruct result as [t [A certificates]].
    eexists. split; [reflexivity|]. exact (compared, positive).
Qed.
(** Argument completeness supplies the bound: callers need no premise about
    the intermediate argument walk or equality of erased results. *)
Theorem recursive_head_recovery_uniform Γ ind declared_block declared_body target body args
    (recursive_compatibility : annotation_recursive_compatibility (Σ := Ψ))
    (declared : declared_inductive Ψ ind declared_block declared_body)
    (instance : consistent_instance_ext Ψ declared_block.(ind_universes)
      (abstract_ind_instance target))
    (typed : ctx_inst (typing Ψ) Γ args
      (List.rev (ind_telescope declared_block declared_body (abstract_ind_instance target))))
    (member : mdecl_at_i kn target body ind)
    (count : #|args| = ind_realargs body)
    (arguments : All (no_block_occ kn Γ) args) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Ψ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Ψ) Γ' (trans (tInd ind (abstract_ind_instance target) args)) &
      (search fuel Γ' hw (trans (tInd ind (abstract_ind_instance target) args)) = Some result) *
      (∥ cumulSpec0 typing Ψ Γ' Conv (tInd ind (abstract_ind_instance target) args)
        result.π1 (tSort declared_body.(ind_sort)@[abstract_ind_instance target]) ∥ *
       positive_cstr_arg kn target Γ' result.π1)}).
Proof.
  assert (children : ctx_inst (fun Γ t A => typing Ψ Γ t A *
      typed_erasure_reconstruction Ψ Γ t A) Γ args
      (List.rev (ind_telescope declared_block declared_body (abstract_ind_instance target)))).
  { eapply ctx_inst_impl; [exact typed|]. intros t A ht. split; [exact ht|].
    intros config compatible. exact (typed_erasure_inference_complete config compatible ht). }
  destruct (erased_arguments_complete children settings recursive_compatibility)
    as [bound ready].
  exists (S bound). intros fuel enough Γ' contexts hw.
  destruct fuel as [|fuel]; [lia|].
  cbn [trans]. eapply recursive_head_recovery_complete; try eassumption.
  - exact (sq3 (fun c g i => ctx_inst_cumul_ctx (wfΣ := settings.(validation_environment)) i
      (conv_ctx_cumul_ctx c) g) contexts hw (sq typed)).
  - exact (ready fuel ltac:(lia) Γ' contexts).
  - assert (lengths : #|Γ| = #|Γ'|).
    { destruct contexts as [contexts]. symmetry. exact (All2_fold_length contexts). }
    eapply All_impl; [exact arguments|]. intros arg absent.
    now rw -(no_block_occ_context kn Γ Γ' arg lengths).
Qed.
(** Constructor conclusions use the same executable saturated path. *)
Theorem constructor_conclusion_recovery_complete fuel Γ hw i declared_block declared_body
    target args
    (declared : declared_inductive Ψ (mkInd kn i) declared_block declared_body)
    (instance : consistent_instance_ext Ψ declared_block.(ind_universes)
      (abstract_ind_instance target))
    (typed : ∥ ctx_inst (typing Ψ) Γ args
      (List.rev (ind_telescope declared_block declared_body (abstract_ind_instance target))) ∥)
    (ready : All2 (argument_inference_agreement (search fuel) Γ) (map trans args) args)
    (arguments : All (no_block_occ kn Γ) args) :
  {result : inferred_term (Σ := Ψ) Γ
      (Ast.mkApps (Ast.tInd (mkInd kn i) (abstract_ind_instance target)) (map trans args)) &
    (search (S fuel) Γ hw
      (Ast.mkApps (Ast.tInd (mkInd kn i) (abstract_ind_instance target)) (map trans args)) = Some result) *
    (∥ cumulSpec0 typing Ψ Γ Conv
       (tInd (mkInd kn i) (abstract_ind_instance target) args) result.π1
       (tSort declared_body.(ind_sort)@[abstract_ind_instance target]) ∥ *
     positive_cstr kn target i Γ result.π1)}.
Proof.
  destruct (saturated_inductive_complete settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)
    settings.(validation_conversion_budget) settings.(validation_head_fuel)
    (search fuel) hw declared instance typed ready) as [result [found compared]].
  pose proof (positive := saturated_constructor_conclusion_positive fuel Γ hw i
    declared_block declared_body target args result declared arguments found).
  destruct (map trans args) as [|raw raws].
  - cbn [Ast.mkApps infer_template]. rw found.
    exists result. split; [reflexivity|]. now split.
  - cbn [Ast.mkApps infer_template infer_application].
    eapply when_verified_complete; [reflexivity|]. intro canonical.
    cbn [Ast.isApp]. rw found. destruct result as [t [A certificates]].
    eexists. split; [reflexivity|]. exact (compared, positive).
Qed.
Theorem constructor_conclusion_recovery_uniform Γ i declared_block declared_body target args
    (recursive_compatibility : annotation_recursive_compatibility (Σ := Ψ))
    (declared : declared_inductive Ψ (mkInd kn i) declared_block declared_body)
    (instance : consistent_instance_ext Ψ declared_block.(ind_universes)
      (abstract_ind_instance target))
    (typed : ctx_inst (typing Ψ) Γ args
      (List.rev (ind_telescope declared_block declared_body (abstract_ind_instance target))))
    (arguments : All (no_block_occ kn Γ) args) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Ψ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Ψ) Γ' (trans (tInd (mkInd kn i) (abstract_ind_instance target) args)) &
      (search fuel Γ' hw (trans (tInd (mkInd kn i) (abstract_ind_instance target) args)) = Some result) *
      (∥ cumulSpec0 typing Ψ Γ' Conv (tInd (mkInd kn i) (abstract_ind_instance target) args)
        result.π1 (tSort declared_body.(ind_sort)@[abstract_ind_instance target]) ∥ *
       positive_cstr kn target i Γ' result.π1)}).
Proof.
  assert (children : ctx_inst (fun Γ t A => typing Ψ Γ t A *
      typed_erasure_reconstruction Ψ Γ t A) Γ args
      (List.rev (ind_telescope declared_block declared_body (abstract_ind_instance target)))).
  { eapply ctx_inst_impl; [exact typed|]. intros t A ht. split; [exact ht|].
    intros config compatible. exact (typed_erasure_inference_complete config compatible ht). }
  destruct (erased_arguments_complete children settings recursive_compatibility)
    as [bound ready].
  exists (S bound). intros fuel enough Γ' contexts hw.
  destruct fuel as [|fuel]; [lia|].
  cbn [trans]. eapply constructor_conclusion_recovery_complete; try eassumption.
  - exact (sq3 (fun c g i => ctx_inst_cumul_ctx (wfΣ := settings.(validation_environment)) i
      (conv_ctx_cumul_ctx c) g) contexts hw (sq typed)).
  - exact (ready fuel ltac:(lia) Γ' contexts).
  - assert (lengths : #|Γ| = #|Γ'|).
    { destruct contexts as [contexts]. symmetry. exact (All2_fold_length contexts). }
    eapply All_impl; [exact arguments|]. intros arg absent.
    now rw -(no_block_occ_context kn Γ Γ' arg lengths).
Qed.
End Recovery.
