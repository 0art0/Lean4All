(* Distributed under the terms of the MIT license. *)
(** Computation through partial fixed points and the total conversion backend. *)
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalForms.
From MetaRocq.SafeChecker Require Import PartialFixpoint PCUICSafeConversionView
  PCUICSafeConversion PCUICNormalization PCUICNormalizationTests PCUICCertifiedNormalizationFuel
  PCUICUncheckedGuard.
Arguments existT [A]%_type_scope P%_function_scope x _.
Set Default Goal Selector "!".

Definition countdown_step (n : nat) : orec nat (fun _ => nat) nat :=
  match n with
  | 0 => o_ret 7
  | S n => o_rec n (fun v => o_ret (S v))
  end.

Lemma countdown_defined n : defined (computational_pfix countdown_step n).
Proof.
  exists (n + 7). induction n as [|n ih].
  - constructor.
  - cbn. refine (rec_graph countdown_step n (fun v => o_ret (S v))
      (n + 7) (S (n + 7)) ih _). constructor.
Qed.

(** Both tests use an opaque definedness proof. *)
Example partial_return_computes :
  value (computational_pfix countdown_step 0) (countdown_defined 0) = 7.
Proof. vm_compute. reflexivity. Qed.

Example partial_recursion_computes :
  value (computational_pfix countdown_step 8) (countdown_defined 8) = 15.
Proof. vm_compute. reflexivity. Qed.

Section ConversionBackend.
#[local] Existing Instance sprop_checker_flags.
Context (wfΣ : ∥ wf norm_environment ∥)
  (hInj : ∥ Property1 norm_environment ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn norm_environment ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity norm_environment ∥)
  (guards : forall kind Γ ds,
    {guard kind norm_environment Γ ds} + {~ guard kind norm_environment Γ ds}).

Local Definition normalize :=
  normalization_from_deep_normalization wfΣ hNorm hInj hComparison guards.

Context (typed_beta : ∥ typing norm_environment [] norm_identity_app norm_B ∥)
  (typed_true : ∥ typing norm_environment [] norm_true norm_B ∥)
  (typed_false : ∥ typing norm_environment [] norm_false norm_B ∥)
  (sorted : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥).

(** Exercise the concrete deep backend directly, independently of view shortcuts. *)
Example conversion_backend_computes_beta :
  conversion_answer (isconv_term wfΣ hInj hNorm hComparison normalize
    typed_beta typed_true sorted) = true.
Proof. vm_compute. reflexivity. Qed.

Example conversion_backend_computes_rejection :
  conversion_answer (isconv_term wfΣ hInj hNorm hComparison normalize
    typed_true typed_false sorted) = false.
Proof. vm_compute. reflexivity. Qed.

Example view_computes_beta :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize
    typed_beta typed_true sorted) = true.
Proof. vm_compute. reflexivity. Qed.

Example view_computes_rejection :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize
    typed_true typed_false sorted) = false.
Proof. vm_compute. reflexivity. Qed.

(** Negative tests below run the complete checker, including its fallback.
    The abstract-normalizer tests in [PCUICSafeConversionViewTests] separately
    check that successful structural paths do not invoke that fallback. *)
Definition backend_function_type :=
  tProd norm_name Sort.type0 Sort.type0 norm_B norm_B.
Definition backend_constant_function body :=
  tLambda norm_name Sort.type0 Sort.type0 norm_B norm_B body.

Example view_rejects_distinct_function_bodies
    (ht : ∥ typing norm_environment [] (backend_constant_function norm_true)
      backend_function_type ∥)
    (hu : ∥ typing norm_environment [] (backend_constant_function norm_false)
      backend_function_type ∥)
    (hAs : ∥ typing norm_environment [] backend_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. vm_compute. reflexivity. Qed.

Definition backend_neutral_context :=
  [vass norm_name Sort.type0 backend_function_type].
Definition backend_neutral_application arg :=
  tApp norm_name Sort.type0 Sort.type0 norm_B norm_B (tRel 0) arg.

Example view_rejects_distinct_neutral_arguments
    (ht : ∥ typing norm_environment backend_neutral_context
      (backend_neutral_application norm_true) norm_B ∥)
    (hu : ∥ typing norm_environment backend_neutral_context
      (backend_neutral_application norm_false) norm_B ∥)
    (hAs : ∥ typing norm_environment backend_neutral_context norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. vm_compute. reflexivity. Qed.

Example view_rejects_distinct_product_domains
    (ht : ∥ typing norm_environment [] backend_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing norm_environment []
      (tProd norm_name Sort.type0 Sort.type0 backend_function_type norm_B)
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing norm_environment [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. vm_compute. reflexivity. Qed.

(** The second branch differs, but the scrutinee selects the shared first branch. *)
Definition unused_branch_case last := tCase norm_case_info norm_predicate norm_false
  [{| bcontext := []; bbody := norm_false |}; {| bcontext := []; bbody := last |}].

Example unused_case_branch_does_not_refute
    (ht : ∥ typing norm_environment [] (unused_branch_case norm_true) norm_B ∥)
    (hu : ∥ typing norm_environment [] (unused_branch_case norm_false) norm_B ∥)
    (hAs : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. vm_compute. reflexivity. Qed.

Example structural_later_case_branch_refutation_with_backend
    (ht : ∥ typing norm_environment [vass norm_name Sort.type0 norm_B]
      (tCase norm_case_info norm_predicate (tRel 0)
        [{| bcontext := []; bbody := norm_false |}; {| bcontext := []; bbody := norm_true |}]) norm_B ∥)
    (hu : ∥ typing norm_environment [vass norm_name Sort.type0 norm_B]
      (tCase norm_case_info norm_predicate (tRel 0)
        [{| bcontext := []; bbody := norm_false |}; {| bcontext := []; bbody := norm_false |}]) norm_B ∥)
    (hAs : ∥ typing norm_environment [vass norm_name Sort.type0 norm_B] norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = false.
Proof. vm_compute. reflexivity. Qed.

(** Reduction selects the shared first definition; differences in the unused
    definition must not refute the resulting constructor applications. *)
Definition backend_fix_definition body : def sort term :=
  {| dname := norm_name; dtype := backend_function_type; dsort := Sort.type0; rarg := 0;
     dbody := tLambda norm_name Sort.type0 Sort.type0 norm_B norm_B body |}.
Definition backend_mutual_fix last :=
  [backend_fix_definition norm_false; backend_fix_definition last].
Definition backend_reducing_fix last := tApp norm_name Sort.type0 Sort.type0 norm_B norm_B
  (tFix (backend_mutual_fix last) 0) norm_false.

Local Definition backend_fix_head last :=
  match run_normalization wfΣ guards 20 (task_head [] (backend_reducing_fix last)) with
  | Some head => Some head.(head_term)
  | None => None
  end.

Example reducing_fixpoints_with_different_unused_definitions_have_same_head :
  (backend_fix_head norm_false, backend_fix_head norm_true) =
  (Some norm_false, Some norm_false).
Proof. vm_compute. reflexivity. Qed.

Example reducing_fixpoints_ignore_unused_definition_difference
    (ht : ∥ typing norm_environment [] (backend_reducing_fix norm_false) norm_B ∥)
    (hu : ∥ typing norm_environment [] (backend_reducing_fix norm_true) norm_B ∥)
    (hs : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. vm_compute. reflexivity. Qed.

Example structural_reducing_fixpoints_ignore_unused_definition_difference
    (ht : ∥ typing norm_environment [] (backend_reducing_fix norm_false) norm_B ∥)
    (hu : ∥ typing norm_environment [] (backend_reducing_fix norm_true) norm_B ∥)
    (hs : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = true.
Proof. vm_compute. reflexivity. Qed.

End ConversionBackend.

Section UncheckedGuards.
Context (assume_guarded : forall (Σ : global_env_ext) kind Γ ds,
  guard kind Σ Γ ds).

Example unchecked_guard_accepts Σ kind Γ ds :
  match unchecked_guard_checker assume_guarded Σ kind Γ ds with
  | left _ => true
  | right _ => false
  end = true.
Proof. reflexivity. Qed.

#[local] Existing Instance sprop_checker_flags.
Context (wfΣ : ∥ wf norm_environment ∥)
  (hInj : ∥ Property1 norm_environment ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn norm_environment ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity norm_environment ∥)
  (typed : ∥ typing norm_environment [] (tCoFix norm_cofix 0) norm_S ∥)
  (sorted : ∥ typing norm_environment [] norm_S (tSort Sort.type0) ∥).

Example unchecked_cofix_normalization_computes :
  let normalize := normalization_from_deep_normalization wfΣ hNorm hInj
    hComparison (unchecked_guard_checker assume_guarded norm_environment) in
  match normalized_term (normalize [] (tCoFix norm_cofix 0) norm_S
      Sort.type0 typed sorted) with
  | nfCoFix 0 (nfCons (nfMfix Relevant 0 _ _ (nfConstruct ind 0 _ _)) nfNil) nfNil =>
      ind = norm_stream
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.
(** Normalizing a function eta-expands it and then records its stuck
    fixpoint head, so the source-neutrality certificate is computational data. *)
Local Definition unchecked_normalize := normalization_from_deep_normalization wfΣ hNorm hInj
  hComparison (unchecked_guard_checker assume_guarded norm_environment).

Example unchecked_function_fix_normalization_computes
    (ht : ∥ typing norm_environment [] (tFix (backend_mutual_fix norm_false) 0) backend_function_type ∥)
    (hs : ∥ typing norm_environment [] backend_function_type (tSort Sort.type0) ∥) :
  match normalized_term (unchecked_normalize [] (tFix (backend_mutual_fix norm_false) 0)
    backend_function_type Sort.type0 ht hs) with
  | nfLambda _ _ _ _ _ (nfFix 0 _ _) => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Example unchecked_binary_function_fix_normalization_computes
    (ht : ∥ typing norm_environment [] (tFix (norm_binary_fix 1) 0) norm_binary_type ∥)
    (hs : ∥ typing norm_environment [] norm_binary_type (tSort Sort.type0) ∥) :
  match normalized_term (unchecked_normalize [] (tFix (norm_binary_fix 1) 0)
    norm_binary_type Sort.type0 ht hs) with
  | nfLambda _ _ _ _ _ (nfLambda _ _ _ _ _ (nfFix 0 _ _)) => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Example unchecked_deep_function_fix_comparison_computes
    (ht : ∥ typing norm_environment [] (tFix (backend_mutual_fix norm_false) 0) backend_function_type ∥)
    (hu : ∥ typing norm_environment [] (tFix (backend_mutual_fix norm_true) 0) backend_function_type ∥)
    (hs : ∥ typing norm_environment [] backend_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term wfΣ hInj hNorm hComparison unchecked_normalize ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.

End UncheckedGuards.

(** * Rejection by the heads alone

    Two constructors of the same nonrecord inductive at different indices are
    refuted without building either normal form, so the backend stays
    unevaluated here: the normalizer is an arbitrary parameter and the answer
    still computes. This is the one path the earlier measurement found the
    deep comparator on. *)
Section CheapRejection.
#[local] Existing Instance sprop_checker_flags.
Context (wfΣ : ∥ wf norm_environment ∥)
  (hInj : ∥ Property1 norm_environment ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn norm_environment ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity norm_environment ∥)
  (normalize : normalization_function (Σ := norm_environment)).
Context (typed_true : ∥ typing norm_environment [] norm_true norm_B ∥)
  (typed_false : ∥ typing norm_environment [] norm_false norm_B ∥)
  (sorted : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥).

Example distinct_constructors_rejected_without_normalization :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize typed_true typed_false sorted) = false.
Proof. reflexivity. Qed.

(** The same pair in the other order. *)
Example distinct_constructors_rejected_either_way :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize typed_false typed_true sorted) = false.
Proof. reflexivity. Qed.

(** Two constant functions whose bodies are distinct constructors. The view
    expands both sides, the bodies head reduce to the two constructors, and the
    refutation travels back through eta: applying both sides to the fresh
    variable is the application congruence on the conversion itself, so no eta
    rule and no normal form are needed. *)
Example distinct_function_bodies_rejected_without_normalization
    (ht : ∥ typing norm_environment [] (backend_constant_function norm_true)
      backend_function_type ∥)
    (hu : ∥ typing norm_environment [] (backend_constant_function norm_false)
      backend_function_type ∥)
    (hAs : ∥ typing norm_environment [] backend_function_type
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

(** Two applications of the same variable to distinct constructors. The
    argument is refuted, and at a positive type the comparison assumption
    gives the argument conversion from the pair's, so the refutation travels
    back out of the application without a normal form. *)
Example distinct_neutral_arguments_rejected_without_normalization
    (ht : ∥ typing norm_environment backend_neutral_context
      (backend_neutral_application norm_true) norm_B ∥)
    (hu : ∥ typing norm_environment backend_neutral_context
      (backend_neutral_application norm_false) norm_B ∥)
    (hAs : ∥ typing norm_environment backend_neutral_context norm_B
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_distinct_neutral_arguments_rejected_without_normalization
    (ht : ∥ typing norm_environment backend_neutral_context
      (backend_neutral_application norm_true) norm_B ∥)
    (hu : ∥ typing norm_environment backend_neutral_context
      (backend_neutral_application norm_false) norm_B ∥)
    (hAs : ∥ typing norm_environment backend_neutral_context norm_B
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_application_error_retains_inputs
    (ht : ∥ typing norm_environment backend_neutral_context
      (backend_neutral_application norm_true) norm_B ∥)
    (hu : ∥ typing norm_environment backend_neutral_context
      (backend_neutral_application norm_false) norm_B ∥)
    (hAs : ∥ typing norm_environment backend_neutral_context norm_B
      (tSort Sort.type0) ∥) :
  (match isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some
     (PCUICToTemplate.trans (backend_neutral_application norm_true),
      PCUICToTemplate.trans (backend_neutral_application norm_false)).
Proof. reflexivity. Qed.

(** A match on a refuted scrutinee. Both nodes are neutral, because a stuck
    scrutinee is what keeps the match from reducing, and at a positive result
    type the agreement hands back the scrutinee conversion, so the refutation
    of the two applications travels out of the match. *)
Definition reject_case_on scrutinee :=
  tCase norm_case_info norm_predicate scrutinee norm_branches.

Example distinct_case_scrutinees_rejected_without_normalization
    (ht : ∥ typing norm_environment backend_neutral_context
      (reject_case_on (backend_neutral_application norm_true)) norm_B ∥)
    (hu : ∥ typing norm_environment backend_neutral_context
      (reject_case_on (backend_neutral_application norm_false)) norm_B ∥)
    (hAs : ∥ typing norm_environment backend_neutral_context norm_B
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_distinct_case_scrutinees_rejected_without_normalization
    (ht : ∥ typing norm_environment backend_neutral_context
      (reject_case_on (backend_neutral_application norm_true)) norm_B ∥)
    (hu : ∥ typing norm_environment backend_neutral_context
      (reject_case_on (backend_neutral_application norm_false)) norm_B ∥)
    (hAs : ∥ typing norm_environment backend_neutral_context norm_B
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

(** Two different variables at a positive type. The agreement that
    convertible neutrals have fixes a variable's index, so the pair is refuted
    by the indices alone. This is the commonest rejection a checker performs. *)
Definition reject_two_variable_context :=
  [vass norm_name Sort.type0 norm_B; vass norm_name Sort.type0 norm_B].

Example distinct_variables_rejected_without_normalization
    (ht : ∥ typing norm_environment reject_two_variable_context (tRel 0) norm_B ∥)
    (hu : ∥ typing norm_environment reject_two_variable_context (tRel 1) norm_B ∥)
    (hAs : ∥ typing norm_environment reject_two_variable_context norm_B
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

(** A variable against an application: the two heads are not even of the same
    shape, which the agreement also fixes. *)
Definition reject_mixed_context :=
  [vass norm_name Sort.type0 norm_B; vass norm_name Sort.type0 backend_function_type].
Definition reject_mixed_application :=
  tApp norm_name Sort.type0 Sort.type0 norm_B norm_B (tRel 1) (tRel 0).

Example variable_against_application_rejected_without_normalization
    (ht : ∥ typing norm_environment reject_mixed_context (tRel 0) norm_B ∥)
    (hu : ∥ typing norm_environment reject_mixed_context reject_mixed_application
      norm_B ∥)
    (hAs : ∥ typing norm_environment reject_mixed_context norm_B
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

(** Two cofixpoint blocks whose bodies are different variables. The block
    relation that a convertible pair of blocks has carries each definition's
    body conversion, so the walk's refutation of one body refutes the pair. A
    stream is not a record, so its type is positive and the agreement applies. *)
Definition reject_cofix_block body : mfixpoint :=
  [{| dname := norm_name; dtype := norm_S; dsort := Sort.type0;
      dbody := body; rarg := 0 |}].
Definition reject_stream_context := [vass norm_name Sort.type0 norm_S].

Example distinct_cofix_bodies_rejected_without_normalization
    (ht : ∥ typing norm_environment reject_stream_context
      (tCoFix (reject_cofix_block (tRel 0)) 0) norm_S ∥)
    (hu : ∥ typing norm_environment reject_stream_context
      (tCoFix (reject_cofix_block (tRel 1)) 0) norm_S ∥)
    (hAs : ∥ typing norm_environment reject_stream_context norm_S
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

(** Two distinct inductive types at a sort. The agreement a convertible pair
    of weak-head normal types has relates two inductives only at the same
    inductive, so the pair is refuted by the head alone. *)
Example distinct_inductives_rejected_without_normalization
    (ht : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥)
    (hu : ∥ typing norm_environment [] norm_P (tSort Sort.type0) ∥)
    (hAs : ∥ typing norm_environment [] (tSort Sort.type0)
      (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

(** An inductive against a product, where no constructor of the agreement
    applies at all. *)
Example inductive_against_product_rejected_without_normalization
    (ht : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥)
    (hu : ∥ typing norm_environment [] backend_function_type
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing norm_environment [] (tSort Sort.type0)
      (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

(** Two sorts whose universes do not compare. The agreement relates two sorts
    only when they do, which the decided comparison reads off. *)
Example incomparable_sorts_rejected_without_normalization
    (ht : ∥ typing norm_environment [] (tSort Sort.type0)
      (tSort (Sort.super Sort.type0)) ∥)
    (hu : ∥ typing norm_environment [] (tSort Sort.type1)
      (tSort (Sort.super Sort.type0)) ∥)
    (hAs : ∥ typing norm_environment [] (tSort (Sort.super Sort.type0))
      (tSort (Sort.super (Sort.super Sort.type0))) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

(** The boundary: the agreement's remaining case is a pair of NEUTRAL types,
    so a neutral type against an inductive makes no claim and the decision
    declines rather than refuting. *)
Example neutral_type_against_inductive_is_not_refuted
    (ht : ∥ typing norm_environment reject_two_variable_context (tRel 0)
      (tSort Sort.type0) ∥)
    (hu : ∥ typing norm_environment reject_two_variable_context norm_B
      (tSort Sort.type0) ∥) :
  option_map (fun _ => true) (reject_disagreeing_types hInj ht hu) = None.
Proof. reflexivity. Qed.

(** A constructor against itself is still accepted by reflexivity, so the
    rejection does not fire on an equal pair. *)
Example equal_constructors_still_accepted :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize typed_true typed_true sorted) = true.
Proof. reflexivity. Qed.

(** Eta compares both neutral values, not only a value against a constructor
    or lambda. A positive observation distinguishes their heads. *)
Definition eta_record_context :=
  [vass norm_name Sort.type0 norm_P; vass norm_name Sort.type0 norm_P].
Definition eta_function_context :=
  [vass norm_name Sort.type0 backend_function_type;
   vass norm_name Sort.type0 backend_function_type].

Example neutral_records_rejected_by_eta_without_normalization
    (ht : ∥ typing norm_environment eta_record_context (tRel 0) norm_P ∥)
    (hu : ∥ typing norm_environment eta_record_context (tRel 1) norm_P ∥)
    (hAs : ∥ typing norm_environment eta_record_context norm_P (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_application_heads_rejected_without_normalization
    (ht : ∥ typing norm_environment eta_function_context
      (tApp norm_name Sort.type0 Sort.type0 norm_B norm_B (tRel 0) norm_true) norm_B ∥)
    (hu : ∥ typing norm_environment eta_function_context
      (tApp norm_name Sort.type0 Sort.type0 norm_B norm_B (tRel 1) norm_true) norm_B ∥)
    (hAs : ∥ typing norm_environment eta_function_context norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

Example neutral_functions_rejected_by_eta_without_normalization
    (ht : ∥ typing norm_environment eta_function_context (tRel 0) backend_function_type ∥)
    (hu : ∥ typing norm_environment eta_function_context (tRel 1) backend_function_type ∥)
    (hAs : ∥ typing norm_environment eta_function_context
      backend_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

Example projections_of_distinct_records_rejected_without_normalization
    (ht : ∥ typing norm_environment eta_record_context
      (tProj norm_projection [] [] Sort.type0 (tRel 0)) norm_B ∥)
    (hu : ∥ typing norm_environment eta_record_context
      (tProj norm_projection [] [] Sort.type0 (tRel 1)) norm_B ∥)
    (hAs : ∥ typing norm_environment eta_record_context norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_projections_of_distinct_records_rejected_without_normalization
    (ht : ∥ typing norm_environment eta_record_context
      (tProj norm_projection [] [] Sort.type0 (tRel 0)) norm_B ∥)
    (hu : ∥ typing norm_environment eta_record_context
      (tProj norm_projection [] [] Sort.type0 (tRel 1)) norm_B ∥)
    (hAs : ∥ typing norm_environment eta_record_context norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

Definition eta_record_value field := tConstruct norm_pair 0 [] [field].

Example record_fields_rejected_without_normalization
    (ht : ∥ typing norm_environment [] (eta_record_value norm_true) norm_P ∥)
    (hu : ∥ typing norm_environment [] (eta_record_value norm_false) norm_P ∥)
    (hAs : ∥ typing norm_environment [] norm_P (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_record_fields_rejected_without_normalization
    (ht : ∥ typing norm_environment [] (eta_record_value norm_true) norm_P ∥)
    (hu : ∥ typing norm_environment [] (eta_record_value norm_false) norm_P ∥)
    (hAs : ∥ typing norm_environment [] norm_P (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize [] _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

Definition eta_record_function_type :=
  tProd norm_name Sort.type0 Sort.type0 norm_B norm_P.
Definition eta_record_function field :=
  tLambda norm_name Sort.type0 Sort.type0 norm_B norm_P (eta_record_value field).

Example function_and_record_eta_refutations_compose
    (ht : ∥ typing norm_environment [] (eta_record_function norm_true) eta_record_function_type ∥)
    (hu : ∥ typing norm_environment [] (eta_record_function norm_false) eta_record_function_type ∥)
    (hAs : ∥ typing norm_environment [] eta_record_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

Example record_field_error_reports_record_inputs
    (ht : ∥ typing norm_environment [] (eta_record_value norm_true) norm_P ∥)
    (hu : ∥ typing norm_environment [] (eta_record_value norm_false) norm_P ∥)
    (hAs : ∥ typing norm_environment [] norm_P (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some
     (PCUICToTemplate.trans (eta_record_value norm_true),
      PCUICToTemplate.trans (eta_record_value norm_false)).
Proof. reflexivity. Qed.

(** A failure after a successful dependent prefix must refute the original
    telescope, rather than only its already-substituted suffix. *)
Definition eta_dependent_telescope : context :=
  [vass norm_name Sort.type1 (tSort Sort.type0);
   vass norm_name Sort.type0 (tRel 0)].
Definition eta_let_telescope : context :=
  [vdef norm_name Sort.type0 norm_false norm_B;
   vass norm_name Sort.type0 norm_B].

Example dependent_field_refutation_survives_prefix
    (hwf : ∥ wf_local norm_environment (List.rev eta_dependent_telescope) ∥)
    (hl : ∥ ctx_inst (typing norm_environment) [] [norm_B; norm_true]
      eta_dependent_telescope ∥)
    (hr : ∥ ctx_inst (typing norm_environment) [] [norm_B; norm_false]
      eta_dependent_telescope ∥) :
  option_map conversion_answer (isconv_telescope_result wfΣ []
    (fun a b A s ha hb hAs =>
      isconv_term_view wfΣ hInj hNorm hComparison normalize ha hb hAs)
    eta_dependent_telescope [norm_B; norm_true] [norm_B; norm_false] hwf hl hr) = Some false.
Proof. reflexivity. Qed.

Example field_refutation_survives_let_declaration
    (hwf : ∥ wf_local norm_environment (List.rev eta_let_telescope) ∥)
    (hl : ∥ ctx_inst (typing norm_environment) [] [norm_true] eta_let_telescope ∥)
    (hr : ∥ ctx_inst (typing norm_environment) [] [norm_false] eta_let_telescope ∥) :
  option_map conversion_answer (isconv_telescope_result wfΣ []
    (fun a b A s ha hb hAs =>
      isconv_term_view wfΣ hInj hNorm hComparison normalize ha hb hAs)
    eta_let_telescope [norm_true] [norm_false] hwf hl hr) = Some false.
Proof. reflexivity. Qed.

End CheapRejection.
