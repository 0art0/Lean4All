(* Distributed under the terms of the MIT license. *)
(** Computation through partial fixed points and the total conversion backend. *)
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalForms.
From MetaRocq.SafeChecker Require Import PartialFixpoint PCUICSafeConversionView
  PCUICSafeConversion PCUICNormalizationTests PCUICCertifiedNormalizationFuel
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison 0 normalize
    typed_true typed_false sorted) = false.
Proof. vm_compute. reflexivity. Qed.

Example budget_free_view_computes_beta :
  conversion_answer (isconv_term_view_normalized wfΣ hInj hNorm hComparison normalize
    typed_beta typed_true sorted) = true.
Proof. vm_compute. reflexivity. Qed.

Example budget_free_view_computes_rejection :
  conversion_answer (isconv_term_view_normalized wfΣ hInj hNorm hComparison normalize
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
  conversion_answer (isconv_term_view_normalized wfΣ hInj hNorm hComparison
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
  conversion_answer (isconv_term_view_normalized wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. vm_compute. reflexivity. Qed.

Example view_rejects_distinct_product_domains
    (ht : ∥ typing norm_environment [] backend_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing norm_environment []
      (tProd norm_name Sort.type0 Sort.type0 backend_function_type norm_B)
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing norm_environment [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view_normalized wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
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
End UncheckedGuards.
