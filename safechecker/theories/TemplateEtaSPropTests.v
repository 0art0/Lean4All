(* Distributed under the terms of the MIT license. *)
(** * Type checking with eta conversion and strict equality elimination

    Each example checks the complete quoted environment, including the body
    of the tested definition. The eta examples use eta only in the expected
    type of a variable: accepting the variable therefore requires conversion.
    The resources are the explicit experimental assumptions of
    [TemplateQuoteCheck], including its temporary unchecked guard backend. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateQuoteCheck TemplateIndCheck TemplateEnvCheck.
From MetaRocq.Template Require Import Loader.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section GuardParameters.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.

(** ** Function eta in a dependent type

    [witness] has type [P f], whereas the result is declared at
    [P (fun x => f x)]. No beta reduction identifies these types. *)
Definition function_eta_check (A : Set) (P : (A -> A) -> Set)
    (f : A -> A) (witness : P f) : P (fun x => f x) := witness.
MetaRocq Quote Recursively Definition quoted_function_eta := function_eta_check.

Definition checked_function_eta :=
  check_template_environment_bounded quoted_resources quoted_function_eta.1.

Example function_eta_is_accepted : accepted checked_function_eta = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** ** Record eta in a dependent type *)
Set Primitive Projections.
Record EtaRecord : Set := make_eta_record { eta_field : nat }.

Definition record_eta_check (P : EtaRecord -> Set) (r : EtaRecord)
    (witness : P r) : P (make_eta_record (eta_field r)) := witness.
MetaRocq Quote Recursively Definition quoted_record_eta := record_eta_check.

Definition checked_record_eta :=
  check_template_environment_bounded quoted_resources quoted_record_eta.1.

Example record_eta_is_accepted : accepted checked_record_eta = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** ** Equality living in SProp, eliminated into Set

    Definitional UIP permits a strict singleton equality with large
    elimination in Rocq. The transport's result is computational data in
    [Set], although its equality argument is an irrelevant proof in [SProp]. *)
End GuardParameters.
Set Definitional UIP.
Section GuardParameters.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Inductive StrictEq (A : Set) (x : A) : A -> SProp :=
| strict_refl : StrictEq A x x.

Definition sprop_transport_check (A : Set) (P : A -> Set) (x y : A)
    (e : StrictEq A x y) (value : P x) : P y :=
  match e in StrictEq _ _ z return P z with
  | strict_refl => value
  end.
MetaRocq Quote Recursively Definition quoted_sprop_transport := sprop_transport_check.

Definition checked_sprop_transport :=
  check_template_environment_bounded quoted_resources quoted_sprop_transport.1.

Example sprop_equality_elimination_is_accepted : accepted checked_sprop_transport = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** Accepted environments carry the checker's well-formedness certificate. *)
Theorem checked_sprop_transport_is_well_formed result :
  checked_sprop_transport = Some result -> ∥ wf result.π1 ∥.
Proof.
  exact (check_template_environment_bounded_sound quoted_resources
    quoted_sprop_transport.1 result).
Qed.

(** ** Positivity after application cache recovery

    The unused let is permitted in the positive result of [f]. Its value
    must not be copied into the hidden codomain cache of [f A]. *)
Universe positivity_cache_type positivity_cache_result.
Constraint positivity_cache_result < positivity_cache_type.

Inductive PositivityCacheLet : Type@{positivity_cache_type} :=
| make_positivity_cache_let
    (A : Type@{positivity_cache_result})
    (f : forall X : Type@{positivity_cache_result},
      let unused : Type@{positivity_cache_type} := PositivityCacheLet
      in Type@{positivity_cache_result})
    (value : f A) : PositivityCacheLet.

MetaRocq Quote Recursively Definition quoted_positivity_cache := PositivityCacheLet.
Definition checked_positivity_cache :=
  check_template_environment_bounded quoted_resources quoted_positivity_cache.1.

Example recovered_application_preserves_constructor_positivity :
  accepted checked_positivity_cache = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

Inductive NestedPositivityCacheLet : Type@{positivity_cache_type} :=
| make_nested_positivity_cache_let
    (A : Type@{positivity_cache_result})
    (f : forall X Y : Type@{positivity_cache_result},
      let unused : Type@{positivity_cache_type} := NestedPositivityCacheLet
      in Type@{positivity_cache_result})
    (value : f A A) : NestedPositivityCacheLet.

MetaRocq Quote Recursively Definition quoted_nested_positivity_cache := NestedPositivityCacheLet.
Definition checked_nested_positivity_cache :=
  check_template_environment_bounded quoted_resources quoted_nested_positivity_cache.1.

Example recovered_nested_application_preserves_constructor_positivity :
  accepted checked_nested_positivity_cache = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** A local definition can have a convertible, unreduced domain annotation.
    Positivity substitutes its value, so that annotation must not reappear in
    the application's hidden domain cache. *)
Inductive DomainPositivityCacheLet : Type@{positivity_cache_type} :=
| make_domain_positivity_cache_let :
    let f : (let unused : Type@{positivity_cache_type} := DomainPositivityCacheLet
             in Type@{positivity_cache_result}) -> Type@{positivity_cache_result}
      := fun X : Type@{positivity_cache_result} => X in
    forall A : Type@{positivity_cache_result}, f A -> DomainPositivityCacheLet.

MetaRocq Quote Recursively Definition quoted_domain_positivity_cache := DomainPositivityCacheLet.
Definition checked_domain_positivity_cache :=
  check_template_environment_bounded quoted_resources quoted_domain_positivity_cache.1.

Example recovered_application_domain_preserves_constructor_positivity :
  accepted checked_domain_positivity_cache = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** An inferred lambda result type is also a hidden annotation. Here the
    constructor index is a lambda whose body has a convertible let type. *)
Inductive LambdaPositivityCacheLet :
    (Type@{positivity_cache_result} -> Type@{positivity_cache_result}) ->
    Type@{positivity_cache_type} :=
| make_lambda_positivity_cache_let :
    forall (A : let unused : Type@{positivity_cache_type} :=
                  LambdaPositivityCacheLet
                    (fun X : Type@{positivity_cache_result} => X)
                in Type@{positivity_cache_result}),
      LambdaPositivityCacheLet (fun X : Type@{positivity_cache_result} => A).

MetaRocq Quote Recursively Definition quoted_lambda_positivity_cache := LambdaPositivityCacheLet.
Definition checked_lambda_positivity_cache :=
  check_template_environment_bounded quoted_resources quoted_lambda_positivity_cache.1.

Example recovered_lambda_preserves_constructor_index_positivity :
  accepted checked_lambda_positivity_cache = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

Inductive LetPositivityCacheLet :
    (Type@{positivity_cache_result} -> Type@{positivity_cache_result}) ->
    Type@{positivity_cache_type} :=
| make_let_positivity_cache_let :
    forall (A : let unused : Type@{positivity_cache_type} :=
                  LetPositivityCacheLet
                    (fun X : Type@{positivity_cache_result} => X)
                in Type@{positivity_cache_result}),
      LetPositivityCacheLet (fun X : Type@{positivity_cache_result} =>
        let unused_value : Type@{positivity_cache_result} := X in A).

MetaRocq Quote Recursively Definition quoted_let_positivity_cache := LetPositivityCacheLet.
Definition checked_let_positivity_cache :=
  check_template_environment_bounded quoted_resources quoted_let_positivity_cache.1.

Example recovered_let_preserves_constructor_index_positivity :
  accepted checked_let_positivity_cache = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** The application result is an inductive type whose argument contains an
    unused let. Head exposure of the inductive alone cannot remove it. *)
Inductive PositivityCacheBox (A : Type@{positivity_cache_result}) :
    Type@{positivity_cache_result} :=
| positivity_cache_box : A -> PositivityCacheBox A.

Inductive PositivityCacheCarrier (A : Type@{positivity_cache_result})
    (value : PositivityCacheBox A) : Type@{positivity_cache_result} :=
| positivity_cache_carrier : A -> PositivityCacheCarrier A value.

Inductive IndArgumentPositivityCacheLet : Type@{positivity_cache_type} :=
| make_ind_argument_positivity_cache_let :
    forall A : Type@{positivity_cache_result},
    let f : forall X : A,
        PositivityCacheBox
          (let unused : Type@{positivity_cache_type} := IndArgumentPositivityCacheLet in A)
      := fun X : A => positivity_cache_box A X in
    forall X : A, PositivityCacheCarrier A (f X) -> IndArgumentPositivityCacheLet.

MetaRocq Quote Recursively Definition quoted_ind_argument_positivity_cache :=
  IndArgumentPositivityCacheLet.
Definition checked_ind_argument_positivity_cache :=
  check_template_environment_bounded quoted_resources quoted_ind_argument_positivity_cache.1.

Example recovered_inductive_argument_preserves_constructor_positivity :
  accepted checked_ind_argument_positivity_cache = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

Inductive NestedIndArgumentPositivityCacheLet : Type@{positivity_cache_type} :=
| make_nested_ind_argument_positivity_cache_let :
    forall A : Type@{positivity_cache_result},
    let f : forall X : A,
        PositivityCacheBox (PositivityCacheBox
          (let unused : Type@{positivity_cache_type} := NestedIndArgumentPositivityCacheLet in A))
      := fun X : A => positivity_cache_box (PositivityCacheBox A) (positivity_cache_box A X) in
    forall X : A, PositivityCacheCarrier (PositivityCacheBox A) (f X) ->
      NestedIndArgumentPositivityCacheLet.

MetaRocq Quote Recursively Definition quoted_nested_ind_argument_positivity_cache :=
  NestedIndArgumentPositivityCacheLet.
Definition checked_nested_ind_argument_positivity_cache :=
  check_template_environment_bounded quoted_resources quoted_nested_ind_argument_positivity_cache.1.

Example recovered_nested_inductive_argument_preserves_constructor_positivity :
  accepted checked_nested_ind_argument_positivity_cache = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** The type assigned to a local definition may differ only in an irrelevant
    proof index. That declared type can mention the recursive block, although
    substituting the value leaves a positive constructor argument. *)
Inductive PositivityCacheProof : SProp := positivity_cache_proof.
Inductive PositivityCacheProofIndex (p : PositivityCacheProof) : SProp :=
| positivity_cache_proof_index.
Inductive PositivityCacheProofBox
    (v : PositivityCacheProofIndex positivity_cache_proof) : Set :=
| positivity_cache_proof_box.

Inductive ProofIndexPositivityCacheLet
    (g : forall T : Type@{positivity_cache_type}, PositivityCacheProof) :
    Type@{positivity_cache_type} :=
| make_proof_index_positivity_cache_let :
    forall A : Type@{positivity_cache_result},
    let f : forall X : A,
        PositivityCacheProofIndex (g (ProofIndexPositivityCacheLet g))
      := fun X : A => positivity_cache_proof_index positivity_cache_proof in
    forall X : A, PositivityCacheProofBox (f X) -> ProofIndexPositivityCacheLet g.

MetaRocq Quote Recursively Definition quoted_proof_index_positivity_cache :=
  ProofIndexPositivityCacheLet.
Definition checked_proof_index_positivity_cache :=
  check_template_environment_bounded quoted_resources quoted_proof_index_positivity_cache.1.

Example recovered_irrelevant_proof_index_preserves_constructor_positivity :
  accepted checked_proof_index_positivity_cache = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** The head budget is an optimization: following local definition aliases
    must also work when it is zero. *)
Definition positivity_zero_head_resources : elaboration_resources sprop_checker_flags :=
  {| res_inj := res_inj quoted_resources;
     res_norm := res_norm quoted_resources;
     res_comparison_injectivity := res_comparison_injectivity quoted_resources;
     res_guard := res_guard quoted_resources;
     res_fuel := res_fuel quoted_resources |}.

Example recovered_proof_index_is_positive_with_zero_head_budget :
  accepted (check_template_environment_bounded positivity_zero_head_resources
    quoted_proof_index_positivity_cache.1) = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

Inductive ProofIndexAliasPositivityCacheLet
    (g : forall T : Type@{positivity_cache_type}, PositivityCacheProof) :
    Type@{positivity_cache_type} :=
| make_proof_index_alias_positivity_cache_let :
    forall A : Type@{positivity_cache_result},
    let f : forall X : A,
        PositivityCacheProofIndex (g (ProofIndexAliasPositivityCacheLet g))
      := fun X : A => positivity_cache_proof_index positivity_cache_proof in
    let h := f in let k := h in
    forall X : A, PositivityCacheProofBox (k X) -> ProofIndexAliasPositivityCacheLet g.

MetaRocq Quote Recursively Definition quoted_proof_index_alias_positivity_cache :=
  ProofIndexAliasPositivityCacheLet.

Example recovered_proof_index_aliases_are_positive_with_zero_head_budget :
  accepted (check_template_environment_bounded positivity_zero_head_resources
    quoted_proof_index_alias_positivity_cache.1) = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

End GuardParameters.
