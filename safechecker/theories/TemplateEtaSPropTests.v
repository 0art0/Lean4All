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
From MetaRocq.SafeChecker Require Import TemplateQuoteCheck TemplateIndCheck.
From MetaRocq.Template Require Import Loader.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.

(** ** Function eta in a dependent type

    [witness] has type [P f], whereas the result is declared at
    [P (fun x => f x)]. No beta reduction identifies these types. *)
Definition function_eta_check (A : Set) (P : (A -> A) -> Set)
    (f : A -> A) (witness : P f) : P (fun x => f x) := witness.
MetaRocq Quote Recursively Definition quoted_function_eta := function_eta_check.

Definition checked_function_eta :=
  check_template_environment quoted_resources quoted_function_eta.1.

Example function_eta_is_accepted : accepted checked_function_eta = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** ** Record eta in a dependent type *)
Set Primitive Projections.
Record EtaRecord : Set := make_eta_record { eta_field : nat }.

Definition record_eta_check (P : EtaRecord -> Set) (r : EtaRecord)
    (witness : P r) : P (make_eta_record (eta_field r)) := witness.
MetaRocq Quote Recursively Definition quoted_record_eta := record_eta_check.

Definition checked_record_eta :=
  check_template_environment quoted_resources quoted_record_eta.1.

Example record_eta_is_accepted : accepted checked_record_eta = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** ** Equality living in SProp, eliminated into Set

    Definitional UIP permits a strict singleton equality with large
    elimination in Rocq. The transport's result is computational data in
    [Set], although its equality argument is an irrelevant proof in [SProp]. *)
Set Definitional UIP.
Inductive StrictEq (A : Set) (x : A) : A -> SProp :=
| strict_refl : StrictEq A x x.

Definition sprop_transport_check (A : Set) (P : A -> Set) (x y : A)
    (e : StrictEq A x y) (value : P x) : P y :=
  match e in StrictEq _ _ z return P z with
  | strict_refl => value
  end.
MetaRocq Quote Recursively Definition quoted_sprop_transport := sprop_transport_check.

Definition checked_sprop_transport :=
  check_template_environment quoted_resources quoted_sprop_transport.1.

Example sprop_equality_elimination_is_accepted : accepted checked_sprop_transport = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** Accepted environments carry the checker's well-formedness certificate. *)
Theorem checked_sprop_transport_is_well_formed result :
  checked_sprop_transport = Some result -> ∥ wf result.π1 ∥.
Proof.
  exact (check_template_environment_sound quoted_resources
    quoted_sprop_transport.1 result).
Qed.
