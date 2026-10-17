(* Distributed under the terms of the MIT license. *)
(** Indexed proof arguments must have convertible types before irrelevance
    applies. The environment and both comparison inputs are checked below. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.Template Require Import Loader.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateQuoteCheck TemplateIndCheck
  TemplateAnnotationSearch TemplateEnvWalk PCUICSafeConversionComplete PCUICUncheckedGuard
  TemplateConversion.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.

Set Definitional UIP.
Inductive ComparisonStrictEq (A : Set) (x : A) : A -> SProp :=
| comparison_refl : ComparisonStrictEq A x x.

Definition comparison_transport (A : Set) (P : A -> Set) (x y : A)
  (e : ComparisonStrictEq A x y) (value : P x) : P y :=
  match e in ComparisonStrictEq _ _ z return P z with
  | comparison_refl => value
  end.

Definition comparison_family (A B : Set) (index : nat) : Set :=
  match index with O => A | S _ => B end.

Definition comparison_left (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2) : B :=
  comparison_transport nat (comparison_family A B) 0 1 p value.
Definition comparison_same (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2) : B :=
  comparison_transport nat (comparison_family A B) 0 1 q value.
Definition comparison_different (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2) : B :=
  comparison_transport nat (comparison_family A B) 0 2 r value.

(** This root includes the three declarations in one checked environment. *)
Definition comparison_inputs (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2)
  (choose : B -> B -> B -> B) : B :=
  choose (comparison_left A B value p q r) (comparison_same A B value p q r)
    (comparison_different A B value p q r).

MetaRocq Quote Definition comparison_left_raw := comparison_left.
MetaRocq Quote Definition comparison_same_raw := comparison_same.
MetaRocq Quote Definition comparison_different_raw := comparison_different.
MetaRocq Quote Recursively Definition comparison_program := comparison_inputs.

Definition comparison_checked_environment :=
  check_template_environment_bounded quoted_resources comparison_program.1.

Example comparison_environment_is_well_formed : accepted comparison_checked_environment = true.
Proof. vm_compute. reflexivity. Qed.

Record established_comparison := {
  established_environment : global_env_ext;
  established_wellformed : ∥ wf established_environment ∥;
  established_left : term;
  established_right : term;
  established_type : term;
  established_sort : sort;
  established_left_typed : ∥ typing established_environment [] established_left established_type ∥;
  established_right_typed : ∥ typing established_environment [] established_right established_type ∥;
  established_type_sorted : ∥ typing established_environment [] established_type (tSort established_sort) ∥
}.

(** Annotation recovery supplies witnesses only for these tests. The direct
    checker receives the raw constants and does not call recovery. *)
Definition establish_comparison (left_raw right_raw : Ast.term) : option established_comparison.
Proof.
  destruct comparison_checked_environment as [[env [[[wf_env same_universes] same_retro] readback]]|];
    [|exact None].
  pose (Σ := empty_ext env).
  pose (inj := assumed_injectivity Σ wf_env).
  pose (norm := assumed_normalization Σ wf_env).
  pose (comp := assumed_comparison_injectivity Σ wf_env).
  pose (normalize := principal_head_exposure (Σ := Σ) wf_env inj norm comp).
  pose (guards := unchecked_guard_checker assumed_guarded Σ).
  destruct (infer_template (Σ := Σ) wf_env inj norm comp normalize guards 256 [] (sq localenv_nil) left_raw)
    as [[left [A left_info]]|]; [|exact None].
  destruct (read_type_sort (Σ := Σ) wf_env normalize [] A
    (is_type_of_typing (Σ := Σ) wf_env (map_squash fst left_info))) as [[s sorted]|]; [|exact None].
  destruct (check_template (Σ := Σ) wf_env inj norm comp normalize guards 256
    (Γ := []) (sq localenv_nil) right_raw sorted) as [[right right_info]|]; [|exact None].
  exact (Some {| established_environment := Σ; established_wellformed := wf_env;
    established_left := left; established_right := right; established_type := A; established_sort := s;
    established_left_typed := map_squash fst left_info;
    established_right_typed := map_squash fst right_info; established_type_sorted := sorted |}).
Defined.

Definition comparison_certified_answer left right : option bool :=
  option_map (fun input =>
    let Σ := input.(established_environment) in
    let w := input.(established_wellformed) in
    conversion_answer (isconv_term_view w (assumed_injectivity Σ w) (assumed_normalization Σ w)
      (assumed_comparison_injectivity Σ w) input.(established_left_typed)
      input.(established_right_typed) input.(established_type_sorted)))
    (establish_comparison left right).

Definition comparison_direct_answer left right :=
  infer_template_conversion comparison_program.1.(Ast.Env.declarations)
    template_exact_universes 256 [] left right.

Example comparison_different_inputs_are_established_and_reerase :
  option_map (fun input => (trans input.(established_left), trans input.(established_right)))
    (establish_comparison comparison_left_raw comparison_different_raw) =
    Some (comparison_left_raw, comparison_different_raw).
Proof. vm_compute. reflexivity. Qed.

Example comparison_same_inputs_are_established_and_reerase :
  option_map (fun input => (trans input.(established_left), trans input.(established_right)))
    (establish_comparison comparison_left_raw comparison_same_raw) =
    Some (comparison_left_raw, comparison_same_raw).
Proof. vm_compute. reflexivity. Qed.

Example comparison_different_indices_are_rejected :
  comparison_direct_answer comparison_left_raw comparison_different_raw = Some false /\
  comparison_certified_answer comparison_left_raw comparison_different_raw = Some false.
Proof. split; vm_compute; reflexivity. Qed.

Example comparison_same_index_proofs_are_irrelevant :
  comparison_direct_answer comparison_left_raw comparison_same_raw = Some true /\
  comparison_certified_answer comparison_left_raw comparison_same_raw = Some true.
Proof. split; vm_compute; reflexivity. Qed.
