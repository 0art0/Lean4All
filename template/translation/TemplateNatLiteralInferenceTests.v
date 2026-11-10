(* Distributed under the terms of the MIT license. *)
(** Actual erasure and inference controls; these fixtures do not assert that
    a declaration checker accepted the environments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatRegistrationTests.
From MetaRocq.Template Require Import Ast TemplateNatRegistration.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate
 PCUICNatRegistrationBridgeTests TemplateNatLiteralRule TemplateNatLiteralInference.
Module IE := Ast.Env.
Definition ni_extended : PCUICEnvironment.mutual_inductive_body :=
 {| PCUICEnvironment.ind_finite := Finite; PCUICEnvironment.ind_npars := 0;
    PCUICEnvironment.ind_npars_rec := 0;PCUICEnvironment.ind_params := [];
    PCUICEnvironment.ind_bodies := nr_nat_decl.(PCUICEnvironment.ind_bodies) ++
      [nr_body "Other" [] (Some IntoAny)];
    PCUICEnvironment.ind_universes := Monomorphic_ctx;
    PCUICEnvironment.ind_variance := None |}.
Definition ni_raw := tr_fixture nr_nat ni_extended.
Example inference_accepts_completed_nat :
 template_nat_literal_type tr_declarations (mkInd nr_nat 0) =
 Some (Ast.tInd (mkInd nr_nat 0) []).
Proof. vm_compute;reflexivity. Qed.
Example inference_accepts_translated_trailing_member :
 template_nat_literal_type [(nr_nat,IE.InductiveDecl ni_raw)] (mkInd nr_nat 0) =
 Some (Ast.tInd (mkInd nr_nat 0) []).
Proof. vm_compute;reflexivity. Qed.
Example inference_rejects_temporary_nat :
 template_nat_literal_type [(nr_nat,IE.InductiveDecl tr_nat_arity)] (mkInd nr_nat 0) = None.
Proof. vm_compute;reflexivity. Qed.
Example inference_rejects_boolean_family :
 template_nat_literal_type tr_declarations (mkInd nr_bool 0) = None.
Proof. vm_compute;reflexivity. Qed.
Example inference_rejects_unavailable_name :
 template_nat_literal_type [] (mkInd nr_nat 0) = None.
Proof. reflexivity. Qed.
Example inference_rejects_nonzero_member :
 template_nat_literal_type [(nr_nat,IE.InductiveDecl ni_raw)] (mkInd nr_nat 1) = None.
Proof. reflexivity. Qed.
Example zero_native_view :
 Ast.native_nat_constructor (mkInd nr_nat 0) (NatLit.of_N 0) =
 Ast.tConstruct (mkInd nr_nat 0) 0 [].
Proof. reflexivity. Qed.
Example successor_view_retains_binary_predecessor :
 Ast.native_nat_constructor (mkInd nr_nat 0) (NatLit.of_N (N.shiftl 1 4096)) =
 Ast.tApp (Ast.tConstruct (mkInd nr_nat 0) 1 [])
  [Ast.tNat (mkInd nr_nat 0) (NatLit.of_N (N.pred (N.shiftl 1 4096)))].
Proof. vm_compute;reflexivity. Qed.
