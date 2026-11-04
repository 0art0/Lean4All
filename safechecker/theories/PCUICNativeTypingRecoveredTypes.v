(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.SafeChecker Require Import
  PCUICNativeTypingReification PCUICNativeTypingAnnotation.

(** Actual annotations recovered by native type queries, rather than the
    synthetic caches in the positivity-only representatives. Universe validity
    and source readback are checked here. These checks do not yet prove typing
    in the quoted PCUIC environment. *)
Definition native_annotation_constructor_source n :=
 match native_block with
 | Some md => match nth_error md.(NT.Env.ind_bodies) 0 with
   | Some body => option_map
     (fun cd => (native_name_constructor native_owner.(inductive_mind)
       #|md.(NT.Env.ind_bodies)| md.(NT.Env.ind_npars)
       (Instance.of_level_instance (abstract_instance md.(NT.Env.ind_universes))) cd).(NT.Env.cstr_type))
     (nth_error body.(NT.Env.ind_ctors) n)
   | None => None end
 | None => None end.
Definition native_annotation_universe_sigma : NEP.global_env_ext :=
 ({| NEP.universes := native_env.(NT.Env.universes); NEP.declarations := [];
     NEP.retroknowledge := native_env.(NT.Env.retroknowledge) |}, Monomorphic_ctx).

Definition recovered_typing_Rel_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 0) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Rel_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Rel_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Rel_source :
 actual_native_type_Rel = recovered_typing_Rel_native := eq_refl.

Definition recovered_typing_Sort_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 1) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Sort_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Sort_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Sort_source :
 actual_native_type_Sort = recovered_typing_Sort_native := eq_refl.

Definition recovered_typing_Prod_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 2) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Prod_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Prod_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Prod_source :
 actual_native_type_Prod = recovered_typing_Prod_native := eq_refl.

Definition recovered_typing_Lambda_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 3) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Lambda_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Lambda_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Lambda_source :
 actual_native_type_Lambda = recovered_typing_Lambda_native := eq_refl.

Definition recovered_typing_LetIn_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 4) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_LetIn_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_LetIn_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_LetIn_source :
 actual_native_type_LetIn = recovered_typing_LetIn_native := eq_refl.

Definition recovered_typing_App_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 5) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_App_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_App_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_App_source :
 actual_native_type_App = recovered_typing_App_native := eq_refl.

Definition recovered_typing_Const_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 6) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Const_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Const_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Const_source :
 actual_native_type_Const = recovered_typing_Const_native := eq_refl.

Definition recovered_typing_Ind_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 7) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Ind_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Ind_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Ind_source :
 actual_native_type_Ind = recovered_typing_Ind_native := eq_refl.

Definition recovered_typing_Construct_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 8) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Construct_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Construct_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Construct_source :
 actual_native_type_Construct = recovered_typing_Construct_native := eq_refl.

Definition recovered_typing_Case_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 9) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Case_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Case_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Case_source :
 actual_native_type_Case = recovered_typing_Case_native := eq_refl.

Definition recovered_typing_Proj_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 10) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Proj_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Proj_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Proj_source :
 actual_native_type_Proj = recovered_typing_Proj_native := eq_refl.

Definition recovered_typing_Fix_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 11) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Fix_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Fix_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Fix_source :
 actual_native_type_Fix = recovered_typing_Fix_native := eq_refl.

Definition recovered_typing_CoFix_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 12) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_CoFix_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_CoFix_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_CoFix_source :
 actual_native_type_CoFix = recovered_typing_CoFix_native := eq_refl.

Definition recovered_typing_Prim_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 13) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Prim_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Prim_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Prim_source :
 actual_native_type_Prim = recovered_typing_Prim_native := eq_refl.

Definition recovered_typing_Cumul_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 14) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Cumul_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Cumul_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Cumul_source :
 actual_native_type_Cumul = recovered_typing_Cumul_native := eq_refl.

Definition recovered_typing_Up_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 15) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Up_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Up_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Up_source :
 actual_native_type_Up = recovered_typing_Up_native := eq_refl.

Definition recovered_typing_Raise_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 16) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Raise_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Raise_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Raise_source :
 actual_native_type_Raise = recovered_typing_Raise_native := eq_refl.

Definition recovered_typing_Lower_type : NP.term :=
 ltac:(let source := eval vm_compute in (native_annotation_constructor_source 17) in
   lazymatch source with Some ?raw =>
   native_annotation_synthesize (@nil NT.Env.context_decl) raw ltac:(fun term => exact term)
   end).
Definition recovered_typing_Lower_native :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans recovered_typing_Lower_type) in
   denote_term source ltac:(fun value => exact value)).
Example recovered_typing_Lower_source :
 actual_native_type_Lower = recovered_typing_Lower_native := eq_refl.

Definition recovered_typing_constructor_types :=
 [recovered_typing_Rel_type;
  recovered_typing_Sort_type;
  recovered_typing_Prod_type;
  recovered_typing_Lambda_type;
  recovered_typing_LetIn_type;
  recovered_typing_App_type;
  recovered_typing_Const_type;
  recovered_typing_Ind_type;
  recovered_typing_Construct_type;
  recovered_typing_Case_type;
  recovered_typing_Proj_type;
  recovered_typing_Fix_type;
  recovered_typing_CoFix_type;
  recovered_typing_Prim_type;
  recovered_typing_Cumul_type;
  recovered_typing_Up_type;
  recovered_typing_Raise_type;
  recovered_typing_Lower_type].
Example recovered_typing_constructor_universes :
 forallb (@wf_universes prop_checker_flags native_annotation_universe_sigma)
   recovered_typing_constructor_types = true.
Proof. vm_compute. reflexivity. Qed.
Example recovered_typing_constructor_closed :
 forallb (NP.closedn 0) recovered_typing_constructor_types = true.
Proof. vm_compute. reflexivity. Qed.
