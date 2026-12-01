(* Distributed under the terms of the MIT license. *)

(** * PCUICNativeTypingConversionPositivityTests *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData PCUICNativeTypingTactics
  PCUICNativeTypingCasePositivityTests PCUICNativeTypingConversionFields0Tests
  PCUICNativeTypingConversionFields1Tests PCUICNativeTypingConversionFields2Tests
  PCUICNativeTypingConversionFields3Tests.
From MetaRocq.SafeChecker Require PCUICNativeTypingBasicPositivityTests PCUICNativeTypingCasePositivityTests.

Lemma native_conv_PI_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 28).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_η_fun_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 29).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_η_record_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 30).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_Raise_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 31).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_Lower_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 32).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_Up_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 33).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_up_refl_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 34).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_up_up_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 35).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_up_Prod_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 36).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_up_dom_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 37).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_case_up_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 38).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_fix_up_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 39).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_cofix_up_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 40).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_UpA_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 41).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_nat_view_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 45).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_upA_beta_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 42).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_up_Ind_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 43).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_Construct_irr_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 44).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_conv_str_view_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 46).
Proof. native_conversion_constructor_witness. Qed.

(** Every constructor of the actual nested conversion declaration is covered;
    adding a constructor invalidates this list equality. *)
Lemma native_conversion_all_constructors_positive marker :
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 All (native_conversion_constructor_certificate marker) native_conversion_body.(NEP.ind_ctors).
Proof.
 intro different.
 change (All (native_conversion_constructor_certificate marker)
  [native_conversion_constructor 0; native_conversion_constructor 1; native_conversion_constructor 2; native_conversion_constructor 3; native_conversion_constructor 4; native_conversion_constructor 5; native_conversion_constructor 6; native_conversion_constructor 7; native_conversion_constructor 8; native_conversion_constructor 9; native_conversion_constructor 10; native_conversion_constructor 11; native_conversion_constructor 12; native_conversion_constructor 13; native_conversion_constructor 14; native_conversion_constructor 15; native_conversion_constructor 16; native_conversion_constructor 17; native_conversion_constructor 18; native_conversion_constructor 19; native_conversion_constructor 20; native_conversion_constructor 21; native_conversion_constructor 22; native_conversion_constructor 23; native_conversion_constructor 24; native_conversion_constructor 25; native_conversion_constructor 26; native_conversion_constructor 27; native_conversion_constructor 28; native_conversion_constructor 29; native_conversion_constructor 30; native_conversion_constructor 31; native_conversion_constructor 32; native_conversion_constructor 33; native_conversion_constructor 34; native_conversion_constructor 35; native_conversion_constructor 36; native_conversion_constructor 37; native_conversion_constructor 38; native_conversion_constructor 39; native_conversion_constructor 40; native_conversion_constructor 41; native_conversion_constructor 42; native_conversion_constructor 43; native_conversion_constructor 44; native_conversion_constructor 45; native_conversion_constructor 46]).
 apply All_cons; [apply native_conv_Trans_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Sym_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Refl_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Cumul_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Ind_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Construct_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Sort_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Const_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_App_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Lambda_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Prod_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_LetIn_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Case_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Proj_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Fix_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_CoFix_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Prim_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_beta_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_zeta_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_rel_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_iota_rel_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_iota_irrel_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_fix_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_cofix_proj_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_delta_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_proj_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_quot_lift_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_quot_ind_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_PI_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_η_fun_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_η_record_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Raise_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Lower_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Up_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_up_refl_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_up_up_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_up_Prod_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_up_dom_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_case_up_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_fix_up_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_cofix_up_constructor_positive; exact different|].
 apply All_cons; [apply native_cumul_UpA_constructor_positive; exact different|].
 apply All_cons; [apply native_cumul_upA_beta_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_up_Ind_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_Construct_irr_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_nat_view_constructor_positive; exact different|].
 apply All_cons; [apply native_conv_str_view_constructor_positive; exact different|].
 apply All_nil.
Qed.

Lemma native_typing_conversion_premise_positive :
 nested_positive_argument typing_sigma native_owner.(inductive_mind) typing_block []
   native_conversion_context native_conversion_term.
Proof.
 change (nested_positive_argument typing_sigma native_owner.(inductive_mind) typing_block []
   native_conversion_context (NP.tInd native_conversion_head native_conversion_instance native_conversion_arguments)).
 eapply (npa_nested typing_sigma native_owner.(inductive_mind) typing_block []
   native_conversion_context native_conversion_head native_conversion_instance native_conversion_arguments
   native_conversion_block native_conversion_body native_conversion_prefix).
 - apply PCUICTyping.declared_inductive_from_gen; apply NP.lookup_inductive_declared_gen; witness_lookup.
 - reflexivity.
 - absent_compute.
 - reflexivity.
 - vm_compute; discriminate.
 - reflexivity.
 - cbv; repeat constructor.
 - reflexivity.
 - all_blocks.
 - absent_compute.
 - capture_compute.
 - intros marker missing different index heads_fresh args_fresh sources_fresh.
   exact (native_conversion_all_constructors_positive marker different).
Qed.

Ltac native_typing_conversion_witness :=
 lazymatch goal with |- nested_positive_constructor ?e ?kn ?md ?i ?ctx ?t =>
 let t0 := eval vm_compute in t in change (nested_positive_constructor e kn md i ctx t0)
 end;
 first [apply npc_outer_product;
   [first [exact native_typing_conversion_premise_positive | witness_positive]
   |native_typing_conversion_witness]
 | apply npc_outer_let; native_typing_conversion_witness
 | apply npc_outer_conclusion; all_blocks].
Lemma typing_type_Cumul_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 14).
Proof. native_typing_conversion_witness. Qed.

(** * PCUICNativeTypingPositivityTests *)

Import utils.
Import BasicAst.
Import PCUICNestedPositivity.
Import PCUICNativeTypingData.
Export PCUICNativeTypingBasicPositivityTests PCUICNativeTypingCasePositivityTests.
Import PCUICNativeTypingData.

Lemma typing_type_Nat_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 19).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Str_positive : nested_positive_constructor
  typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 20).
Proof. typing_constructor_witness. Qed.

(** Coverage is the actual quoted constructor list, so a newly added constructor
    cannot silently escape this certificate. *)
Theorem native_typing_all_constructors_positive :
 All (fun cd => nested_positive_constructor typing_sigma
   native_owner.(inductive_mind) typing_block 0 [] cd.(NEP.cstr_type))
 (NEP.ind_ctors (List.hd
   (NEP.Build_one_inductive_body "" [] witness_sort witness_type witness_sort None [] [] Relevant)
   typing_block.(NEP.ind_bodies))).
Proof.
 apply All_cons; [exact typing_type_Rel_positive|].
 apply All_cons; [exact typing_type_Sort_positive|].
 apply All_cons; [exact typing_type_Prod_positive|].
 apply All_cons; [exact typing_type_Lambda_positive|].
 apply All_cons; [exact typing_type_LetIn_positive|].
 apply All_cons; [exact typing_type_App_positive|].
 apply All_cons; [exact typing_type_Const_positive|].
 apply All_cons; [exact typing_type_Ind_positive|].
 apply All_cons; [exact typing_type_Construct_positive|].
 apply All_cons; [exact typing_type_Case_positive|].
 apply All_cons; [exact typing_type_Proj_positive|].
 apply All_cons; [exact typing_type_Fix_positive|].
 apply All_cons; [exact typing_type_CoFix_positive|].
 apply All_cons; [exact typing_type_Prim_positive|].
 apply All_cons; [exact typing_type_Cumul_positive|].
 apply All_cons; [exact typing_type_Up_positive|].
 apply All_cons; [exact typing_type_Raise_positive|].
 apply All_cons; [exact typing_type_Lower_positive|].
 apply All_cons; [exact typing_type_UpA_positive|].
 apply All_cons; [exact typing_type_Nat_positive|].
 apply All_cons; [exact typing_type_Str_positive|].
 apply All_nil.
Qed.
