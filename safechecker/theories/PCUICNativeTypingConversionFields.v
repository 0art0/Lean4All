(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification PCUICNativeTypingPositivityTactics PCUICNativeTypingAbstraction.
Local Open Scope type_scope.

(** Extract the conversion premise from the actual reified [type_Cumul]
    telescope, retaining its complete local context. *)
Fixpoint native_constructor_fields (ctx : PCUICEnvironment.context) (t : NP.term) :=
 match t with
 | NP.tProd na sA _ A B =>
   (ctx, A) :: native_constructor_fields (BasicAst.mkdecl na None A sA :: ctx) B
 | _ => []
 end.
Definition native_conversion_field := Eval vm_compute in
 List.find (fun p => match snd p with
 | NP.tInd i _ _ => eqb (snd i.(inductive_mind)) "cumulSpec0"
 | _ => false end) (native_constructor_fields [] (typing_ctype 14)).
Definition native_conversion_context :=
 match native_conversion_field with Some p => fst p | None => [] end.
Definition native_conversion_term :=
 match native_conversion_field with Some p => snd p | None => witness_type end.
Definition native_conversion_head :=
 match native_conversion_term with NP.tInd i _ _ => i | _ => native_owner end.
Definition native_conversion_instance :=
 match native_conversion_term with NP.tInd _ u _ => u | _ => [] end.
Definition native_conversion_arguments :=
 match native_conversion_term with NP.tInd _ _ args => args | _ => [] end.
Definition native_conversion_block := Eval vm_compute in
 match cached_declaration annotated_declaration_cache native_conversion_head.(inductive_mind) with
 | Some (NEP.InductiveDecl md) => md | _ => typing_block end.
Definition native_conversion_body := Eval vm_compute in
 List.hd (List.hd (NEP.Build_one_inductive_body "" [] witness_sort witness_type witness_sort None [] [] Relevant)
    typing_block.(NEP.ind_bodies)) native_conversion_block.(NEP.ind_bodies).
Definition native_conversion_prefix := Eval vm_compute in
 recursive_prefix native_owner.(inductive_mind)
   (firstn native_conversion_block.(NEP.ind_npars) native_conversion_arguments).

(** The complete obligation for one constructor of the nested conversion
    container. Only marker/owner distinction is needed by its proof; the
    surrounding nesting rule still checks all marker freshness conditions. *)
Definition native_conversion_constructor_certificate marker cd :=
 ∑ abstracted,
 abstract_nested_constructor typing_sigma native_conversion_head marker
   (abstract_ind_instance native_conversion_block) native_conversion_prefix
   (firstn native_conversion_prefix
     (to_extended_list (smash_context [] native_conversion_block.(NEP.ind_params))))
   (smash_context [] native_conversion_block.(NEP.ind_params))
   (nested_constructor_source native_conversion_head.(inductive_mind)
     native_conversion_block native_conversion_body cd) abstracted *
 nested_positive_container typing_sigma native_owner.(inductive_mind) typing_block
   [(marker, native_conversion_instance)] native_conversion_context marker
   native_conversion_instance
   (nested_constructor_instance native_conversion_instance
     (firstn native_conversion_block.(NEP.ind_npars) native_conversion_arguments) abstracted).

Definition native_conversion_constructor n :=
 List.nth n native_conversion_body.(NEP.ind_ctors)
 {| NEP.cstr_name := ""; NEP.cstr_args := []; NEP.cstr_indices := [];
    NEP.cstr_type := witness_type; NEP.cstr_arity := 0 |}.

Ltac native_conversion_constructor_witness :=
 intros marker marker_owner;
 unfold native_conversion_constructor_certificate;
 let a := fresh "abstracted" in
 lazymatch goal with |- sigT (fun a => abstract_nested_constructor ?env ?owner ?mark ?u ?n ?ps ?ctx ?src a * _) =>
 let output := eval vm_compute in (checked_native_abstraction owner mark u n src ps) in
 lazymatch output with
 | Some ?dst => exists dst
 | None => eexists
 end end;
 split; [witness_abstract|witness_positive].
