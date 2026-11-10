(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatRegistration.
Import PCUICLiteralRegistration.

Definition nr_nat : kername := (MPfile ["LiteralRegistration"],"Nat").
Definition nr_bool : kername := (MPfile ["LiteralRegistration"],"Bool").
Definition nr_other : kername := (MPfile ["LiteralRegistration"],"Other").
Definition nr_requests := {| requested_nat := Some nr_nat; requested_bool := Some nr_bool |}.
Definition nr_Nat := tInd (mkInd nr_nat 0) [] [].
Definition nr_ctor name args result arity : constructor_body :=
 {| cstr_name := name; cstr_args := args; cstr_indices := [];
    cstr_type := result; cstr_arity := arity |}.
Definition nr_zero := nr_ctor "zero" [] nr_Nat 0.
Definition nr_arg : context_decl :=
 {| decl_name := {| binder_name := nNamed "n"; binder_relevance := Relevant |};
    decl_body := None; decl_type := nr_Nat; decl_sort := Sort.type1 |}.
Definition nr_succ := nr_ctor "succ" [nr_arg]
 (tProd nr_arg.(decl_name) Sort.type1 Sort.type1 nr_Nat nr_Nat) 1.
Definition nr_body name ctors kelim : one_inductive_body :=
 {| ind_name := name; ind_indices := []; ind_sort := Sort.type1;
    ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
    ind_kelim := kelim; ind_ctors := ctors; ind_projs := []; ind_relevance := Relevant |}.
Definition nr_block b : mutual_inductive_body :=
 {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
    ind_bodies := [b]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition nr_nat_decl := nr_block (nr_body "Nat" [nr_zero;nr_succ] (Some IntoAny)).
Definition nr_Bool := tInd (mkInd nr_bool 0) [] [].
Definition nr_false := nr_ctor "false" [] nr_Bool 0.
Definition nr_true := nr_ctor "true" [] nr_Bool 0.
Definition nr_bool_decl := nr_block (nr_body "Bool" [nr_false;nr_true] (Some IntoAny)).
Definition nr_before := empty_global_env.
Definition nr_during_nat := (arities_env (nr_before,Monomorphic_ctx) nr_nat nr_nat_decl).1.
Definition nr_after_nat := add_global_decl nr_before (nr_nat,InductiveDecl nr_nat_decl).
Definition nr_during_bool := (arities_env (nr_after_nat,Monomorphic_ctx) nr_bool nr_bool_decl).1.
Definition nr_after_bool := add_global_decl nr_after_nat (nr_bool,InductiveDecl nr_bool_decl).

Example requested_nat_is_pending : usable_nat nr_before nr_requests = None.
Proof. reflexivity. Qed.
Example own_arities_do_not_activate_nat : usable_nat nr_during_nat nr_requests = None.
Proof. reflexivity. Qed.
Example checked_nat_activates : usable_nat nr_after_nat nr_requests = Some (mkInd nr_nat 0).
Proof. vm_compute. reflexivity. Qed.
Example bool_remains_pending : usable_bool nr_after_nat nr_requests = None.
Proof. reflexivity. Qed.
Example checking_bool_keeps_nat : usable_nat nr_during_bool nr_requests = Some (mkInd nr_nat 0).
Proof. vm_compute. reflexivity. Qed.
Example own_arities_do_not_activate_bool : usable_bool nr_during_bool nr_requests = None.
Proof. reflexivity. Qed.
Example checked_bool_activates : usable_bool nr_after_bool nr_requests = Some (mkInd nr_bool 0).
Proof. vm_compute. reflexivity. Qed.
Example later_constructor_checking_keeps_both :
 active (arities_env (nr_after_bool,Monomorphic_ctx) nr_other nr_nat_decl).1 nr_requests =
 active nr_after_bool nr_requests.
Proof. apply active_arities_fresh. vm_compute. reflexivity. Qed.
Example empty_prefix_does_not_complete_forward_requests : ~ completed nr_before nr_requests.
Proof.
 intros bad. destruct (bad LiteralNat nr_nat eq_refl) as [md [impossible _]].
 discriminate impossible.
Qed.
Example nat_shape_verified : shape LiteralNat nr_nat nr_nat_decl.
Proof. apply shape_spec. vm_compute. reflexivity. Qed.
Example bool_shape_verified : shape LiteralBool nr_bool nr_bool_decl.
Proof. apply shape_spec. vm_compute. reflexivity. Qed.
Example wrong_successor_rejected :
 shapeb LiteralNat nr_nat (nr_block (nr_body "Nat" [nr_zero;nr_zero] (Some IntoAny))) = false.
Proof. reflexivity. Qed.
Example unfinished_metadata_rejected :
 shapeb LiteralNat nr_nat (nr_block (nr_body "Nat" [nr_zero;nr_succ] None)) = false.
Proof. vm_compute. reflexivity. Qed.
Example coinductive_nat_rejected :
 shapeb LiteralNat nr_nat
 {| ind_finite := CoFinite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
    ind_bodies := ind_bodies nr_nat_decl; ind_universes := Monomorphic_ctx; ind_variance := None |} = false.
Proof. reflexivity. Qed.

(** The old unconditional preservation claim has a concrete counterexample.
    The fresh-name version excludes precisely this shadowing case. *)
Example completed_registry_is_not_preserved_by_own_arity_shadow :
 completed nr_after_bool nr_requests /\
 ~ completed (arities_env (nr_after_bool,Monomorphic_ctx) nr_nat nr_nat_decl).1 nr_requests.
Proof.
 split.
 - replace nr_requests with (active nr_after_bool nr_requests) by (vm_compute;reflexivity).
   apply active_completed.
 - intros bad. destruct (bad LiteralNat nr_nat eq_refl) as [md [found good]].
   change (lookup_env (add_global_decl nr_after_bool
     (nr_nat,InductiveDecl (arities_decl nr_nat_decl))) nr_nat = Some (InductiveDecl md)) in found.
   rewrite lookup_added_same in found. injection found as same. subst md.
   apply shape_spec in good. rewrite arities_shape_rejected in good. discriminate good.
Qed.

Example nat_cannot_also_be_registered_as_bool : shapeb LiteralBool nr_nat nr_nat_decl = false.
Proof. reflexivity. Qed.

Example wrong_successor_type_rejected :
 shapeb LiteralNat nr_nat
  (nr_block (nr_body "Nat"
   [nr_zero;nr_ctor "succ"
     [{| decl_name := nr_arg.(decl_name); decl_body := None; decl_type := nr_Bool; decl_sort := Sort.type1 |}]
     nr_Nat 1] (Some IntoAny))) = false.
Proof. vm_compute. reflexivity. Qed.
