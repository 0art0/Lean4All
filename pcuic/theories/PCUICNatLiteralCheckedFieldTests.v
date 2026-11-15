(* Distributed under the terms of the MIT license. *)
(** These controls prove concrete recursive-field sorting, local-context and
    constructor typing with retained PCUIC lifts. They do not assume global
    wellformedness, normalization or injectivity. Complete environment-checker
    verdicts for casts retaining the corresponding sorting constraints are
    separate fixtures in [pipeline/Inputs.v]; Template erases PCUIC lifts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses PCUICUnivSubst
 PCUICNatRegistration PCUICNatRegistrationTests PCUICNatLiteralShape PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalSound.

Definition ncf_field := tUp Sort.type1 Sort.type1
 (tUp Sort.type1 Sort.type1 nr_Nat).
Definition ncf_arg :=
 {| decl_name := nr_arg.(decl_name); decl_body := None;
    decl_type := ncf_field; decl_sort := Sort.type1 |}.
Definition ncf_succ := nr_ctor "succ" [ncf_arg]
 (tProd nr_arg.(decl_name) Sort.type1 Sort.type1 ncf_field nr_Nat) 1.
Definition ncf_body := nr_body "Nat" [nr_zero;ncf_succ] (Some IntoAny).
Definition ncf_decl := nr_block ncf_body.
Definition ncf_env :=
 (add_global_decl empty_global_env (nr_nat,InductiveDecl ncf_decl),Monomorphic_ctx).

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker}.

Lemma ncf_self_sorted Γ : wf_local ncf_env Γ ->
 typing ncf_env Γ nr_Nat (tSort Sort.type1).
Proof.
 intro local. change (typing ncf_env Γ (tInd (mkInd nr_nat 0) [] []) (tSort Sort.type1)).
 replace Sort.type1 with (subst_instance [] ncf_body.(ind_sort)) by
   (cbn[ncf_body nr_body];apply closedu_subst_instance_univ;reflexivity).
 eapply type_Ind with (mdecl:=ncf_decl) (idecl:=ncf_body).
 - exact local.
 - split;[apply declared_minductive_from_gen;reflexivity|reflexivity].
 - reflexivity.
 - constructor.
Qed.

Example lifted_recursive_field_sorted :
 typing ncf_env [] ncf_field (tSort Sort.type1).
Proof.
 unfold ncf_field. apply type_Up.
 - apply type_Up.
   + apply ncf_self_sorted. constructor.
   + apply wf_sort_type1.
   + apply leq_sort_refl.
 - apply wf_sort_type1.
 - apply leq_sort_refl.
Qed.

Lemma ncf_field_domain :
 lift_typing typing ncf_env [] (j_vass_s nr_arg.(decl_name) ncf_field Sort.type1).
Proof.
 split;[exact tt|]. exists Sort.type1. split.
 - exact lifted_recursive_field_sorted.
 - constructor;split;reflexivity.
Qed.

Example lifted_recursive_context_wellformed : wf_local ncf_env [ncf_arg].
Proof. apply localenv_cons_abs;[constructor|exact ncf_field_domain]. Qed.

Example lifted_constructor_type_sorted :
 typing ncf_env [] ncf_succ.(cstr_type)
  (tSort (Sort.sort_of_product Sort.type1 Sort.type1)).
Proof.
 apply type_Prod.
 - exact ncf_field_domain.
 - apply ncf_self_sorted. exact lifted_recursive_context_wellformed.
Qed.

Lemma ncf_zero_typed : typing ncf_env [] (tConstruct (mkInd nr_nat 0) 0 [] []) nr_Nat.
Proof.
 eapply type_Construct with (mdecl:=ncf_decl) (idecl:=ncf_body) (cdecl:=nr_zero).
 - constructor.
 - split;[split;[apply declared_minductive_from_gen;reflexivity|reflexivity]|reflexivity].
 - reflexivity.
 - constructor.
Qed.

Example zero_fills_lifted_recursive_field :
 typing ncf_env [] (tConstruct (mkInd nr_nat 0) 0 [] []) ncf_field.
Proof.
 unfold ncf_field. apply type_Raise.
 - apply type_Raise.
   + exact ncf_zero_typed.
   + apply ncf_self_sorted. constructor.
   + apply wf_sort_type1.
   + apply leq_sort_refl.
 - apply type_Up.
   + apply ncf_self_sorted. constructor.
   + apply wf_sort_type1.
   + apply leq_sort_refl.
 - apply wf_sort_type1.
 - apply leq_sort_refl.
Qed.

Example lifted_successor_constructor_typed :
 typing ncf_env []
  (tConstruct (mkInd nr_nat 0) 1 [] [tConstruct (mkInd nr_nat 0) 0 [] []]) nr_Nat.
Proof.
 eapply type_Construct with (mdecl:=ncf_decl) (idecl:=ncf_body) (cdecl:=ncf_succ).
 - constructor.
 - split;[split;[apply declared_minductive_from_gen;reflexivity|reflexivity]|reflexivity].
 - reflexivity.
 - apply ctx_inst_ass.
   + rewrite closedu_subst_instance;[exact zero_fills_lifted_recursive_field|reflexivity].
   + constructor.
Qed.

(** This is the exact arity-disguised self used by the structural guard test.
    Unlike a boolean shape check, inversion rules out every typing derivation,
    in every environment and at every purported type. *)
Example arity_disguised_recursive_field_untypable Σ Γ X :
 typing Σ Γ (tUpA nr_Nat Sort.type1 nr_Nat) X -> False.
Proof.
 intro typed.
 destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
  as [na [sA [sB [A [B [s [sT [sU [shape _]]]]]]]]].
 discriminate shape.
Qed.
End Typing.
