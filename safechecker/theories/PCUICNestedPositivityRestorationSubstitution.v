(* Distributed under the terms of the MIT license. *)
(** Restoration respects lifting and substitution of marker-free values. The
    freshness restriction keeps retained annotation caches unchanged. Instantiating
    a smashed formal prefix gives exactly the selected actual prefix, including
    parameters with local definitions. Substitution by marker-containing values
    and arbitrary symbolic reduction simulation require separate arguments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed
 PCUICCaseInstantiation PCUICSigmaCalculus PCUICContextSubst PCUICCtxInst PCUICSubstitution PCUICUnivSubst.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityMarkerRestoration PCUICPositivityPreservation
 PCUICNestedPositivityRestorationUniverses.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_restoration_lift_parameters n k b parameters:
 map(fun t=>lift b 0(lift n k t))parameters=
 map(lift n(b+k))(map(lift b 0)parameters).
Proof.
 rw map_map. apply map_ext. intro t. rw permute_lift;[lia|]. now rw Nat.add_comm.
Qed.
Ltac restoration_lift_ih :=
 match goal with
 | ih:forall (n k:nat)(parameters:list term), _ |- _ =lift ?n ?k(nested_restore_marker _ _ ?parameters ?body)=>
   let result:=fresh "result" in pose proof(ih n k parameters)as result;
   rw ?map_map in result;exact result
 end.
Lemma nested_restore_marker_lift marker owner t:
 forall n k parameters,
 nested_restore_marker marker owner(map(lift n k)parameters)(lift n k t)=
 lift n k(nested_restore_marker marker owner parameters t).
Proof.
 induction t using term_forall_list_ind;intros amount cutoff parameters;cbn;
 unfold map_def,map_branch,map_predicate in *;cbn in *;
 rw ?map_map ?length_map ?nested_restoration_lift_parameters;
 try solve[solve_all;repeat progress(f_equal;solve_all);try restoration_lift_ih].
 - assert(mapped:map(fun x=>nested_restore_marker marker owner(map(lift amount cutoff)parameters)(lift amount cutoff x))args
      =map(fun x=>lift amount cutoff(nested_restore_marker marker owner parameters x))args).
   { apply map_ext_in. intros x member. destruct(All_In _ _ _ member X)as[ih]. apply ih. }
   destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map mapped;reflexivity.
 - unfold map_predicate_k,map_branch_k in *. cbn in *. destruct p;cbn in *;f_equal;solve_all;f_equal;solve_all;cbn in *;
   rw ?length_map ?nested_restoration_lift_parameters;try solve[eauto];try restoration_lift_ih.
Qed.

Lemma nested_restoration_substitution_parameters values k b parameters:
 map(fun t=>lift b 0(subst values k t))parameters=
 map(subst values(b+k))(map(lift b 0)parameters).
Proof.
 rw map_map. apply map_ext. intro t. rw commut_lift_subst_rec;[lia|]. now rw Nat.add_comm.
Qed.
Ltac restoration_substitution_ih :=
 match goal with
 | ih:forall (values:list term)(k:nat)(parameters:list term), _ |- _ =subst ?values ?k(nested_restore_marker _ _ ?parameters ?body)=>
   let result:=fresh "result" in pose proof(ih values k parameters)as result;
   rw ?map_map in result;apply result;assumption
 end.
Lemma nested_restore_marker_substitution marker owner t:
 forall values k parameters,
 All(no_ind_occ marker.(inductive_mind))values ->
 nested_restore_marker marker owner(map(subst values k)parameters)(subst values k t)=
 subst values k(nested_restore_marker marker owner parameters t).
Proof.
 induction t using term_forall_list_ind;intros values cutoff parameters free;cbn;
 unfold map_def,map_branch,map_predicate in *;cbn in *;
 rw ?map_map ?length_map ?nested_restoration_substitution_parameters;
 try solve[solve_all;repeat progress(f_equal;solve_all);try restoration_substitution_ih].
 - destruct(leb cutoff n);cbn;[|reflexivity].
   destruct(nth_error values(n-cutoff))as[value|]eqn:selected;cbn;[|reflexivity].
   apply nested_restore_marker_absent. rw no_ind_occ_lift.
   exact(nth_error_all selected free).
 - assert(mapped:map(fun x=>nested_restore_marker marker owner(map(subst values cutoff)parameters)(subst values cutoff x))args
      =map(fun x=>subst values cutoff(nested_restore_marker marker owner parameters x))args).
   { apply map_ext_in. intros x member. destruct(All_In _ _ _ member X)as[ih]. now apply ih. }
   destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map mapped;reflexivity.
 - unfold map_predicate_k,map_branch_k in *. cbn in *. destruct p;cbn in *;
   f_equal;solve_all;f_equal;solve_all;cbn in *;
   rw ?length_map ?nested_restoration_substitution_parameters;try solve[eauto];try restoration_substitution_ih.
Qed.

Lemma nested_restore_marker_constructor_instance marker owner parameters output u actual
 (free:All(no_ind_occ marker.(inductive_mind))actual):
 nested_restore_marker marker owner(map(nested_constructor_instance u actual)parameters)
   (nested_constructor_instance u actual output)=
 nested_constructor_instance u actual(nested_restore_marker marker owner parameters output).
Proof.
 unfold nested_constructor_instance. rw -map_map nested_restore_marker_substitution;
 [now apply All_rev|]. now rw nested_restore_marker_instance.
Qed.
Lemma nested_restoration_actual_prefix u actual parameters nrec
 (count:#|actual|=context_assumptions parameters):
 map(nested_constructor_instance u actual)(firstn nrec(to_extended_list(smash_context [] parameters)))=
 firstn nrec actual.
Proof.
 unfold nested_constructor_instance,to_extended_list. rw -map_map -firstn_map.
 rw PCUICUnivSubst.map_subst_instance_to_extended_list_k -firstn_map.
 f_equal. apply context_subst_subst_to_extended_list_k.
 apply context_subst_assumption_context;[apply assumption_context_smash_nil|].
 rw smash_context_length. cbn. lia.
Qed.
Theorem nested_restore_marker_actual_instance marker owner parameters output u actual nrec
 (count:#|actual|=context_assumptions parameters)
 (free:All(no_ind_occ marker.(inductive_mind))actual):
 nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance u actual output)=
 nested_constructor_instance u actual
   (nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] parameters)))output).
Proof.
 rw -(nested_restoration_actual_prefix u actual parameters nrec count).
 now apply nested_restore_marker_constructor_instance.
Qed.
