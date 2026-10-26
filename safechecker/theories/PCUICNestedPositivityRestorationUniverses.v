(* Distributed under the terms of the MIT license. *)
(** Restoring a marker commutes with universe instantiation when its omitted
    parameter prefix is instantiated as well, including every binder and cache
    retained by restoration. This equation is structural and needs no typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityMarkerRestoration.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_restoration_instance_parameters instance parameters n:
 map(subst_instance instance)(map(lift n 0)parameters)=
 map(lift n 0)(map(subst_instance instance)parameters).
Proof. rw !map_map. apply map_ext. intro t. apply subst_instance_lift. Qed.
Lemma nested_restoration_instance_parameters_comp instance parameters n:
 map(fun t=>lift n 0(subst_instance instance t))parameters=
 map(subst_instance instance)(map(lift n 0)parameters).
Proof. rw !map_map. apply map_ext. intro t. symmetry. apply subst_instance_lift. Qed.
Lemma nested_restore_marker_instance marker owner t:
 forall instance parameters,
 nested_restore_marker marker owner(map(subst_instance instance)parameters)(subst_instance instance t)=
 subst_instance instance(nested_restore_marker marker owner parameters t).
Proof.
 induction t using term_forall_list_ind;intros instance parameters;cbn;
 unfold map_def,map_branch,map_predicate in *;cbn in *;
 rw ?map_map ?length_map;try solve[solve_all;repeat progress(f_equal;solve_all);
   try now rw -nested_restoration_instance_parameters].
 all: try solve[destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map;f_equal;solve_all].
 all: try solve[destruct p as[tag primitive];destruct tag;cbn in *;try reflexivity;
   destruct primitive;cbn in *;solve_all;repeat progress(f_equal;solve_all)].
 all: unfold map_def_su in *;cbn in *;
   rw ?nested_restoration_instance_parameters_comp;
   try solve[solve_all;repeat progress(f_equal;solve_all)].
 all: try solve[f_equal;eauto].
 - assert(mapped:map(fun x=>nested_restore_marker marker owner(map(subst_instance instance)parameters)(subst_instance instance x))args
      =map(fun x=>subst_instance instance(nested_restore_marker marker owner parameters x))args).
   { apply map_ext_in. intros x member. destruct(All_In _ _ _ member X)as[ih]. apply ih. }
   destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map mapped;reflexivity.
 - destruct p;cbn in *;f_equal;solve_all;f_equal;solve_all;cbn in *;
     rw ?nested_restoration_instance_parameters_comp;try solve[eauto].
   all: match goal with
   | ih:forall (u:Instance.t)(values:list term), _ |- _ = subst_instance ?u (nested_restore_marker _ _ (map(lift ?n 0)?values)?body) =>
      let result:=fresh "result" in
      pose proof(ih u(map(lift n 0)values))as result;
      rw map_map in result;exact result
   end.
 - f_equal. solve_all. unfold map_def_su in *. cbn in *. f_equal;try solve[eauto].
   all: match goal with
   | ih:forall (u:Instance.t)(values:list term), _ |- _ = subst_instance ?u (nested_restore_marker _ _ (map(lift ?n 0)?values)?body) =>
      let result:=fresh "result" in
      pose proof(ih u(map(lift n 0)values))as result;
      rw map_map in result;exact result
   end.
 - f_equal. solve_all. unfold map_def_su in *. cbn in *. f_equal;try solve[eauto].
   all: match goal with
   | ih:forall (u:Instance.t)(values:list term), _ |- _ = subst_instance ?u (nested_restore_marker _ _ (map(lift ?n 0)?values)?body) =>
      let result:=fresh "result" in
      pose proof(ih u(map(lift n 0)values))as result;
      rw map_map in result;exact result
   end.
Qed.
