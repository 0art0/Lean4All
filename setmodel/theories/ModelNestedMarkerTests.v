(* Distributed under the terms of the MIT license. *)
(** The source family number and the full actual-argument list remain visible
    in the observation, so dropping a changing suffix cannot pass these tests. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedMarker NestedMutualSyntaxTests.
From Stdlib Require Import ssreflect.
Module ModelNestedMarkerTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedMarker.ModelNestedMarker Z NC.
Import L.
Set Default Goal Selector "!".
Definition nmk_owner := mkInd nm_source 2.
Definition nmk_marker := mkInd nm_target 0.
Definition nmk_g : genv :=
 {| g_const := fun _ _ _ => ∅;
    g_ind := fun ind _ _ args => ⟨tag ind.(inductive_ind);enc args⟩;
    g_ctor := fun _ _ _ _ _ => ∅; g_branch := fun _ _ _ _ _ _ => [] |}.
Definition nmk_fixed := [tRel 1].
Definition nmk_reducible := tLetIn nm_name Sort.type0 (tRel 1) (tSort Sort.type0) (tRel 0) (tSort Sort.type0).
Example nmk_reduced_prefix v A B :
 interp nmk_g v (scons B (scons A (fun _ => ∅)))
   (tInd nmk_owner [] [nmk_reducible;tRel 0]) ≡
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] nmk_fixed (scons B (scons A (fun _ => ∅))))
   v (scons B (scons A (fun _ => ∅))) (tInd nmk_marker [] [tRel 0]).
Proof. apply (nested_marker_recursive_semantics _ _ _ _ _ _ _ 1); [repeat constructor|reflexivity]. Qed.
Example nmk_keeps_residual v A B :
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] nmk_fixed (scons B (scons A (fun _ => ∅))))
   v (scons B (scons A (fun _ => ∅))) (tInd nmk_marker [] [tRel 0]) ≡ ⟨tag 2;enc [A;B]⟩.
Proof. reflexivity. Qed.
Example nmk_changed_residual v A B C :
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] nmk_fixed (scons B (scons A (fun _ => ∅))))
   v (scons C (fun _ => ∅)) (tInd nmk_marker [] [tRel 0]) ≡ ⟨tag 2;enc [A;C]⟩.
Proof. reflexivity. Qed.
Example nmk_matches_instance v A B :
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] nmk_fixed (scons B (scons A (fun _ => ∅))))
   v (scons B (scons A (fun _ => ∅)))
   (tInd nmk_marker (Instance.of_level_instance [Level.lzero]) [tRel 0]) ≡ ⟨tag 0;enc [B]⟩.
Proof. reflexivity. Qed.
Example nmk_matches_family v A B :
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] nmk_fixed (scons B (scons A (fun _ => ∅))))
   v (scons B (scons A (fun _ => ∅))) (tInd (mkInd nm_target 1) [] [tRel 0]) ≡ ⟨tag 1;enc [B]⟩.
Proof. reflexivity. Qed.
Example nmk_under_binder g v E local x t :
 interp (nested_marker_env g nmk_marker nmk_owner [] (map (lift0 1) nmk_fixed) (scons x E)) v local t ≡
 interp (nested_marker_env g nmk_marker nmk_owner [] nmk_fixed E) v local t.
Proof. apply nested_marker_under_binders_interpretation. intro i. reflexivity. Qed.
Example nmk_binder_keeps_capture v A B x :
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] (map (lift0 1) nmk_fixed)
   (scons x (scons B (scons A (fun _ => ∅)))))
   v (scons x (scons B (scons A (fun _ => ∅)))) (tInd nmk_marker [] [tRel 1]) ≡ ⟨tag 2;enc [A;B]⟩.
Proof. reflexivity. Qed.
End ModelNestedMarkerTests.
