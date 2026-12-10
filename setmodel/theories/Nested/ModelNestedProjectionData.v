(* Distributed under the terms of the MIT license. *)
(** Primitive projections of nonrecursive fields factor through constructor
    data. Recursive children and unused captures need not be retained as
    auxiliary indices. This is a semantic reconstruction calculation, not
    typing strengthening or a general dependency-erasure claim. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelRelBlock.
From MetaRocq.SetModel Require Import GuardInst.
Module ModelNestedProjectionData (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelRelBlock.ModelRelBlock Z C.
Import L.
Set Default Goal Selector "!".
Fixpoint projection_data_field kn (T : context) (p : nat) : bool :=
 match T with
 | [] => false
 | d :: tail => match d.(decl_body) with
   | Some _ => projection_data_field kn tail p
   | None => match p with
     | 0 => no_ind_occ kn d.(decl_type)
     | S k => projection_data_field kn tail k end
   end
 end.
Lemma projection_data_bound kn T p : projection_data_field kn T p -> p < context_assumptions T.
Proof.
 induction T as [|d T IH] in p |- *; cbn; [discriminate|].
 destruct d as [na [b|] A s]; cbn.
 - apply IH.
 - destruct p; cbn; intro present; [lia|specialize (IH _ present);lia].
Qed.
Lemma projection_merge_field kn g w T p E bs children q :
 projection_data_field kn T p ->
 List.nth p (merge kn g w T E bs children q) ∅ ≡ List.nth p bs ∅.
Proof.
 induction T as [|d T IH] in p,E,bs,q |- *; cbn; [discriminate|].
 destruct d as [na [b|] A s]; cbn.
 - exact (IH p _ bs (S q)).
 - destruct p as [|p]; cbn.
   + intro absent. rw absent. destruct bs; reflexivity.
   + intro present. destruct bs; cbn.
     * have tail := IH p (scons ∅ E) [] (S q) present. destruct p; exact tail.
     * exact (IH p _ _ (S q) present).
Qed.
Definition reconstructed_record kn g w T E bs children q k :=
 ⟨tag k;enc (merge kn g w T E bs children q)⟩.
Lemma projection_reconstructed_data kn g w T p E bs children q k :
 projection_data_field kn T p ->
 dnth p (psnd (reconstructed_record kn g w T E bs children q k)) ≡ List.nth p bs ∅.
Proof.
 intro present. unfold reconstructed_record.
 refine (trans (fequal (dnth p) (psnd_pair _ _)) _).
 refine (trans (dnth_enc _ _ _) (projection_merge_field _ _ _ _ _ _ _ _ _ present)).
 rw merge_length. exact (projection_data_bound _ _ _ present).
Qed.
Theorem projection_recursive_children_independent kn g w T p E bs h h' q k :
 projection_data_field kn T p ->
 dnth p (psnd (reconstructed_record kn g w T E bs h q k)) ≡
 dnth p (psnd (reconstructed_record kn g w T E bs h' q k)).
Proof.
 intro present. exact (trans (projection_reconstructed_data _ _ _ _ _ _ _ _ _ _ present)
   (sym (projection_reconstructed_data _ _ _ _ _ _ _ _ _ _ present))).
Qed.
(** The field selector counts assumptions, skipping local definitions. *)
Fixpoint telescope_assumption_type (T : context) (p : nat) : option term :=
 match T with
 | [] => None
 | d :: tail => match d.(decl_body) with
   | Some _ => telescope_assumption_type tail p
   | None => match p with 0 => Some d.(decl_type) | S k => telescope_assumption_type tail k end
   end
 end.
Lemma sort_projection_data kn T p s : telescope_assumption_type T p = Some (tSort s) ->
 projection_data_field kn T p.
Proof.
 induction T as [|[na [b|] A r] T IH] in p |- *; cbn; try discriminate.
 - apply IH.
 - destruct p; cbn; intro found; [inversion found;reflexivity|exact (IH _ found)].
Qed.
Lemma telescope_sort_data_small g w T p s E bs :
 telescope_assumption_type T p = Some (tSort s) -> tsat g w T E bs ->
 List.nth p bs ∅ ∈ interp_sort w s.
Proof.
 induction T as [|[na [b|] A r] T IH] in p,E,bs |- *; cbn; try discriminate.
 - intros found ready. exact (IH _ _ _ found ready).
 - destruct p; cbn; intros found [head tail].
   + inversion found; subst A. destruct bs; exact head.
   + destruct bs; cbn.
     * have ready := IH p (scons ∅ E) [] found tail. destruct p; exact ready.
     * exact (IH _ _ _ found tail).
Qed.
Theorem reconstructed_type_observation_bound kn g w T p s E bs children q k :
 telescope_assumption_type T p = Some (tSort s) -> tsat g w T E bs ->
 dnth p (psnd (reconstructed_record kn g w T E bs children q k)) ∈ interp_sort w s.
Proof.
 intros found ready. have absent := sort_projection_data kn T p s found.
 exact (transpS (fun x => x ∈ interp_sort w s)
   (sym (projection_reconstructed_data _ _ _ _ _ _ _ _ _ _ absent))
   (telescope_sort_data_small _ _ _ _ _ _ _ found ready)).
Qed.
End ModelNestedProjectionData.
