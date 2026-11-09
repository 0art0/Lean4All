(* Distributed under the terms of the MIT license. *)
(** Lift ancestor prefixes through constructor binders; extend them with a
    current copy's computed captures. Keys and target family numbers are kept. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICClosed PCUICOnFreeVars.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedHeadTranslation NestedHeadCaptureSupport
 NestedGenericHeadCaptures NestedCapturePruning NestedCaptureRenaming NestedExpansionNumbering.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition nested_lift_head_bindings k (bindings : nested_head_bindings) : nested_head_bindings :=
 map (fun entry => (entry.1,nested_lift_head_target k entry.2)) bindings.
Lemma nested_lift_head_roots k bindings :
 nested_head_capture_roots (nested_lift_head_bindings k bindings) =
 map (lift0 k) (nested_head_capture_roots bindings).
Proof.
 induction bindings as [|[head target] rest IH]; [reflexivity|].
 change (map (lift0 k) target.(nht_prefix) ++ nested_head_capture_roots (nested_lift_head_bindings k rest) =
   map (lift0 k) (target.(nht_prefix) ++ nested_head_capture_roots rest)).
 now rw map_app IH.
Qed.
Lemma nested_lift_head_scope n k bindings :
 forallb (closedn n) (nested_head_capture_roots bindings) ->
 forallb (closedn (n+k)) (nested_head_capture_roots (nested_lift_head_bindings k bindings)).
Proof.
 intro scoped. rw nested_lift_head_roots. apply All_forallb, All_map.
 eapply All_impl; [now apply forallb_All|]. intros t scope. now apply closedn_lift.
Qed.
Lemma nested_capture_arguments_scoped mask :
 forallb (closedn #|mask|) (nested_capture_arguments mask).
Proof.
 apply forallb_forall. intros t present.
 apply in_map_iff in present. destruct present as [i [<- inside]]. cbn. apply/Nat.ltb_lt.
 apply capture_selected_bound, capture_up_selected.
 apply in_rev in inside. apply in_seq in inside. lia.
Qed.
Lemma nested_self_binding_scope Γ roots protected mask copy target u external :
 capture_prune Γ roots protected = Some mask ->
 forallb (closedn #|Γ|) (nested_head_capture_roots external) ->
 forallb (closedn #|Γ|) (nested_head_capture_roots (generic_copy_head_bindings copy target u mask external)).
Proof.
 intros computed scoped. pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 move/andP: valid=> [/andP [dependencies _] _].
 change (forallb (closedn #|Γ|) (nested_capture_arguments mask ++ nested_head_capture_roots external)).
 rw forallb_app scoped andb_true_r -(capture_dependencies_length _ _ dependencies).
 apply nested_capture_arguments_scoped.
Qed.
Lemma nested_lift_head_lookup k bindings ind u :
 nested_head_lookup (nested_lift_head_bindings k bindings) ind u =
 option_map (nested_lift_head_target k) (nested_head_lookup bindings ind u).
Proof.
 induction bindings as [|[head value] rest IH]; cbn; [reflexivity|].
 destruct (eqb (ind,u) head); cbn; auto.
Qed.

Definition nested_original_head_bindings owner source_instance target target_instance count : nested_head_bindings :=
 map (fun i => ((mkInd owner i,source_instance),
   {| nht_inductive := mkInd target i; nht_instance := target_instance; nht_prefix := [] |})) (seq 0 count).
Lemma nested_original_head_roots owner source_instance target target_instance count :
 nested_head_capture_roots (nested_original_head_bindings owner source_instance target target_instance count) = [].
Proof.
 unfold nested_original_head_bindings. generalize (seq 0 count).
 intro indices. induction indices; cbn; auto.
Qed.

Definition nested_lexical_all_head {A} {P : A -> Type} {x xs} (checked : All P (x::xs)) : P x.
Proof. inversion checked; assumption. Defined.
Definition nested_lexical_all_tail {A} {P : A -> Type} {x xs} (checked : All P (x::xs)) : All P xs.
Proof. inversion checked; assumption. Defined.

Lemma nested_original_head_lookup owner source_instance target target_instance count i : i < count ->
 nested_head_lookup (nested_original_head_bindings owner source_instance target target_instance count)
   (mkInd owner i) source_instance =
 Some {| nht_inductive := mkInd target i; nht_instance := target_instance; nht_prefix := [] |}.
Proof.
 unfold nested_original_head_bindings.
 assert (lookup : forall count start i, start <= i < start+count ->
   nested_head_lookup (map (fun j => ((mkInd owner j,source_instance),
     {| nht_inductive := mkInd target j; nht_instance := target_instance; nht_prefix := [] |})) (seq start count))
     (mkInd owner i) source_instance =
   Some {| nht_inductive := mkInd target i; nht_instance := target_instance; nht_prefix := [] |}).
 { induction count0 as [|count0 IH]; intros start j bounds; [lia|]. cbn.
   destruct (eqb_spec (mkInd owner j,source_instance) (mkInd owner start,source_instance)) as [same|different].
   - inversion same; subst. reflexivity.
   - apply IH. assert (j <> start) by (intro equal; subst; contradiction). lia. }
 intro small. apply lookup. lia.
Qed.
Lemma nested_self_head_lookup copy target u mask external :
 nested_head_lookup (generic_copy_head_bindings copy target u mask external)
   copy.(nncopy_marker) copy.(nncopy_instance) =
 Some {| nht_inductive := target; nht_instance := u; nht_prefix := nested_capture_arguments mask |}.
Proof. cbn. now rw eqb_refl. Qed.
Lemma nested_ancestor_head_lookup copy target u mask external ind instance :
 (ind,instance) <> (copy.(nncopy_marker),copy.(nncopy_instance)) ->
 nested_head_lookup (generic_copy_head_bindings copy target u mask external) ind instance =
 nested_head_lookup external ind instance.
Proof.
 intro different. cbn.
 destruct (eqb_spec (ind,instance) (copy.(nncopy_marker),copy.(nncopy_instance))); congruence.
Qed.
