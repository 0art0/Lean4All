(* Distributed under the terms of the MIT license. *)
(** Recover active auxiliary calls hidden by the owner-relative closed rule.
    Refinement preserves the exact material term and its finite source
    certificate. It does not declare arbitrary closed leaves simultaneously
    positive: a negative active occurrence remains a closed leaf. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedGenericExpansion
 NestedGenericMaterialReduction.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition active_headb (heads : list nesting_head) ind u :=
 existsb (fun h => (ind == h.1) && (u == h.2)) heads.
Definition active_absent (heads : list nesting_head) t :=
 forallb (fun h => no_ind_occ h.1.(inductive_mind) t) heads.
Lemma active_headb_spec heads ind u : active_headb heads ind u -> In (ind,u) heads.
Proof.
 unfold active_headb. intros checked. apply existsb_exists in checked.
 destruct checked as [[head instance] [present same]]. cbn in same.
 apply andb_prop in same as [same_ind same_instance].
 apply eqb_eq in same_ind. apply eqb_eq in same_instance. now subst.
Qed.
Fixpoint refine_active_closed heads t : nested_expanded_field :=
 match t with
 | tInd ind u args => if active_headb heads ind u then nef_active ind u args else nef_closed t
 | tProd na sa sb A B => if active_absent heads A
     then nef_product na sa sb A (refine_active_closed heads B) else nef_closed t
 | _ => nef_closed t
 end.
Lemma refine_active_closed_material owner ui heads t :
 material_field_term owner ui (refine_active_closed heads t) = t.
Proof.
 induction t; cbn; try reflexivity.
 - destruct (active_absent heads t1); cbn; [now rw IHt2|reflexivity].
 - match goal with |- context [active_headb heads ?ind ?inst] => destruct (active_headb heads ind inst); reflexivity end.
Qed.
Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
(** Kept transparent: downstream capture planning computes by inspecting
    these finite source certificates. *)
Lemma refine_active_closed_checked heads t : forall Γ,
 no_block_occ owner Γ t ->
 generic_field_expansion_using abstracts Σ owner md heads Γ t (refine_active_closed heads t).
Proof.
 induction t; intros Γ free; cbn; try (apply gfe_closed; exact free).
 - destruct (active_absent heads t1); [|apply gfe_closed; exact free].
   unfold no_block_occ in free. cbn in free.
   apply andb_prop in free as [closed absent].
   apply andb_prop in closed as [domain_scope body_scope].
   apply andb_prop in absent as [domain_free body_free].
   apply gfe_product.
   + unfold no_block_occ. now apply andb_true_intro.
   + apply IHt2. unfold no_block_occ. cbn. now apply andb_true_intro.
 - match goal with |- context [active_headb heads ?ind ?inst] => destruct (active_headb heads ind inst) eqn:active end; [|apply gfe_closed; exact free].
   apply gfe_active; [now apply active_headb_spec|].
   unfold no_block_occ in free. cbn in free.
   apply andb_prop in free as [closed absent].
   apply andb_prop in absent as [_ absent].
   induction args as [|a args ih]; [constructor|].
   apply andb_prop in closed as [scoped closed].
   apply andb_prop in absent as [free absent].
   constructor.
   + unfold no_block_occ. now apply andb_true_intro.
   + exact (ih closed absent).
Defined.
End Certificates.
Fixpoint refine_active_field heads f : nested_expanded_field :=
 match f with
 | nef_closed t => refine_active_closed heads t
 | nef_recursive i args => nef_recursive i args
 | nef_active ind u args => nef_active ind u args
 | nef_product na sa sb A B => nef_product na sa sb A (refine_active_field heads B)
 | nef_open ind u args marker children => nef_open ind u args marker
     (map (refine_active_constructor ((marker,u)::heads)) children)
 | nef_up s s' A => nef_up s s' (refine_active_field heads A)
 | nef_upA T s' A => nef_upA T s' (refine_active_field heads A)
 end
with refine_active_constructor heads c : nested_expanded_constructor :=
 match c with
 | nec_result args => nec_result args
 | nec_field na sa sb A B => nec_field na sa sb (refine_active_field heads A)
     (refine_active_constructor heads B)
 end.
Lemma refine_active_field_material owner ui heads f :
 material_field_term owner ui (refine_active_field heads f) = material_field_term owner ui f.
Proof.
 induction f; cbn; try reflexivity.
 - apply refine_active_closed_material.
 - now rw IHf.
 - now rw IHf.
 - now rw IHf.
Qed.
Lemma refine_active_constructor_material owner ui heads marker u c :
 material_constructor_term owner ui marker u (refine_active_constructor heads c) =
 material_constructor_term owner ui marker u c.
Proof.
 induction c; cbn; [reflexivity|]. now rw refine_active_field_material IHc.
Qed.
Section Expansion.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Fixpoint generic_refine_active_field heads Γ t f
 (checked : generic_field_expansion_using abstracts Σ owner md heads Γ t f) {struct checked} :
 generic_field_expansion_using abstracts Σ owner md heads Γ t (refine_active_field heads f)
with generic_refine_active_constructor heads Γ marker u t c
 (checked : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct checked} :
 generic_container_expansion_using abstracts Σ owner md heads Γ marker u t (refine_active_constructor heads c).
Proof.
 - destruct checked; cbn.
   + apply refine_active_closed_checked. assumption.
   + eapply gfe_recursive; eassumption.
   + eapply gfe_active; eassumption.
   + apply gfe_product; [assumption|eapply generic_refine_active_field; eassumption].
   + apply gfe_let. eapply generic_refine_active_field; eassumption.
   + eapply gfe_reduction; [eassumption|eapply generic_refine_active_field; eassumption].
   + eapply gfe_open; try eassumption.
     match goal with H : All2 _ _ children |- _ => revert H end.
     generalize body.(ind_ctors). generalize children. fix fields 3.
     intros kids cds evidence. destruct evidence as [|cd child cds kids [abstracted [abstraction expanded]] tail]; cbn; constructor.
     * exists abstracted. split; [exact abstraction|]. eapply generic_refine_active_constructor; exact expanded.
     * exact (fields _ _ tail).
   + apply gfe_up. eapply generic_refine_active_field; eassumption.
   + apply gfe_upA. eapply generic_refine_active_field; eassumption.
 - destruct checked; cbn.
   + apply gce_result. assumption.
   + apply gce_field; [eapply generic_refine_active_field|eapply generic_refine_active_constructor]; eassumption.
   + apply gce_let. eapply generic_refine_active_constructor; eassumption.
   + eapply gce_reduction; [eassumption|eapply generic_refine_active_constructor; eassumption].
Defined.
End Expansion.

(** Copy allocation depends only on opening nodes. Recovering a product spine
    or an active call neither inserts nor removes an opening. *)
From MetaRocq.SetModel Require Import NestedExpansionNumbering.
Lemma refine_active_closed_copy_count heads t :
 nested_field_copy_count (refine_active_closed heads t) = 0.
Proof.
 induction t; cbn; try reflexivity.
 - destruct (active_absent heads t1); cbn; [exact IHt2|reflexivity].
 - match goal with |- context [active_headb heads ?ind ?inst] => destruct (active_headb heads ind inst); reflexivity end.
Qed.
Fixpoint refine_active_field_copy_count heads f {struct f} :
 nested_field_copy_count (refine_active_field heads f) = nested_field_copy_count f
with refine_active_constructor_copy_count heads c {struct c} :
 nested_constructor_copy_count (refine_active_constructor heads c) = nested_constructor_copy_count c.
Proof.
 - destruct f; cbn; try reflexivity.
   + apply refine_active_closed_copy_count.
   + apply refine_active_field_copy_count.
   + f_equal. induction constructors as [|c cs IH]; cbn; [reflexivity|].
     now rw refine_active_constructor_copy_count IH.
   + apply refine_active_field_copy_count.
   + apply refine_active_field_copy_count.
 - destruct c; cbn; [reflexivity|]. now rw refine_active_field_copy_count refine_active_constructor_copy_count.
Qed.
