(* Distributed under the terms of the MIT license. *)
(** Follow the finite opening certificate, retaining its certified reductions.
    No reduction search, fuel, normalization or accessibility premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTransport PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import NestedGenericPositivity NestedGenericExpansion NestedPositivityExpansion.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Fixpoint material_field_term owner ui f :=
 match f with
 | nef_closed t => t
 | nef_recursive i args => tInd (mkInd owner i) ui args
 | nef_active ind u args => tInd ind u args
 | nef_product na sa sb A B => tProd na sa sb A (material_field_term owner ui B)
 | nef_open ind u args _ _ => tInd ind u args
 | nef_up s s' A => tUp s s' (material_field_term owner ui A)
 | nef_upA T s' A => tUpA T s' (material_field_term owner ui A)
 end.
Fixpoint material_constructor_term owner ui marker u c :=
 match c with
 | nec_result args => tInd marker u args
 | nec_field na sa sb A B => tProd na sa sb (material_field_term owner ui A)
     (material_constructor_term owner ui marker u B)
 end.
(** Binder reduction extended with a congruence through explicit lifts: the
    material term keeps every lift of the source, since removing a lift
    changes the sort of a field type and is not a conversion. *)
Inductive material_reduction (Σ:global_env_ext) : context -> term -> term -> Type :=
| mr_binder Γ t u : nested_binder_reduction Σ Γ t u -> material_reduction Σ Γ t u
| mr_up Γ s s' A A' : material_reduction Σ Γ A A' ->
 material_reduction Σ Γ (tUp s s' A) (tUp s s' A')
| mr_upA Γ T s' f f' : material_reduction Σ Γ f f' ->
 material_reduction Σ Γ (tUpA T s' f) (tUpA T s' f')
| mr_product Γ na sa sb A A' B B' :
 material_reduction Σ Γ A A' ->
 material_reduction Σ (vass na sa A::Γ) B B' ->
 material_reduction Σ Γ (tProd na sa sb A B) (tProd na sa sb A' B')
| mr_trans Γ t u v : material_reduction Σ Γ t u ->
 material_reduction Σ Γ u v -> material_reduction Σ Γ t v.
Lemma material_reduction_closed {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} Γ t u
 (reduced : material_reduction Σ Γ t u) : forall k, closedn k t -> closedn k u.
Proof.
 induction reduced; intros k closed.
 - eapply nested_binder_reduction_closed; eassumption.
 - cbn in closed |- *. now apply IHreduced.
 - cbn in closed |- *. apply andb_and in closed as [arity body].
   apply andb_and. split; [exact arity|now apply IHreduced].
 - cbn in closed |- *. apply andb_and in closed as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - apply IHreduced2. now apply IHreduced1.
Qed.
Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
 (owner : kername) (md : mutual_inductive_body)
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type).
Fixpoint material_field_reduction heads Γ t f
 (expanded : generic_field_expansion_using abstracts Σ owner md heads Γ t f) {struct expanded} :
 material_reduction Σ Γ t (material_field_term owner (abstract_ind_instance md) f)
with material_constructor_reduction heads Γ marker u t c
 (expanded : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct expanded} :
 material_reduction Σ Γ t (material_constructor_term owner (abstract_ind_instance md) marker u c).
Proof.
 - destruct expanded; cbn.
   + apply mr_binder, nbr_head. constructor.
   + apply mr_binder, nbr_head. constructor.
   + apply mr_binder, nbr_head. constructor.
   + apply mr_product; [apply mr_binder, nbr_head; constructor|]. eapply material_field_reduction; eassumption.
   + eapply mr_trans; [apply mr_binder, nbr_head; eapply pos_red_step; [apply pos_zeta|constructor]|].
     eapply material_field_reduction; eassumption.
   + eapply mr_trans; [apply mr_binder, nbr_head; eassumption|].
     eapply material_field_reduction; eassumption.
   + apply mr_binder, nbr_head. constructor.
   + apply mr_up. eapply material_field_reduction; eassumption.
   + apply mr_upA. eapply material_field_reduction; eassumption.
 - destruct expanded; cbn.
   + apply mr_binder, nbr_head. constructor.
   + apply mr_product; [eapply material_field_reduction|eapply material_constructor_reduction]; eassumption.
   + eapply mr_trans; [apply mr_binder, nbr_head; eapply pos_red_step; [apply pos_zeta|constructor]|].
     eapply material_constructor_reduction; eassumption.
   + eapply mr_trans; [apply mr_binder, nbr_head; eassumption|].
     eapply material_constructor_reduction; eassumption.
Defined.
(** The generic relation only uses the length of its local context. *)
Fixpoint generic_field_context heads Γ t
 (positive : generic_positive_argument_using abstracts Σ owner md heads Γ t) {struct positive} :
 forall Δ, #|Γ| = #|Δ| -> generic_positive_argument_using abstracts Σ owner md heads Δ t
with generic_container_context heads Γ marker u t
 (positive : generic_positive_container_using abstracts Σ owner md heads Γ marker u t) {struct positive} :
 forall Δ, #|Γ| = #|Δ| -> generic_positive_container_using abstracts Σ owner md heads Δ marker u t.
Proof.
 - destruct positive as [heads Γ t absent | heads Γ args ind body count absent current |
     heads Γ na sA sB A B absent positive | heads Γ na s b A B T positive |
     heads Γ t reduct reduced positive | heads Γ ind u args active absent |
     heads Γ ind u args container body nrec selected declared single indices zero foreign
       parameters prefix arity suffix scoped missing different fresh args_fresh constructors |
     heads Γ s s' A positive | heads Γ T s' A positive]; intros Δ size.
   + apply gpa_closed. eapply nested_no_block_occ_context; eassumption.
   + eapply gpa_recursive; [exact count| |exact current]. eapply All_impl; [eassumption|intros ? ?; eapply nested_no_block_occ_context; eassumption].
   + apply gpa_product; [eapply nested_no_block_occ_context; eassumption|].
     eapply generic_field_context; [exact positive|]. cbn. now rw size.
   + apply gpa_let. eapply generic_field_context; eassumption.
   + eapply gpa_reduction; [exact (positivity_reduction_context Σ Γ Δ _ _ reduced)|].
     eapply generic_field_context; eassumption.
   + eapply gpa_head; [exact active|]. eapply All_impl; [eassumption|intros ? ?; eapply nested_no_block_occ_context; eassumption].
   + eapply gpa_nested; try eassumption.
     * eapply All_impl; [eassumption|intros ? ?; eapply nested_no_block_occ_context; eassumption].
     * now rw -size.
     * revert constructors. generalize body.(ind_ctors). fix traverse 2.
       intros cds constructors. destruct constructors as [|cd cds [abstracted [abstraction positive]] tail].
       -- constructor.
       -- constructor; [|exact (traverse _ tail)]. exists abstracted. split; [exact abstraction|].
          eapply generic_container_context; eassumption.
   + apply gpa_up. eapply generic_field_context; eassumption.
   + apply gpa_upA. eapply generic_field_context; eassumption.
 - destruct positive as [heads Γ marker u args absent | heads Γ marker u na sA sB A B argument positive |
     heads Γ marker u na s b A B T positive | heads Γ marker u t reduct reduced positive]; intros Δ size.
   + apply gpc_conclusion. eapply All_impl; [eassumption|intros ? ?; eapply nested_no_block_occ_context; eassumption].
   + apply gpc_product.
     * eapply generic_field_context; eassumption.
     * eapply generic_container_context; [exact positive|]. cbn. now rw size.
   + apply gpc_let. eapply generic_container_context; eassumption.
   + eapply gpc_reduction; [exact (positivity_reduction_context Σ Γ Δ _ _ reduced)|].
     eapply generic_container_context; eassumption.
Defined.
(** Expansion retains the original positivity evidence, including canonical
    indices on freshly introduced symbolic heads. *)
Fixpoint generic_expansion_field_positive heads Γ t f
 (expanded : generic_field_expansion_using abstracts Σ owner md heads Γ t f) {struct expanded} :
 generic_positive_argument_using abstracts Σ owner md heads Γ t
with generic_expansion_constructor_positive heads Γ marker u t c
 (expanded : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct expanded} :
 generic_positive_container_using abstracts Σ owner md heads Γ marker u t.
Proof.
 - destruct expanded as [heads Γ t absent | heads Γ i args body found count absent |
     heads Γ ind u args active absent | heads Γ na sA sB A B selected absent field |
     heads Γ na s b A B T selected field | heads Γ t reduct selected reduction field |
     heads Γ ind u args container body nrec marker children declared single indices zero foreign
       parameters prefix arity suffix scoped missing different fresh args_fresh constructors marker_zero |
     heads Γ s s' A selected field | heads Γ T s' A selected field].
   + now apply gpa_closed.
   + eapply gpa_recursive; [exact count|exact absent|]. split; [reflexivity|exact found].
   + now apply gpa_head.
   + apply gpa_product; [exact absent|]. now apply generic_expansion_field_positive in field.
   + apply gpa_let. now apply generic_expansion_field_positive in field.
   + eapply gpa_reduction; [exact reduction|]. now apply generic_expansion_field_positive in field.
   + destruct marker as [name index]. cbn in marker_zero. subst index.
     eapply gpa_nested; try eassumption.
     assert (convert : forall cds children,
       All2 (fun cd child => ∑ abstracted,
         abstracts Σ ind (mkInd name 0) container body cd nrec abstracted *
         generic_container_expansion_using abstracts Σ owner md ((mkInd name 0,u)::heads) Γ
           (mkInd name 0) u
           (nested_generic_constructor_instance u nrec args container body abstracted) child)
         cds children ->
       All (fun cd => ∑ abstracted,
         abstracts Σ ind (mkInd name 0) container body cd nrec abstracted *
         generic_positive_container_using abstracts Σ owner md ((mkInd name 0,u)::heads) Γ
           (mkInd name 0) u
           (nested_generic_constructor_instance u nrec args container body abstracted)) cds).
     { fix fields 3. intros cds childs certificates.
       destruct certificates as [|cd child cds childs payload rest].
       - constructor.
       - destruct payload as [abstracted [abstraction expansion]].
         constructor; [|exact (fields _ _ rest)]. exists abstracted. split; [exact abstraction|].
         now apply generic_expansion_constructor_positive in expansion. }
     exact (convert _ _ constructors).
   + apply gpa_up. now apply generic_expansion_field_positive in field.
   + apply gpa_upA. now apply generic_expansion_field_positive in field.
 - destruct expanded as [heads Γ marker u args absent |
     heads Γ marker u na sA sB A B field rest domain codomain |
     heads Γ marker u na s b A B T selected tail |
     heads Γ marker u t reduct selected step tail].
   + now apply gpc_conclusion.
   + apply gpc_product; [now apply generic_expansion_field_positive in domain|
       now apply generic_expansion_constructor_positive in codomain].
   + apply gpc_let. now apply generic_expansion_constructor_positive in tail.
   + eapply gpc_reduction; [exact step|]. now apply generic_expansion_constructor_positive in tail.
Defined.
(** Positivity survives the certificate-guided materialization. *)
Fixpoint generic_material_field_positive heads Γ t f
 (expanded : generic_field_expansion_using abstracts Σ owner md heads Γ t f) {struct expanded} :
 generic_positive_argument_using abstracts Σ owner md heads Γ (material_field_term owner (abstract_ind_instance md) f)
with generic_material_constructor_positive heads Γ marker u t c
 (expanded : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct expanded} :
 generic_positive_container_using abstracts Σ owner md heads Γ marker u (material_constructor_term owner (abstract_ind_instance md) marker u c).
Proof.
 - destruct expanded as [heads Γ t absent | heads Γ i args body found count absent |
     heads Γ ind u args active absent | heads Γ na sA sB A B selected absent field |
     heads Γ na s b A B T selected field | heads Γ t reduct selected reduction field |
     heads Γ ind u args container body nrec marker children declared single indices zero foreign
       parameters prefix arity suffix scoped missing different fresh args_fresh constructors marker_zero |
     heads Γ s s' A selected field | heads Γ T s' A selected field]; cbn.
   + now apply gpa_closed.
   + eapply gpa_recursive; [exact count|exact absent|]. split; [reflexivity|exact found].
   + now apply gpa_head.
   + apply gpa_product; [exact absent|]. now apply generic_material_field_positive in field.
   + now apply generic_material_field_positive in field.
   + now apply generic_material_field_positive in field.
   + destruct marker as [name index]. cbn in marker_zero. subst index.
     eapply gpa_nested; try eassumption.
     assert (convert : forall cds cs,
       All2 (fun cd child => ∑ abstracted, abstracts Σ ind (mkInd name 0) container body cd nrec abstracted *
         generic_container_expansion_using abstracts Σ owner md ((mkInd name 0,u)::heads) Γ (mkInd name 0) u
           (nested_generic_constructor_instance u nrec args container body abstracted) child) cds cs ->
       All (fun cd => ∑ abstracted, abstracts Σ ind (mkInd name 0) container body cd nrec abstracted *
         generic_positive_container_using abstracts Σ owner md ((mkInd name 0,u)::heads) Γ (mkInd name 0) u
           (nested_generic_constructor_instance u nrec args container body abstracted)) cds).
     { fix fields 3. intros cds cs checked. destruct checked as [|cd child cds cs [abstracted [abstraction expansion]] rest].
       - constructor.
       - constructor; [|exact (fields _ _ rest)]. exists abstracted. split; [exact abstraction|].
         now apply generic_expansion_constructor_positive in expansion. }
     exact (convert _ _ constructors).
   + apply gpa_up. now apply generic_material_field_positive in field.
   + apply gpa_upA. now apply generic_material_field_positive in field.
 - destruct expanded as [heads Γ marker u args absent |
     heads Γ marker u na sA sB A B field rest field_ok rest_ok |
     heads Γ marker u na s b A B T selected rest_ok |
     heads Γ marker u t reduct selected reduction rest_ok]; cbn.
   + now apply gpc_conclusion.
   + apply gpc_product.
     * now apply generic_material_field_positive in field_ok.
     * eapply generic_container_context; [now apply generic_material_constructor_positive in rest_ok|reflexivity].
   + now apply generic_material_constructor_positive in rest_ok.
   + now apply generic_material_constructor_positive in rest_ok.
Defined.
(** The outer constructor relation likewise depends only on context length. *)
Fixpoint generic_outer_context result Γ t
 (positive : generic_positive_constructor_using abstracts Σ owner md result Γ t) {struct positive} :
 forall Δ, #|Γ| = #|Δ| -> generic_positive_constructor_using abstracts Σ owner md result Δ t.
Proof.
 destruct positive as [args absent | na sA sB A B field rest | na s b A B T rest]; intros Δ size.
 - apply gpc_outer_conclusion. eapply All_impl; [eassumption|intros ? ?; eapply nested_no_block_occ_context; eassumption].
 - apply gpc_outer_product.
   + eapply generic_field_context; eassumption.
   + eapply generic_outer_context; [exact rest|]. cbn. now rw size.
 - apply gpc_outer_let. eapply generic_outer_context; eassumption.
Defined.

(** An outer expansion produces an outer positivity certificate on the
    materialized constructor. *)
Fixpoint generic_material_outer_positive heads Γ marker u t c
 (expanded : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct expanded} :
 forall result, heads = [] -> marker = mkInd owner result -> u = abstract_ind_instance md ->
 generic_positive_constructor_using abstracts Σ owner md result Γ
   (material_constructor_term owner (abstract_ind_instance md) marker u c).
Proof.
 destruct expanded as [heads Γ marker u args absent |
     heads Γ marker u na sA sB A B field rest field_ok rest_ok |
     heads Γ marker u na s b A B T selected rest_ok |
     heads Γ marker u t reduct selected reduction rest_ok];
   intros result empty marker_eq universe_eq; subst heads marker u; cbn.
 - now apply gpc_outer_conclusion.
 - apply gpc_outer_product.
   + now apply generic_material_field_positive in field_ok.
   + eapply generic_outer_context.
     * eapply generic_material_outer_positive; [exact rest_ok|reflexivity|reflexivity|reflexivity].
     * reflexivity.
 - eapply generic_material_outer_positive; [exact rest_ok|reflexivity|reflexivity|reflexivity].
 - eapply generic_material_outer_positive; [exact rest_ok|reflexivity|reflexivity|reflexivity].
Defined.
End Certificates.
