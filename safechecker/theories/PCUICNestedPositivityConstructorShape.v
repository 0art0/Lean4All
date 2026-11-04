(* Distributed under the terms of the MIT license. *)
(** Original constructor sources are product/let telescopes ending at their
    declared head. Abstraction, instantiation and positivity reduction preserve
    this shape, replacing the conclusion head by the selected marker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICCases PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce.
Local Open Scope type_scope.
Inductive nested_constructor_telescope (ind:inductive) : term -> Type :=
| nct_conclusion u args : nested_constructor_telescope ind (tInd ind u args)
| nct_product na sa sb A B : nested_constructor_telescope ind B ->
  nested_constructor_telescope ind (tProd na sa sb A B)
| nct_let na s b A B T : nested_constructor_telescope ind B ->
  nested_constructor_telescope ind (tLetIn na s b A B T).
Lemma nested_constructor_telescope_occurrence ind t :
 nested_constructor_telescope ind t -> no_ind_occ ind.(inductive_mind) t = false.
Proof.
 induction 1; cbn; [now rewrite eqb_refl| |]; now rewrite IHX, andb_false_r.
Qed.
Lemma nested_constructor_telescope_lift ind t n k :
 nested_constructor_telescope ind t -> nested_constructor_telescope ind (lift n k t).
Proof. intro shape; induction shape in k |- *; cbn; constructor; auto. Qed.
Lemma nested_constructor_telescope_subst ind t values k :
 nested_constructor_telescope ind t -> nested_constructor_telescope ind (subst values k t).
Proof. intro shape; induction shape in k |- *; cbn; constructor; auto. Qed.
Lemma nested_constructor_telescope_instance ind t u :
 nested_constructor_telescope ind t -> nested_constructor_telescope ind (subst_instance u t).
Proof. intro shape; induction shape; cbn; constructor; auto. Qed.
Lemma nested_constructor_telescope_step Σ Γ ind t result :
 nested_constructor_telescope ind t -> positivity_step Σ Γ t result -> nested_constructor_telescope ind result.
Proof.
 intros shape step. destruct shape.
 - exfalso; exact (step_shape Σ Γ _ _ step).
 - exfalso; exact (step_shape Σ Γ _ _ step).
 - rewrite (let_step_inv _ _ _ _ _ _ _ _ _ step).
   now apply nested_constructor_telescope_subst.
Qed.
Lemma nested_constructor_telescope_reduction Σ Γ ind t result :
 positivity_reduction Σ Γ t result -> nested_constructor_telescope ind t -> nested_constructor_telescope ind result.
Proof. induction 1; intro shape; [exact shape|]. apply IHX. eapply nested_constructor_telescope_step; eassumption. Qed.
Lemma nested_constructor_telescope_products ind Γ s t :
 nested_constructor_telescope ind t -> nested_constructor_telescope ind (it_mkProd_or_LetIn Γ s t).
Proof.
 induction Γ as [|[na body A sa] Γ ih] in s,t |- *; intro shape; [exact shape|].
 change (nested_constructor_telescope ind
   (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s)
    (mkProd_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s t))).
 apply ih. destruct body; constructor; exact shape.
Qed.
Lemma nested_constructor_source_telescope kn md body cd :
 nested_constructor_telescope (mkInd kn 0) (nested_constructor_source kn md body cd).
Proof.
 unfold nested_constructor_source, expand_lets,expand_lets_k.
 apply nested_constructor_telescope_subst, nested_constructor_telescope_lift,
  nested_constructor_telescope_products. apply nct_conclusion.
Qed.
Lemma nested_constructor_abstraction_telescope Σ owner marker u nrec parameters Γ source abstracted :
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source abstracted ->
 nested_constructor_telescope owner source -> nested_constructor_telescope marker abstracted.
Proof.
 intros checked. induction checked; intro shape.
 - pose proof (nested_constructor_telescope_occurrence _ _ shape) as occurs. congruence.
 - constructor.
 - inversion shape; subst. contradiction.
 - inversion shape; subst. constructor. now apply IHchecked2.
 - inversion shape.
 - apply IHchecked. eapply nested_constructor_telescope_reduction; eassumption.

 - inversion shape.
Qed.
Lemma nested_constructor_instance_telescope ind u args source :
 nested_constructor_telescope ind source -> nested_constructor_telescope ind (nested_constructor_instance u args source).
Proof.
 intro shape. unfold nested_constructor_instance.
 apply nested_constructor_telescope_subst, nested_constructor_telescope_instance; exact shape.
Qed.
