(* Distributed under the terms of the MIT license. *)
(** Positivity is preserved by selected head reductions and their compatible
    closure through product and lambda binders, including composition. Context
    transport handles changed domains without typing symbolic fields. The
    relation does not descend inside inductive arguments or annotation caches. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce PCUICNestedPositivityAbsenceReduction
 PCUICNestedPositivityPreservation PCUICNestedPositivityContextTransport PCUICPositivitySkeleton.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_absent_product_parts kn Γ na sa sb A B :
 no_block_occ kn Γ(tProd na sa sb A B) ->
 no_block_occ kn Γ A * no_block_occ kn(vass na sa A::Γ)B.
Proof.
 unfold no_block_occ. cbn. intro absent. repeat rtoProp. split; apply andb_and; split; assumption.
Qed.
Section Inversion.
Context {cf:checker_flags}(Σ:global_env_ext) (kn:kername)(md:mutual_inductive_body).
Lemma nested_positive_argument_product_inv heads Γ t
 (positive:nested_positive_argument Σ kn md heads Γ t) :
 forall na sa sb A B, t=tProd na sa sb A B ->
 no_block_occ kn Γ A * nested_positive_argument Σ kn md heads(vass na sa A::Γ)B.
Proof.
 revert heads Γ t positive. fix invert 4.
 intros heads Γ t positive na sa sb A B same.
 destruct positive as [heads Γ t absent|heads Γ args ind body count absent current|
 heads Γ na0 sa0 sb0 A0 B0 absent positive|heads Γ na0 s b A0 B0 T positive|
 heads Γ t reduct reduced positive|heads Γ ind u args active absent|
 heads Γ ind u args container body nrec declared singleton independent zero foreign parameters bound count absent closed fields];
 try discriminate same.
 - subst t. destruct(nested_absent_product_parts _ _ _ _ _ _ _ absent) as [domain body].
   split; [exact domain|now apply npa_closed].
 - inversion same; subst. split; assumption.
 - change(positivity_reduction Σ Γ t reduct) in reduced.
   destruct reduced as [t|t middle reduct step rest].
   + exact(invert _ _ _ positive _ _ _ _ _ same).
   + rw same in step. exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
Lemma nested_positive_container_product_inv heads Γ marker u t
 (positive:nested_positive_container Σ kn md heads Γ marker u t) :
 forall na sa sb A B, t=tProd na sa sb A B ->
 nested_positive_argument Σ kn md heads Γ A *
 nested_positive_container Σ kn md heads(vass na sa A::Γ)marker u B.
Proof.
 revert heads Γ marker u t positive. fix invert 6.
 intros heads Γ marker u t positive na sa sb A B same.
 destruct positive as [heads Γ marker u args absent|
 heads Γ marker u na0 sa0 sb0 A0 B0 domain body|
 heads Γ marker u na0 s b A0 B0 T positive|
 heads Γ marker u t reduct reduced positive]; try discriminate same.
 - inversion same; subst. split; assumption.
 - change(positivity_reduction Σ Γ t reduct) in reduced.
   destruct reduced as [t|t middle reduct step rest].
   + exact(invert _ _ _ _ _ positive _ _ _ _ _ same).
   + rw same in step. exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
End Inversion.

Section LambdaInversions.
Context {cf:checker_flags}(Σ:global_env_ext)(kn:kername)(md:mutual_inductive_body).
Lemma nested_positive_argument_lambda_absent : forall heads Γ t,
 nested_positive_argument Σ kn md heads Γ t ->
 forall na sa sb A B b, t=tLambda na sa sb A B b -> no_block_occ kn Γ t.
Proof.
 fix invert 4. intros heads Γ t positive na sa sb A B b same.
 destruct positive as [heads Γ t absent|heads Γ args ind body count absent current|
 heads Γ na0 sa0 sb0 A0 B0 absent positive|heads Γ na0 s value A0 B0 T positive|
 heads Γ t reduct reduced positive|heads Γ ind u args active absent|
 heads Γ ind u args container body nrec declared singleton independent zero foreign parameters bound count absent closed fields];
 try discriminate same.
 - exact absent.
 - change(positivity_reduction Σ Γ t reduct) in reduced. destruct reduced as [t|t middle reduct step rest].
   + exact(invert _ _ _ positive _ _ _ _ _ _ same).
   + rw same in step. exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
Lemma nested_positive_container_not_lambda : forall heads Γ marker u t,
 nested_positive_container Σ kn md heads Γ marker u t ->
 forall na sa sb A B b, t=tLambda na sa sb A B b -> False.
Proof.
 fix invert 6. intros heads Γ marker u t positive na sa sb A B b same.
 destruct positive as [heads Γ marker u args absent|
 heads Γ marker u na0 sa0 sb0 A0 B0 domain body|
 heads Γ marker u na0 s value A0 B0 T positive|
 heads Γ marker u t reduct reduced positive]; try discriminate same.
 change(positivity_reduction Σ Γ t reduct) in reduced. destruct reduced as [t|t middle reduct step rest].
 - exact(invert _ _ _ _ _ positive _ _ _ _ _ _ same).
 - rw same in step. exact(@step_shape Σ Γ _ _ step).
Qed.
End LambdaInversions.

(** Compatible closure through product domains/codomains and lambda
    domains/bodies. Lambda codomain caches stay fixed, matching abstraction's
    traversal. Composition allows repeated normalization under nested binders. *)
Inductive nested_binder_reduction (Σ:global_env_ext) : context -> term -> term -> Type :=
| nbr_head Γ t u : positivity_reduction Σ Γ t u -> nested_binder_reduction Σ Γ t u
| nbr_product Γ na sa sb A A' B B' :
 nested_binder_reduction Σ Γ A A' ->
 nested_binder_reduction Σ(vass na sa A::Γ)B B' ->
 nested_binder_reduction Σ Γ(tProd na sa sb A B)(tProd na sa sb A' B')
| nbr_lambda Γ na sa sb A A' B b b' :
 nested_binder_reduction Σ Γ A A' ->
 nested_binder_reduction Σ(vass na sa A::Γ)b b' ->
 nested_binder_reduction Σ Γ(tLambda na sa sb A B b)(tLambda na sa sb A' B b')
| nbr_trans Γ t u v : nested_binder_reduction Σ Γ t u ->
 nested_binder_reduction Σ Γ u v -> nested_binder_reduction Σ Γ t v.
Section Compatible.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(kn:kername)(md:mutual_inductive_body)
 (fresh:lookup_env Σ kn=None).
Lemma nested_binder_reduction_closed Γ t u
 (reduced:nested_binder_reduction Σ Γ t u) : forall k, closedn k t -> closedn k u.
Proof.
 induction reduced; intros k closed.
 - eapply positivity_reduction_closed; eassumption.
 - cbn in closed |- *. apply andb_and in closed as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - cbn in closed |- *. apply andb_and in closed as [parts body].
   apply andb_and in parts as [domain codomain].
   apply andb_and; split; [apply andb_and; split; [now apply IHreduced1|exact codomain]|now apply IHreduced2].
 - apply IHreduced2. now apply IHreduced1.
Qed.
(** Binder reduction never introduces an occurrence of an undeclared name
    (unfolding only exposes declared constants). *)
Lemma nested_no_ind_occ_binder_reduction name (missing:lookup_env Σ name=None) Γ t u
 (reduced:nested_binder_reduction Σ Γ t u) : no_ind_occ name t -> no_ind_occ name u.
Proof.
 induction reduced; intro absent.
 - eapply (nested_no_ind_occ_reduction wfΣ name missing); eassumption.
 - cbn in absent |- *. apply andb_and in absent as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - cbn in absent |- *. apply andb_and in absent as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - apply IHreduced2. now apply IHreduced1.
Qed.
Lemma nested_binder_reduction_absent Γ t u
 (reduced:nested_binder_reduction Σ Γ t u) : no_ind_occ kn t -> no_ind_occ kn u.
Proof. exact (nested_no_ind_occ_binder_reduction kn fresh Γ t u reduced). Qed.
Lemma nested_binder_reduction_block_absent Γ t u
 (reduced:nested_binder_reduction Σ Γ t u) : no_block_occ kn Γ t -> no_block_occ kn Γ u.
Proof.
 unfold no_block_occ. intro absent. apply andb_and in absent as [closed free].
 apply andb_and; split; [eapply nested_binder_reduction_closed|eapply nested_binder_reduction_absent]; eassumption.
Qed.
Theorem nested_positive_argument_binders Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall heads, nested_positive_argument Σ kn md heads Γ t -> nested_positive_argument Σ kn md heads Γ u.
Proof.
 induction reduced; intros heads positive.
 - eapply nested_positive_argument_reduction; eassumption.
 - destruct(nested_positive_argument_product_inv Σ kn md _ _ _ positive _ _ _ _ _ eq_refl)
   as [domain body]. apply npa_product.
   + eapply nested_binder_reduction_block_absent; eassumption.
   + eapply nested_positive_argument_context; [now apply IHreduced2|reflexivity|].
     constructor; [|apply nested_occurrence_context_refl]. intros name undeclared absent.
     cbn. eapply nested_no_ind_occ_binder_reduction; eassumption.
 - apply npa_closed. eapply nested_binder_reduction_block_absent.
   + apply nbr_lambda; eassumption.
   + eapply nested_positive_argument_lambda_absent; [exact positive|reflexivity].
 - apply IHreduced2. now apply IHreduced1.
Qed.
Theorem nested_positive_container_binders Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall heads marker instance, nested_positive_container Σ kn md heads Γ marker instance t ->
 nested_positive_container Σ kn md heads Γ marker instance u.
Proof.
 induction reduced; intros heads marker instance positive.
 - eapply nested_positive_container_reduction; eassumption.
 - destruct(nested_positive_container_product_inv Σ kn md _ _ _ _ _ positive _ _ _ _ _ eq_refl)
   as [domain body]. apply npc_product.
   + eapply nested_positive_argument_binders; eassumption.
   + eapply nested_positive_container_context; [now apply IHreduced2|reflexivity|].
     constructor; [|apply nested_occurrence_context_refl]. intros name undeclared absent.
     cbn. eapply nested_no_ind_occ_binder_reduction; eassumption.
 - exfalso. eapply nested_positive_container_not_lambda; [exact positive|reflexivity].
 - apply IHreduced2. now apply IHreduced1.
Qed.
Lemma nested_positive_constructor_product_inv i Γ t
 (positive:nested_positive_constructor Σ kn md i Γ t) :
 forall na sa sb A B, t=tProd na sa sb A B ->
 nested_positive_argument Σ kn md [] Γ A * nested_positive_constructor Σ kn md i(vass na sa A::Γ)B.
Proof. intros na sa sb A B same. destruct positive; inversion same; subst. split; assumption. Qed.
Theorem nested_positive_constructor_binders Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall i, nested_positive_constructor Σ kn md i Γ t -> nested_positive_constructor Σ kn md i Γ u.
Proof.
 induction reduced; intros i positive.
 - eapply nested_positive_constructor_reduction; eassumption.
 - destruct(nested_positive_constructor_product_inv _ _ _ positive _ _ _ _ _ eq_refl)
   as [domain body]. apply npc_outer_product.
   + eapply nested_positive_argument_binders; eassumption.
   + eapply nested_positive_constructor_context; [now apply IHreduced2|reflexivity|].
     constructor; [|apply nested_occurrence_context_refl]. intros name undeclared absent.
     cbn. eapply nested_no_ind_occ_binder_reduction; eassumption.
 - inversion positive.
 - apply IHreduced2. now apply IHreduced1.
Qed.
End Compatible.
