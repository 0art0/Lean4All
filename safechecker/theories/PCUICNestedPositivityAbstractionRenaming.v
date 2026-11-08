(* Distributed under the terms of the MIT license. *)
(** Original uniform parameters and constructor abstraction are preserved by
    swapping two undeclared names, modulo annotation caches. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICGuardSpecification PCUICAnnotationSkeleton PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton PCUICPositivityReduce
 PCUICNestedPositivityRenaming PCUICNestedPositivityMarkerReduction
 PCUICNestedPositivityAbstractionAnnotations TemplateNestedPositivityAbstractionReflection.
Local Open Scope type_scope.

Section FreshAbstraction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (left right : kername)
 (left_missing : lookup_env Σ left = None) (right_missing : lookup_env Σ right = None).
Let f := nested_swap_name left right.
Lemma nested_fresh_swap_up_reduct Γ Γ' a r :
 up_reduct Σ Γ a r ->
 ∑ r', up_reduct Σ Γ' (nested_map_names f a) r' * lift_erasure (nested_map_names f r) r'.
Proof.
 induction 1 as [a b red|s s' a b _ ih|a b c _ ih1 _ ih2].
 - destruct (nested_fresh_swap_reduction wfΣ left right left_missing right_missing Γ a b red)
     as [b' [reduces e]].
   exists b'. split; [apply up_reduct_red; eapply positivity_reduction_context; exact reduces|exact e].
 - destruct ih as [b' [red e]]. exists b'. split; [cbn; now apply up_reduct_peel|exact e].
 - destruct ih1 as [b1 [red1 e1]]. destruct ih2 as [c1 [red2 e2]].
   destruct (nested_up_reduct_erasure Σ Γ' Γ' _ _ red2 b1 e1) as [c2 [red3 e3]].
   exists c2. split; [eapply up_reduct_trans; eassumption|eapply lift_erasure_trans; eassumption].
Qed.

Lemma nested_fresh_swap_uniform Γ Γ' variables args :
 All2 (fun a p => ∑ r, up_reduct Σ Γ a r * up_of p r) args (map tRel variables) ->
 All2 (fun a p => ∑ r, up_reduct Σ Γ' a r * up_of p r) (map (nested_map_names f) args) (map tRel variables).
Proof.
 induction variables as [|n variables ih] in args |- *; intros checked;
 destruct args as [|a args]; try solve [inversion checked]; [constructor|].
 inversion checked as [|x y xs ys [r [head up]] tail]; subst. cbn.
 destruct (nested_fresh_swap_up_reduct Γ Γ' a r head) as [result [reduces same]].
 constructor; [|now apply ih].
 exists result. split; [exact reduces|].
 eapply nested_up_of_erasure; [|exact same].
 clear -up. induction up; cbn; constructor; assumption.
Qed.

Variables owner marker : inductive.
Variable u : Instance.t.
Variable nrec : nat.
Hypothesis owner_fixed : f owner.(inductive_mind) = owner.(inductive_mind).
Lemma nested_swap_owner_absence t :
 no_ind_occ owner.(inductive_mind) (nested_map_names f t) = no_ind_occ owner.(inductive_mind) t.
Proof.
 pose proof (nested_map_names_occurrence f (nested_swap_name_injective left right) owner.(inductive_mind) t) as same.
 now rewrite owner_fixed in same.
Qed.
Lemma nested_swap_owner_inductive : nested_map_inductive f owner = owner.
Proof. destruct owner; unfold nested_map_inductive; cbn in *; now rewrite owner_fixed. Qed.

Theorem nested_fresh_swap_abstraction : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall variables, parameters = map tRel variables -> forall Γ',
 ∑ output', abstract_nested_constructor Σ owner (nested_map_inductive f marker) u nrec
   (map tRel variables) Γ' (nested_map_names f source) output' *
   same_computational_annotations (nested_map_names f output) output'.
Proof.
 fix transport 5. intros parameters Γ source output checked.
 destruct checked as
 [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind v args outputs foreign fields
 |parameters Γ na sa sb A B A' B' domain body
 |parameters Γ na sa sb A B b A' b' domain body
 |parameters Γ t next result reduced rest
 |parameters Γ s s' A A' inner]; intros variables formal Γ'.
 - exists (nested_map_names f t). split; [apply anc_closed; now rewrite nested_swap_owner_absence|reflexivity].
 - cbn. rewrite nested_swap_owner_inductive.
   exists (tInd (nested_map_inductive f marker) u (skipn nrec (map (nested_map_names f) args))). split.
   + apply anc_recursive.
     * rewrite firstn_map. rewrite formal in uniform. eapply nested_fresh_swap_uniform; exact uniform.
     * apply All_map. eapply All_impl; [exact absent|]. intros t present. now rewrite nested_swap_owner_absence.
   + unfold same_computational_annotations; cbn. now rewrite skipn_map.
 - assert (mapped : ∑ results,
     All2 (abstract_nested_constructor Σ owner (nested_map_inductive f marker) u nrec (map tRel variables) Γ')
       (map (nested_map_names f) args) results *
     (map annotation_skeleton (map (nested_map_names f) outputs) = map annotation_skeleton results)).
   { revert args outputs fields. fix children 3.
     intros args outputs fields. destruct fields as [|a b args outputs first rest].
     - exists []; split; constructor.
     - destruct (transport _ _ _ _ first variables formal Γ') as [b' [abstracted same_b]].
       destruct (children _ _ rest) as [results [abstracted_rest same_rest]].
       exists (b'::results). split; [constructor; assumption|]. cbn. now rewrite same_b, same_rest. }
   destruct mapped as [results [abstracted aligned]].
   exists (tInd (nested_map_inductive f ind) v results). split.
   + eapply anc_inductive; [|exact abstracted]. cbn. intro equal. apply foreign.
     apply (nested_swap_name_injective left right).
     change (f ind.(inductive_mind) = f owner.(inductive_mind)). now rewrite owner_fixed.
   + unfold same_computational_annotations; cbn. now rewrite aligned.
 - destruct (transport _ _ _ _ domain variables formal Γ') as [A1 [abstractA sameA]].
   assert (lifted : map (lift 1 0) parameters = map tRel (map S variables)).
   { rewrite formal. apply nested_lift_variables. }
   destruct (transport _ _ _ _ body (map S variables) lifted
     (vass na sa (nested_map_names f A) :: Γ')) as [B1 [abstractB sameB]].
   exists (tProd na sa sb A1 B1). split.
   + apply anc_product; [exact abstractA|now rewrite nested_lift_variables].
   + unfold same_computational_annotations; cbn. now rewrite sameA, sameB.
 - destruct (transport _ _ _ _ domain variables formal Γ') as [A1 [abstractA sameA]].
   assert (lifted : map (lift 1 0) parameters = map tRel (map S variables)).
   { rewrite formal. apply nested_lift_variables. }
   destruct (transport _ _ _ _ body (map S variables) lifted
     (vass na sa (nested_map_names f A) :: Γ')) as [b1 [abstractB sameB]].
   exists (tLambda na sa sb A1 (nested_map_names f B) b1). split.
   + apply anc_lambda; [exact abstractA|now rewrite nested_lift_variables].
   + unfold same_computational_annotations; cbn. now rewrite sameA, sameB.
 - destruct (nested_fresh_swap_reduction wfΣ left right left_missing right_missing Γ t next reduced)
     as [next' [steps aligned]].
   destruct (transport _ _ _ _ rest variables formal Γ') as [result' [abstracted result_same]].
   destruct (nested_constructor_abstraction_annotations owner (nested_map_inductive f marker) u nrec
     _ _ _ _ abstracted variables eq_refl Γ' next' aligned) as [final [abstract_final final_same]].
   exists final. split.
   + eapply anc_reduction; [eapply positivity_reduction_context; exact steps|exact abstract_final].
   + unfold same_computational_annotations in *. now rewrite result_same, final_same.
 - destruct (transport _ _ _ _ inner variables formal Γ') as [A1 [abstractA sameA]].
   exists (tUp s s' A1). split.
   + cbn. apply anc_up. exact abstractA.
   + unfold same_computational_annotations in *. cbn. exact sameA.
Qed.
End FreshAbstraction.

