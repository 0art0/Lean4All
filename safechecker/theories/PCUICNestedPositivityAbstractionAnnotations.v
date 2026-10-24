(* Distributed under the terms of the MIT license. *)
(** Original-constructor abstraction is independent of annotation caches.
    Uniform formal parameters remain exact de Bruijn variables after reduction;
    no typing premise on a fresh symbolic marker is used. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICAnnotationSkeleton PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton
 PCUICNestedPositivityAnnotations TemplateNestedPositivityAbstractionReflection.
Local Open Scope type_scope.

Lemma nested_skeleton_variable t n :
 annotation_skeleton t = tRel n -> t = tRel n.
Proof. destruct t; cbn; try discriminate. congruence. Qed.

Lemma nested_uniform_variables_annotations Σ Γ Γ' variables args args' :
 All2 (positivity_reduction Σ Γ) args (map tRel variables) ->
 map annotation_skeleton args = map annotation_skeleton args' ->
 All2 (positivity_reduction Σ Γ') args' (map tRel variables).
Proof.
 induction variables as [|n variables ih] in args, args' |- *;
 intros checked equal; destruct args as [|a args]; destruct args' as [|a' args'];
 try discriminate; try solve [inversion checked]; [constructor|].
 inversion checked as [|x y xs ys first rest]; subst.
 cbn in equal. injection equal as head tail.
 destruct (skeleton_reduction_simulation Σ Γ Γ' a (tRel n) first a' head)
   as [result [reduced same]].
 assert (result = tRel n) as -> by (apply nested_skeleton_variable; symmetry; exact same).
 constructor; [exact reduced|eapply ih; eassumption].
Qed.

Section AbstractionAnnotations.
Context {Σ : global_env_ext} (owner marker : inductive) (u : Instance.t) (nrec : nat).
Theorem nested_constructor_abstraction_annotations : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall variables, parameters = map tRel variables -> forall Γ' source',
 same_computational_annotations source source' ->
 ∑ output', abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ' source' output' *
   same_computational_annotations output output'.
Proof.
 fix transport 5. intros parameters Γ source output checked.
 destruct checked as
 [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind v args outputs foreign fields
 |parameters Γ na sa sb A B A' B' domain body
 |parameters Γ na sa sb A B b A' b' domain body
 |parameters Γ t next result reduced rest];
 intros variables formal Γ' source' same.
 - exists source'. split; [apply anc_closed|exact same].
   now rewrite <- (same_annotations_occurrence owner.(inductive_mind) _ _ same).
 - destruct source'; unfold same_computational_annotations in same; cbn in same; try discriminate.
   injection same as names instances arguments. rewrite <- names, <- instances.
   lazymatch type of arguments with map _ _ = map _ ?actual => rename actual into inputs end.
   exists (tInd marker u (skipn nrec inputs)). split.
   + apply anc_recursive.
     * rewrite formal in uniform. eapply nested_uniform_variables_annotations; [exact uniform|].
       now rewrite <- !firstn_map, arguments.
     * eapply nested_same_occurrences; eassumption.
   + unfold same_computational_annotations; cbn. now rewrite <- !skipn_map, arguments.
 - destruct source'; unfold same_computational_annotations in same; cbn in same; try discriminate.
   injection same as names instances arguments. rewrite <- names, <- instances.
   lazymatch type of arguments with map _ _ = map _ ?actual => rename actual into inputs end.
   assert (mapped : ∑ results,
     All2 (abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ') inputs results *
     (map annotation_skeleton outputs = map annotation_skeleton results)).
   { revert inputs arguments. revert args outputs fields. fix children 3.
     intros args outputs fields. destruct fields as [|a b args outputs first rest].
     - intros [|a' args'] equal; [exists []; split; constructor|discriminate].
     - intros [|a' args'] equal; [discriminate|]. cbn in equal. injection equal as head tail.
       destruct (transport _ _ _ _ first variables formal Γ' a' head) as [b' [abstracted same_b]].
       destruct (children _ _ rest args' tail) as [results [abstracted_rest same_rest]].
       exists (b'::results). split; [constructor; assumption|]. cbn. now rewrite same_b, same_rest. }
   destruct mapped as [results [abstracted aligned]].
   exists (tInd ind v results). split; [eapply anc_inductive; eassumption|].
   unfold same_computational_annotations; cbn. now rewrite aligned.
 - destruct source'; unfold same_computational_annotations in same; cbn in same; try discriminate.
   injection same as names types bodies. rewrite <- names.
   lazymatch goal with
   | |- context[tProd _ ?sa' ?sb' ?domain' ?body'] =>
     rename sa' into target_sa; rename sb' into target_sb;
     rename domain' into target_domain; rename body' into target_body
   | |- context[tLambda _ ?sa' ?sb' ?domain' ?type' ?body'] =>
     rename sa' into target_sa; rename sb' into target_sb;
     rename domain' into target_domain; rename type' into target_type; rename body' into target_body
   end.
   destruct (transport _ _ _ _ domain variables formal Γ' target_domain types)
     as [A1 [abstractA sameA]].
   assert (lifted : map (lift 1 0) parameters = map tRel (map S variables)).
   { rewrite formal. apply nested_lift_variables. }
   destruct (transport _ _ _ _ body (map S variables) lifted
     (vass na target_sa target_domain :: Γ') target_body bodies) as [B1 [abstractB sameB]].
   exists (tProd na target_sa target_sb A1 B1). split.
   + apply anc_product; [exact abstractA|now rewrite nested_lift_variables].
   + unfold same_computational_annotations; cbn. now rewrite sameA, sameB.
 - destruct source'; unfold same_computational_annotations in same; cbn in same; try discriminate.
   injection same as names types bodies. rewrite <- names.
   lazymatch goal with
   | |- context[tProd _ ?sa' ?sb' ?domain' ?body'] =>
     rename sa' into target_sa; rename sb' into target_sb;
     rename domain' into target_domain; rename body' into target_body
   | |- context[tLambda _ ?sa' ?sb' ?domain' ?type' ?body'] =>
     rename sa' into target_sa; rename sb' into target_sb;
     rename domain' into target_domain; rename type' into target_type; rename body' into target_body
   end.
   destruct (transport _ _ _ _ domain variables formal Γ' target_domain types)
     as [A1 [abstractA sameA]].
   assert (lifted : map (lift 1 0) parameters = map tRel (map S variables)).
   { rewrite formal. apply nested_lift_variables. }
   destruct (transport _ _ _ _ body (map S variables) lifted
     (vass na target_sa target_domain :: Γ') target_body bodies) as [b1 [abstractB sameB]].
   exists (tLambda na target_sa target_sb A1 target_type b1). split.
   + apply anc_lambda; [exact abstractA|now rewrite nested_lift_variables].
   + unfold same_computational_annotations; cbn. now rewrite sameA, sameB.
 - destruct (skeleton_reduction_simulation Σ Γ Γ' t next reduced source' same)
     as [next' [steps aligned]].
   destruct (transport _ _ _ _ rest variables formal Γ' next' aligned)
     as [result' [abstracted result_same]].
   exists result'. split; [eapply anc_reduction; eassumption|exact result_same].
Qed.
End AbstractionAnnotations.
