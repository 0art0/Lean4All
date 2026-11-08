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

(** The skeleton forgets root lifts, so a term whose skeleton is a variable
    is that variable under lifts (TO_REVIEW.md, 56). *)
Lemma nested_skeleton_variable t n :
 annotation_skeleton t = tRel n -> up_of (tRel n) t.
Proof.
 induction t; cbn; try discriminate.
 - intros [= ->]. constructor.
 - intros same. constructor. eauto.
Qed.

Lemma nested_up_of_skeleton p r : up_of p r -> annotation_skeleton r = annotation_skeleton p.
Proof. induction 1; cbn; congruence. Qed.

(** A lift erasure of a lifted variable is the variable under fewer lifts. *)
Lemma nested_lift_erasure_lambda_inv na sA sB A B b t' :
  lift_erasure (tLambda na sA sB A B b) t' ->
  ∑ sA' sB' A' B' b', (t' = tLambda na sA' sB' A' B' b') × (lift_erasure A A' × lift_erasure b b').
Proof.
  intros e; inversion e; subst.
  eexists _, _, _, _, _. split; [reflexivity|split; assumption].
Qed.

Lemma nested_up_of_erasure n r r' :
 up_of (tRel n) r -> lift_erasure r r' -> up_of (tRel n) r'.
Proof.
 intros up. induction up in r' |- *; intros e.
 - inversion e; subst. constructor.
 - apply lift_erasure_up_inv in e as [e|[x [x' [A' [-> e]]]]].
   + now apply IHup.
   + constructor. now apply IHup.
Qed.

(** Reduction up to root lifts ([up_reduct], TO_REVIEW.md, 58) is simulated
    from a lift erasure of its source, in any context. *)
Lemma nested_up_reduct_erasure Σ Γ Γ' a r :
 up_reduct Σ Γ a r -> forall a', lift_erasure a a' ->
 ∑ r', up_reduct Σ Γ' a' r' * lift_erasure r r'.
Proof.
 induction 1 as [a b red|s s' a b _ ih|a b c _ ih1 _ ih2]; intros a' e.
 - destruct (lift_erasure_reduction_simulation Σ Γ Γ' a b a' red e) as [b' [red' e']].
   exists b'. split; [now apply up_reduct_red|exact e'].
 - apply lift_erasure_up_inv in e as [e|[x [x' [A' [-> e]]]]].
   + now apply ih.
   + destruct (ih _ e) as [b' [red' e']]. exists b'. split; [now apply up_reduct_peel|exact e'].
 - destruct (ih1 _ e) as [b' [red1 e1]]. destruct (ih2 _ e1) as [c' [red2 e2]].
   exists c'. split; [eapply up_reduct_trans; eassumption|exact e2].
Qed.

Lemma nested_uniform_variables_annotations Σ Γ Γ' variables args args' :
 All2 (fun a p => ∑ r, up_reduct Σ Γ a r * up_of p r) args (map tRel variables) ->
 All2 lift_erasure args args' ->
 All2 (fun a p => ∑ r, up_reduct Σ Γ' a r * up_of p r) args' (map tRel variables).
Proof.
 induction variables as [|n variables ih] in args, args' |- *;
 intros checked erased; destruct args as [|a args]; destruct args' as [|a' args'];
 try solve [inversion checked|inversion erased]; [constructor|].
 inversion checked as [|x y xs ys [r [first up]] rest]; subst.
 inversion erased as [|x y xs ys head tail]; subst.
 destruct (nested_up_reduct_erasure Σ Γ Γ' a r first a' head) as [result [reduced same]].
 constructor; [|eapply ih; eassumption].
 exists result. split; [exact reduced|]. exact (nested_up_of_erasure _ _ _ up same).
Qed.

Section AbstractionAnnotations.
Context {Σ : global_env_ext} (owner marker : inductive) (u : Instance.t) (nrec : nat).
Theorem nested_constructor_abstraction_annotations : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall variables, parameters = map tRel variables -> forall Γ' source',
 lift_erasure source source' ->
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
 |parameters Γ t next result reduced rest
 |parameters Γ s s' A A' rest];
 intros variables formal Γ' source' same.
 - exists source'. split; [apply anc_closed|exact (lift_erasure_skeleton _ _ same)].
   rewrite <- (same_annotations_occurrence owner.(inductive_mind) _ _ (lift_erasure_skeleton _ _ same)).
   exact absent.
 - destruct (lift_erasure_ind_inv _ _ _ _ same) as [inputs [-> arguments]].
   exists (tInd marker u (skipn nrec inputs)). split.
   + apply anc_recursive.
     * rewrite formal in uniform. eapply nested_uniform_variables_annotations; [exact uniform|].
       now apply All2_firstn.
     * eapply nested_same_occurrences; [|eassumption].
       apply All2_skeleton_map. eapply All2_impl; [exact arguments|].
       intros ? ? e. exact (lift_erasure_skeleton _ _ e).
   + unfold same_computational_annotations; cbn. f_equal. rewrite <- !skipn_map.
     f_equal. apply All2_skeleton_map. eapply All2_impl; [exact arguments|].
     intros ? ? e. exact (lift_erasure_skeleton _ _ e).
 - destruct (lift_erasure_ind_inv _ _ _ _ same) as [inputs [-> arguments]].
   assert (mapped : ∑ results,
     All2 (abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ') inputs results *
     (map annotation_skeleton outputs = map annotation_skeleton results)).
   { clear same. revert inputs arguments. revert args outputs fields. fix children 3.
     intros args outputs fields. destruct fields as [|a b args outputs first rest].
     - intros [|a' args'] equal; [exists []; split; constructor|inversion equal].
     - intros [|a' args'] equal; [inversion equal|].
       assert (head : lift_erasure a a') by (inversion equal; assumption).
       assert (tail : All2 lift_erasure args args') by (inversion equal; assumption).
       destruct (transport _ _ _ _ first variables formal Γ' a' head) as [b' [abstracted same_b]].
       destruct (children _ _ rest args' tail) as [results [abstracted_rest same_rest]].
       exists (b'::results). split; [constructor; assumption|]. cbn. now rewrite same_b, same_rest. }
   destruct mapped as [results [abstracted aligned]].
   exists (tInd ind v results). split; [eapply anc_inductive; eassumption|].
   unfold same_computational_annotations; cbn. now rewrite aligned.
 - destruct (lift_erasure_prod_inv _ _ _ _ _ _ same)
     as [target_sa [target_sb [target_domain [target_body [-> [types bodies]]]]]].
   destruct (transport _ _ _ _ domain variables formal Γ' target_domain types)
     as [A1 [abstractA sameA]].
   assert (lifted : map (lift 1 0) parameters = map tRel (map S variables)).
   { rewrite formal. apply nested_lift_variables. }
   destruct (transport _ _ _ _ body (map S variables) lifted
     (vass na target_sa target_domain :: Γ') target_body bodies) as [B1 [abstractB sameB]].
   exists (tProd na target_sa target_sb A1 B1). split.
   + apply anc_product; [exact abstractA|now rewrite nested_lift_variables].
   + unfold same_computational_annotations; cbn. now rewrite sameA, sameB.
 - destruct (nested_lift_erasure_lambda_inv _ _ _ _ _ _ _ same)
     as [target_sa [target_sb [target_domain [target_type [target_body [-> [types bodies]]]]]]].
   destruct (transport _ _ _ _ domain variables formal Γ' target_domain types)
     as [A1 [abstractA sameA]].
   assert (lifted : map (lift 1 0) parameters = map tRel (map S variables)).
   { rewrite formal. apply nested_lift_variables. }
   destruct (transport _ _ _ _ body (map S variables) lifted
     (vass na target_sa target_domain :: Γ') target_body bodies) as [b1 [abstractB sameB]].
   exists (tLambda na target_sa target_sb A1 target_type b1). split.
   + apply anc_lambda; [exact abstractA|now rewrite nested_lift_variables].
   + unfold same_computational_annotations; cbn. now rewrite sameA, sameB.
 - destruct (lift_erasure_reduction_simulation Σ Γ Γ' t next source' reduced same)
     as [next' [steps aligned]].
   destruct (transport _ _ _ _ rest variables formal Γ' next' aligned)
     as [result' [abstracted result_same]].
   exists result'. split; [eapply anc_reduction; eassumption|exact result_same].
 - apply lift_erasure_up_inv in same as [same|[r [r' [A0 [-> same]]]]].
   + destruct (transport _ _ _ _ rest variables formal Γ' source' same) as [out [abstracted annotations]].
     exists out. split; [exact abstracted|].
     unfold same_computational_annotations in *. cbn. exact annotations.
   + destruct (transport _ _ _ _ rest variables formal Γ' A0 same) as [out [abstracted annotations]].
     exists (tUp r r' out). split; [now apply anc_up|].
     unfold same_computational_annotations in *. cbn. exact annotations.
Qed.
End AbstractionAnnotations.
