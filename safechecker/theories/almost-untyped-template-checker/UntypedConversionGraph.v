(* Distributed under the terms of the MIT license. *)
(** Call graphs of the one-context checker. The import lemmas compose
    executions of shared Template steps; induction over [graph] supplies
    recursive calls' properties to every step. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionVerdicts.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
Set Default Goal Selector "!".

Section Graph.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_driver Σ universes}.
Let body := Untyped.step Σ universes.
Local Abbreviation exec := (orec_returns body).

Lemma untyped_import_bind {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) x y :
 exec (untyped_import tree) x -> exec (untyped_import (k x)) y ->
 exec (untyped_import (orec_bind tree k)) y.
Proof.
 induction tree as [x0|P next ih|q next ih];
   cbn [untyped_import template_split_import untyped_split_import orec_bind]; intros first rest.
 - depelim first. exact rest.
 - depelim first. econstructor. eapply ih; eassumption.
 - destruct q; cbn [split_rec] in *; depelim first; (econstructor; [eassumption|]); eapply ih; eassumption.
Qed.

Lemma untyped_import_bind_inv {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) y :
 exec (untyped_import (orec_bind tree k)) y ->
 exists x, exec (untyped_import tree) x /\ exec (untyped_import (k x)) y.
Proof.
 induction tree as [x0|P next ih|q next ih];
   cbn [untyped_import template_split_import untyped_split_import orec_bind]; intro execution.
 - exists x0. split; [constructor|exact execution].
 - depelim execution. destruct (ih h execution) as [x [first last]].
   exists x. split; [econstructor; exact first|exact last].
 - destruct q; cbn [split_rec] in *; depelim execution;
     destruct (ih value execution) as [x [first last]];
     exists x; (split; [econstructor; eassumption|exact last]).
Qed.

Lemma untyped_graph_value q result :
 graph body q result -> untyped_run Σ universes q ↦ result.
Proof.
 intro execution. split; [exists result; exact execution|].
 intro h. eapply graph_functional; [apply computational_pfix_graph|exact execution].
Qed.

(** Entry and observation lemmas for the recursive execution policy. *)
Lemma untyped_recursive_graph_value_with argument_compare q result :
 graph (UntypedRecursive.step_with Σ universes argument_compare) q result ->
 untyped_recursive_run_with Σ universes argument_compare q ↦ result.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.

Lemma recursive_native_enter_with argument_compare Γ t u result
 (binary : template_native_disjoint t u = true) :
 orec_returns (UntypedRecursive.step_with Σ universes argument_compare)
   (Untyped.step Σ universes (untyped_conv Γ t u)) result ->
 graph (UntypedRecursive.step_with Σ universes argument_compare) (untyped_conv Γ t u) result.
Proof.
 intro tail. unfold graph. cbn [UntypedRecursive.step_with]. rewrite binary.
 exact (orec_returns_graph _ _ _ _ tail).
Qed.

Lemma recursive_proposal_enter_with argument_compare Γ t u answer
 (binary : template_native_disjoint t u = false)
 (proposed : @template_backend_conversion_probe Σ universes backend Γ t u ↦ Some answer) :
 graph (UntypedRecursive.step_with Σ universes argument_compare)
   (untyped_conv Γ t u) (Some answer).
Proof.
 unfold graph. cbn [UntypedRecursive.step_with]. rewrite binary.
 refine (@grd_graph untyped_request untyped_response
   (UntypedRecursive.step_with Σ universes argument_compare) (untyped_conv Γ t u)
   _ _ (Some answer) (proj1 proposed) _).
 rewrite (proj2 proposed (proj1 proposed)). constructor.
Qed.

Lemma recursive_enter_with argument_compare Γ t u observed result
 (binary : template_native_disjoint t u = false)
 (passed : @template_backend_conversion_probe Σ universes backend Γ t u ↦ None)
 (probed : UntypedRecursive.probe_with Σ universes argument_compare Γ t u ↦ observed) :
 (match observed with
 | Some true => result = Some true
 | _ => orec_returns (UntypedRecursive.step_with Σ universes argument_compare)
       (Untyped.step Σ universes (untyped_conv Γ t u)) result
 end) -> graph (UntypedRecursive.step_with Σ universes argument_compare) (untyped_conv Γ t u) result.
Proof.
 intro tail. unfold graph. cbn [UntypedRecursive.step_with].
 rewrite binary.
 refine (@grd_graph untyped_request untyped_response
   (UntypedRecursive.step_with Σ universes argument_compare) (untyped_conv Γ t u)
   _ _ result (proj1 passed) _).
 rewrite (proj2 passed (proj1 passed)).
 refine (@grd_graph untyped_request untyped_response
   (UntypedRecursive.step_with Σ universes argument_compare) (untyped_conv Γ t u)
   (defined (UntypedRecursive.probe_with Σ universes argument_compare Γ t u)) _ result (proj1 probed) _).
 change (@orec_graph untyped_request untyped_response
   (UntypedRecursive.step_with Σ universes argument_compare) (untyped_conv Γ t u)
   (match value (UntypedRecursive.probe_with Σ universes argument_compare Γ t u) (proj1 probed) with
   | Some true => o_ret (Some true)
   | _ => Untyped.step Σ universes (untyped_conv Γ t u)
   end) result).
 rewrite (proj2 probed (proj1 probed)). destruct observed as [[|]|]; cbn in tail.
 - subst result. constructor.
 - now apply orec_returns_graph.
 - now apply orec_returns_graph.
Qed.

Lemma untyped_recursive_graph_value q result :
 graph (UntypedRecursive.step Σ universes) q result ->
 untyped_recursive_run Σ universes q ↦ result.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.

Lemma recursive_enter Γ t u observed result
 (binary : template_native_disjoint t u = false)
 (passed : @template_backend_conversion_probe Σ universes backend Γ t u ↦ None)
 (probed : UntypedRecursive.probe Σ universes Γ t u ↦ observed) :
 (match observed with
 | Some true => result = Some true
 | _ => orec_returns (UntypedRecursive.step Σ universes)
       (Untyped.step Σ universes (untyped_conv Γ t u)) result
 end) -> graph (UntypedRecursive.step Σ universes) (untyped_conv Γ t u) result.
Proof. exact (recursive_enter_with _ Γ t u observed result binary passed probed). Qed.

(** ** Induction over the call graph

    [returns_under P tree r] is an execution of [tree] whose recursive calls
    additionally satisfy [P]. A step property that holds under [P] for every
    request holds of every value of the graph. *)
(** Semantic executions retain the recursive results needed by soundness,
    independently of the machine that produced them. This permits the lazy
    engine to reuse the step proofs without fabricating reference executions. *)
Inductive semantic_returns (P : forall q, untyped_response q -> Prop) {C : Type} :
    orec untyped_request untyped_response C -> C -> Prop :=
| under_ret x : semantic_returns P (o_ret x) x
| under_guard (Q : hProp) (k : Q -> orec untyped_request untyped_response C) result (h : Q) :
    semantic_returns P (k h) result -> semantic_returns P (o_grd Q k) result
| under_call q (k : untyped_response q -> orec untyped_request untyped_response C) value result :
    P q value -> semantic_returns P (k value) result -> semantic_returns P (o_rec q k) result.
Derive Signature for semantic_returns.

Definition returns_under (_ : E.global_declarations) (_ : template_universe_comparison)
    (P : forall q, untyped_response q -> Prop) {C : Type}
    (tree : orec untyped_request untyped_response C) (result : C) := semantic_returns P tree result.

Section Induction.
Context (P : forall q, untyped_response q -> Prop).
Local Abbreviation under := (returns_under Σ universes P).
Context (step_sound : forall q result, under (body q) result -> P q result).

Lemma orec_graph_under q (tree : orec untyped_request untyped_response (untyped_response q)) result :
 orec_graph body tree result -> under tree result.
Proof.
 intro execution. induction execution.
 - constructor.
 - econstructor. exact IHexecution.
 - econstructor; [apply step_sound; exact IHexecution1|exact IHexecution2].
Qed.

Theorem untyped_graph_ind q result : graph body q result -> P q result.
Proof. intro execution. apply step_sound. exact (orec_graph_under q _ _ execution). Qed.
End Induction.

(** Decomposition of the checker's combinators under [returns_under]. *)
Section Decomposition.
Context (P : forall q, untyped_response q -> Prop).
Local Abbreviation under := (returns_under Σ universes P).

Lemma under_ret_inv {C} (x y : C) : under (o_ret x) y -> x = y.
Proof. intro execution. depelim execution. reflexivity. Qed.

Lemma under_call_inv {C} q (k : untyped_response q -> orec untyped_request untyped_response C) result :
 under (o_rec q k) result ->
 exists value, True /\ P q value /\ under (k value) result.
Proof. intro execution. depelim execution. exists value. auto. Qed.

Lemma under_bind_inv {X Y} (tree : Untyped.action X) (k : X -> Untyped.action Y) y :
 under (Untyped.bind tree k) y ->
 (under tree None /\ y = None) \/ exists x, under tree (Some x) /\ under (k x) y.
Proof.
 induction tree as [[x|]|Q next ih|q next ih]; cbn; intro execution.
 - right. exists x. split; [constructor|exact execution].
 - left. split; [constructor|]. symmetry. exact (under_ret_inv _ _ execution).
 - depelim execution. destruct (ih h execution) as [[first same]|[x [first last]]].
   + left. split; [econstructor; exact first|exact same].
   + right. exists x. split; [econstructor; exact first|exact last].
 - depelim execution. destruct (ih value execution) as [[first same]|[x [first last]]].
   + left. split; [econstructor; eassumption|exact same].
   + right. exists x. split; [econstructor; eassumption|exact last].
Qed.

Lemma under_and_then_inv first next result :
 under (Untyped.and_then first next) result ->
 (under first None /\ result = None) \/
 (under first (Some false) /\ result = Some false) \/
 (under first (Some true) /\ under (next tt) result).
Proof.
 intro execution. destruct (under_bind_inv _ _ _ execution) as [[none same]|[[|] [accepted rest]]].
 - left. auto.
 - right. right. auto.
 - right. left. split; [exact accepted|]. symmetry. exact (under_ret_inv _ _ rest).
Qed.

Lemma under_and_then_true first next :
 under (Untyped.and_then first next) (Some true) ->
 under first (Some true) /\ under (next tt) (Some true).
Proof.
 intro execution. destruct (under_and_then_inv _ _ _ execution) as [[_ same]|[[_ same]|done]];
 [discriminate same|discriminate same|exact done].
Qed.

Lemma under_conv_true Γ t u :
 under (Untyped.conv Γ t u) (Some true) -> P (untyped_conv Γ t u) (Some true).
Proof.
 intro execution. destruct (under_call_inv _ _ _ execution) as [value [_ [sound rest]]].
 rewrite (under_ret_inv _ _ rest) in sound. exact sound.
Qed.

Lemma under_neutral_true Γ t u :
 under (Untyped.neutral Γ t u) (Some true) -> P (untyped_neutral Γ t u) (Some true).
Proof.
 intro execution. destruct (under_call_inv _ _ _ execution) as [value [_ [sound rest]]].
 rewrite (under_ret_inv _ _ rest) in sound. exact sound.
Qed.

Lemma under_all_conv_true Γ xs : forall ys,
 under (Untyped.all_conv Γ xs ys) (Some true) ->
 Forall2 (fun x y => P (untyped_conv Γ x y) (Some true)) xs ys.
Proof.
 induction xs as [|x xs ih]; intros [|y ys] execution; cbn [Untyped.all_conv] in execution.
 - constructor.
 - discriminate (under_ret_inv _ _ execution).
 - discriminate (under_ret_inv _ _ execution).
 - destruct (under_and_then_true _ _ execution) as [head rest].
   constructor; [exact (under_conv_true _ _ _ head)|exact (ih _ rest)].
Qed.

Lemma under_all_pairs_true {X} (check : X -> X -> Untyped.action bool) xs : forall ys,
 under (Untyped.all_pairs check xs ys) (Some true) ->
 Forall2 (fun x y => under (check x y) (Some true)) xs ys.
Proof.
 induction xs as [|x xs ih]; intros [|y ys] execution; cbn [Untyped.all_pairs] in execution.
 - constructor.
 - discriminate (under_ret_inv _ _ execution).
 - discriminate (under_ret_inv _ _ execution).
 - destruct (under_and_then_true _ _ execution) as [head rest].
   constructor; [exact head|exact (ih _ rest)].
Qed.

(** A local request's result is both an execution of the shared step and a
    call satisfying [P]. *)
Lemma under_import_call q {C} (k' : template_response q -> orec untyped_request untyped_response C) result :
 under (o_rec (untyped_local q) k') result ->
 exists value, P (untyped_local q) value /\ under (k' value) result.
Proof. intro execution. destruct (under_call_inv _ _ _ execution) as [value [_ [sound rest]]]. eauto. Qed.

Lemma under_import_bind_inv {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) y :
 under (untyped_import (orec_bind tree k)) y ->
 exists x, under (untyped_import tree) x /\ under (untyped_import (k x)) y.
Proof.
 induction tree as [x0|Q next ih|q next ih];
   cbn [untyped_import template_split_import untyped_split_import orec_bind]; intro execution.
 - exists x0. split; [constructor|exact execution].
 - depelim execution. destruct (ih h execution) as [x [first last]].
   exists x. split; [econstructor; exact first|exact last].
 - destruct q; cbn [split_rec] in *; depelim execution;
     destruct (ih value execution) as [x [first last]];
     exists x; (split; [econstructor; eassumption|exact last]).
Qed.

Lemma under_whnf Γ t result :
 under (Untyped.whnf Γ t) result -> P (untyped_local (request_whnf Γ t)) result.
Proof.
 intro execution. destruct (under_call_inv _ _ _ execution) as [value [_ [sound rest]]].
 rewrite (under_ret_inv _ _ rest) in sound. exact sound.
Qed.

Lemma under_infer Γ t result :
 under (Untyped.infer Γ t) result -> P (untyped_local (request_infer Γ t)) result.
Proof.
 intro execution. destruct (under_call_inv _ _ _ execution) as [value [_ [sound rest]]].
 rewrite (under_ret_inv _ _ rest) in sound. exact sound.
Qed.

Lemma under_sort_of Γ A result :
 under (Untyped.sort_of Γ A) result -> P (untyped_local (request_sort Γ A)) result.
Proof.
 intro execution. destruct (under_call_inv _ _ _ execution) as [value [_ [sound rest]]].
 rewrite (under_ret_inv _ _ rest) in sound. exact sound.
Qed.
End Decomposition.
End Graph.

(** Soundness induction is independent of the reference evaluator. *)
Theorem untyped_machine_graph_ind
    (machine : forall q, orec untyped_request untyped_response (untyped_response q))
    (P : forall q, untyped_response q -> Prop)
    (step_sound : forall q result, semantic_returns P (machine q) result -> P q result)
    q result : graph machine q result -> P q result.
Proof.
  intro execution. apply step_sound.
  induction execution.
  - constructor.
  - econstructor. exact IHexecution.
  - econstructor; [apply step_sound; exact IHexecution1|exact IHexecution2].
Qed.
