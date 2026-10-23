(* Distributed under the terms of the MIT license. *)
(** Call graphs of the one-context checker: its local requests form a
    [template_local_model], so the generic reduction and inference lemmas of
    [TemplateConversionPartialProofs] apply to it, and an induction principle
    over [graph] supplies the recursive calls' properties to every step. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionVerdicts PartialFixpoint PartialFixpointGraph TemplateConversionTwoContexts.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
Import TemplateConversionLocalModel.
Set Default Goal Selector "!".

Section Graph.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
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

(** Local requests are answered by the shared Template steps, except the two
    comparison requests, which the model leaves to the checker. *)
(** The response types of a request and of its target agree, request by
    request. *)
Definition target_response (q : template_request) :
 template_response q -> untyped_response (untyped_target q) :=
 match q with
 | request_compare _ _ _ _ _ => fun r => r
 | request_neutral _ _ _ => fun r => r
 | request_whnf _ _ => fun r => r
 | request_infer _ _ => fun r => r
 | request_sort _ _ => fun r => r
 end.

Definition target_run (q : template_request) : partial (template_response q) :=
 match q with
 | request_compare Γ A s t u => untyped_run Σ universes (untyped_split (split_compare Γ A s Γ A s t u))
 | request_neutral Γ t u => untyped_run Σ universes (untyped_split (split_neutral Γ Γ t u))
 | request_whnf Γ t => untyped_run Σ universes (untyped_local (request_whnf Γ t))
 | request_infer Γ t => untyped_run Σ universes (untyped_local (request_infer Γ t))
 | request_sort Γ t => untyped_run Σ universes (untyped_local (request_sort Γ t))
 end.

Definition untyped_local_model : template_local_model Σ universes.
Proof.
 refine {| template_local_call := fun q result => graph body (untyped_target q) (target_response q result);
   template_local_exec := fun X tree result => exec (untyped_import tree) result;
   template_local_run := target_run |}.
 - intros q x y first second. destruct q; cbn [untyped_target target_response] in *;
     exact (graph_functional body _ _ _ first second).
 - intros X x. constructor.
 - intros X x y. apply orec_returns_ret_inv.
 - intros X q k x y called continued.
   destruct q; cbn [untyped_import template_split_import untyped_split_import split_rec untyped_target target_response] in *;
     econstructor; eassumption.
 - intros X q k y execution.
   destruct q; cbn [untyped_import template_split_import untyped_split_import split_rec untyped_target target_response] in *;
     destruct (orec_returns_call_inv body _ _ _ execution) as [x [called continued]];
     exists x; split; assumption.
 - intros. eapply untyped_import_bind; eassumption.
 - intros. eapply untyped_import_bind_inv; eassumption.
 - intros q result local.
   assert (step : body (untyped_local q) = untyped_import (TemplatePartial.step Σ universes q)).
   { destruct q; try discriminate local; reflexivity. }
   destruct q; try discriminate local; cbn [untyped_target target_response].
   all: split; intro execution.
   all: try (unfold graph in execution; rewrite step in execution;
             exact (orec_graph_returns body _ _ _ execution)).
   all: apply (orec_returns_graph body (untyped_local _)); rewrite step; exact execution.
 - intros q h. destruct q; cbn [untyped_target target_response target_run] in *;
     apply computational_pfix_graph.
 - intros q result called. destruct q; cbn [untyped_target target_response target_run] in *;
     apply untyped_graph_value; exact called.
Defined.

(** ** Induction over the call graph

    [returns_under P tree r] is an execution of [tree] whose recursive calls
    additionally satisfy [P]. A step property that holds under [P] for every
    request holds of every value of the graph. *)
Section Induction.
Context (P : forall q, untyped_response q -> Prop).

Inductive returns_under {C : Type} : orec untyped_request untyped_response C -> C -> Prop :=
| under_ret x : returns_under (o_ret x) x
| under_guard (Q : hProp) (k : Q -> orec untyped_request untyped_response C) result (h : Q) :
    returns_under (k h) result -> returns_under (o_grd Q k) result
| under_call q (k : untyped_response q -> orec untyped_request untyped_response C) value result :
    graph body q value -> P q value -> returns_under (k value) result ->
    returns_under (o_rec q k) result.
Derive Signature for returns_under.

Context (step_sound : forall q result, returns_under (body q) result -> P q result).

Lemma orec_graph_under q (tree : orec untyped_request untyped_response (untyped_response q)) result :
 orec_graph body tree result -> returns_under tree result.
Proof.
 intro execution. induction execution.
 - constructor.
 - econstructor. exact IHexecution.
 - econstructor; [exact execution1|apply step_sound; exact IHexecution1|exact IHexecution2].
Qed.

Theorem untyped_graph_ind q result : graph body q result -> P q result.
Proof. intro execution. apply step_sound. exact (orec_graph_under q _ _ execution). Qed.
End Induction.

(** Decomposition of the checker's combinators under [returns_under]. *)
Section Decomposition.
Context (P : forall q, untyped_response q -> Prop).
Local Abbreviation under := (returns_under P).

Lemma under_ret_inv {C} (x y : C) : under (o_ret x) y -> x = y.
Proof. intro execution. depelim execution. reflexivity. Qed.

Lemma under_call_inv {C} q (k : untyped_response q -> orec untyped_request untyped_response C) result :
 under (o_rec q k) result ->
 exists value, graph body q value /\ P q value /\ under (k value) result.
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
