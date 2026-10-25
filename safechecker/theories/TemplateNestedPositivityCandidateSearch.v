(* Distributed under the terms of the MIT license. *)
(** Prefer the existing abstraction output, then search all finite alternatives
    if its field check rejects. Success is equivalent to an admissible output
    whose field check accepts, assuming those checks terminate. The preferred
    success lemma needs no accessibility or fallback-termination premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity
 TemplateNestedPositivityAbstraction TemplateNestedPositivityAbstractionTotal
 TemplateNestedPositivityAbstractionCandidates PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_returns_functional {Q R}(worker:forall q:Q,orec Q R(R q)) {C} tree (x y:C) :
 orec_returns worker tree x -> orec_returns worker tree y -> x=y.
Proof.
 intros first. induction first in y |- *; intro second; depelim second; try reflexivity.
 - assert(h=h0)as same by apply isprop. subst h0. now apply IHfirst.
 - assert(value=value0)as same by (eapply graph_functional; eassumption).
   subst value0. now apply IHfirst.
Qed.
Fixpoint nested_candidate_search {Q R}(check:Ast.term->orec Q R bool)(candidates:list Ast.term) :orec Q R bool:=
 match candidates with
 | []=>o_ret false
 | candidate::rest=>orec_bind(check candidate)(fun accepted=>
     if accepted then o_ret true else nested_candidate_search check rest)
 end.
Section Search.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (check:Ast.term->orec Q R bool).
Lemma nested_candidate_search_total candidates :
 All(fun candidate=>exists accepted,orec_returns worker(check candidate)accepted)candidates ->
 exists accepted,orec_returns worker(nested_candidate_search check candidates)accepted.
Proof.
 intro ready. induction ready as [|candidate candidates [accepted checked] ready [tail rest]].
 - exists false. constructor.
 - cbn[nested_candidate_search]. destruct accepted.
   + exists true. eapply orec_returns_bind; [exact checked|constructor].
   + exists tail. eapply orec_returns_bind; eassumption.
Qed.
Lemma nested_candidate_search_sound candidates :
 orec_returns worker(nested_candidate_search check candidates)true ->
 exists candidate,In candidate candidates /\ orec_returns worker(check candidate)true.
Proof.
 induction candidates as [|candidate candidates ih]; cbn[nested_candidate_search]; intro execution.
 - apply orec_returns_ret_inv in execution. discriminate.
 - apply orec_returns_bind_inv in execution as [accepted [checked rest]]. destruct accepted.
   + exists candidate. split; [now left|exact checked].
   + destruct(ih rest)as[output [member accepted]]. exists output. split; [now right|exact accepted].
Qed.
Lemma nested_candidate_search_complete candidates
 (ready:All(fun candidate=>exists accepted,orec_returns worker(check candidate)accepted)candidates) candidate
 (member:In candidate candidates)(accepted:orec_returns worker(check candidate)true) :
 orec_returns worker(nested_candidate_search check candidates)true.
Proof.
 induction ready as [|head rest [value checked] ready ih]; [contradiction|].
 cbn[nested_candidate_search]. eapply orec_returns_bind; [exact checked|]. destruct value; [constructor|].
 destruct member as [same|member].
 - subst head. pose proof(nested_returns_functional worker _ _ _ checked accepted). discriminate.
 - now apply ih.
Qed.
End Search.
Definition nested_candidate_fallback {Q R} (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(parameters:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool) :orec Q R bool :=
 orec_bind(o_lift(nested_abstraction_candidates declarations kn instance arities owner marker u nrec parameters source))
   (nested_candidate_search check).
Section Fallback.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(parameters:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool).
Let abstraction:=nested_raw_abstraction declarations owner marker u nrec parameters source.
Lemma nested_candidate_fallback_sound :
 orec_returns worker(nested_candidate_fallback declarations kn instance arities owner marker u nrec parameters source check)true ->
 ∥∑ output,abstraction output * orec_returns worker(check output)true∥.
Proof.
 unfold nested_candidate_fallback. intro execution.
 apply orec_returns_bind_inv in execution as [results [enumerated checked]].
 apply nested_candidate_lift_inv in enumerated.
 destruct(nested_candidate_search_sound worker check _ checked)as[output [member accepted]].
 destruct(proj1(nested_abstraction_candidates_iff declarations kn instance arities owner marker u nrec _ _ _
   (proj2(computational_pfix_graph_iff _ _ _)enumerated)output)member)as[abstracted].
 apply sq. exists output. now split.
Qed.
Context(accessible:Acc(nested_abstraction_descent declarations)source)
 (fields:forall output,abstraction output -> exists accepted,orec_returns worker(check output)accepted).
Theorem nested_candidate_fallback_correct :
 exists accepted,orec_returns worker
   (nested_candidate_fallback declarations kn instance arities owner marker u nrec parameters source check)accepted /\
 (accepted=true <-> ∥∑ output,abstraction output * orec_returns worker(check output)true∥).
Proof.
 destruct(nested_abstraction_candidates_correct declarations kn instance arities owner marker u nrec
   parameters source accessible)as[results [enumerated exact_candidates]].
 destruct(nested_abstraction_candidates_sound declarations kn instance arities owner marker u nrec _ _ _
   (proj2(computational_pfix_graph_iff _ _ _)enumerated))as[abstractions].
 assert(ready:All(fun candidate=>exists accepted,orec_returns worker(check candidate)accepted)results).
 { eapply All_impl; [exact abstractions|]. exact fields. }
 destruct(nested_candidate_search_total worker check _ ready)as[accepted checked].
 assert(execution:orec_returns worker
   (nested_candidate_fallback declarations kn instance arities owner marker u nrec parameters source check)accepted).
 { unfold nested_candidate_fallback. eapply orec_returns_bind; [|exact checked].
   now apply nested_candidate_lift_returns. }
 exists accepted. split; [exact execution|]. split.
 - intro same. subst accepted. now apply nested_candidate_fallback_sound.
 - intros[[output [abstracted good]]].
   assert(member:In output results)by(exact(proj2(exact_candidates output)(sq abstracted))).
   eapply nested_returns_functional; [exact checked|].
   eapply nested_candidate_search_complete; eassumption.
Qed.
End Fallback.
(** Preserve the existing single-output fast path before enumerating alternatives. *)
Definition nested_candidate_preferred {Q R} declarations kn instance arities owner marker u nrec parameters source
 (check:Ast.term->orec Q R bool) :orec Q R bool :=
 let fallback:=nested_candidate_fallback declarations kn instance arities owner marker u nrec parameters source check in
 orec_bind(o_lift(template_nested_positivity declarations kn instance arities
   (nt_abstract owner marker u nrec parameters source)))(fun preferred=>
   match preferred with
   | Some output=>orec_bind(check output)(fun accepted=>if accepted then o_ret true else fallback)
   | None=>fallback end).
Section Preferred.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(parameters:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool).
Let abstraction:=nested_raw_abstraction declarations owner marker u nrec parameters source.
Lemma nested_candidate_preferred_accepts output
 (preferred:template_nested_positivity declarations kn instance arities
   (nt_abstract owner marker u nrec parameters source) ↦ Some output)
 (accepted:orec_returns worker(check output)true) :
 orec_returns worker(nested_candidate_preferred declarations kn instance arities owner marker u nrec parameters source check)true.
Proof.
 unfold nested_candidate_preferred. eapply orec_returns_bind.
 - now apply nested_candidate_lift_returns.
 - eapply orec_returns_bind; [exact accepted|constructor].
Qed.
Lemma nested_candidate_preferred_sound :
 orec_returns worker(nested_candidate_preferred declarations kn instance arities owner marker u nrec parameters source check)true ->
 ∥∑ output,abstraction output * orec_returns worker(check output)true∥.
Proof.
 unfold nested_candidate_preferred. intro execution.
 apply orec_returns_bind_inv in execution as [preferred [chosen checked]].
 apply nested_candidate_lift_inv in chosen. destruct preferred as [output|].
 - apply orec_returns_bind_inv in checked as [accepted [field rest]]. destruct accepted.
   + destruct(nested_template_abstraction_sound declarations kn instance arities owner marker u nrec _ _ _
       (proj2(computational_pfix_graph_iff _ _ _)chosen))as[abstracted].
     apply sq. exists output. now split.
   + eapply nested_candidate_fallback_sound; exact rest.
 - eapply nested_candidate_fallback_sound; exact checked.
Qed.
Context(accessible:Acc(nested_abstraction_descent declarations)source)
 (fields:forall output,abstraction output -> exists accepted,orec_returns worker(check output)accepted).
Theorem nested_candidate_preferred_correct :
 exists accepted,orec_returns worker
   (nested_candidate_preferred declarations kn instance arities owner marker u nrec parameters source check)accepted /\
 (accepted=true <-> ∥∑ output,abstraction output * orec_returns worker(check output)true∥).
Proof.
 destruct(nested_candidate_fallback_correct worker declarations kn instance arities owner marker u nrec
   parameters source check accessible fields)as[fallback [fallback_exec fallback_correct]].
 destruct(nested_template_abstraction_total declarations kn instance arities owner marker u nrec source accessible parameters)
   as[preferred chosen].
 assert(chosen_exec:template_nested_positivity declarations kn instance arities
   (nt_abstract owner marker u nrec parameters source) ↦ preferred)
   by(now apply template_nested_positivity_graph_value).
 destruct preferred as [output|].
 - destruct(nested_template_abstraction_sound declarations kn instance arities owner marker u nrec _ _ _ chosen)
     as[abstracted]. destruct(fields output abstracted)as[accepted field]. destruct accepted.
   + exists true. split.
     * eapply nested_candidate_preferred_accepts; eassumption.
     * split; [intro unused;apply sq;exists output;now split|intro unused;reflexivity].
   + exists fallback. split; [|exact fallback_correct].
     unfold nested_candidate_preferred. eapply orec_returns_bind.
     * now apply nested_candidate_lift_returns.
     * eapply orec_returns_bind; [exact field|exact fallback_exec].
 - exists fallback. split; [|exact fallback_correct].
   unfold nested_candidate_preferred. eapply orec_returns_bind with(x:=None); [|exact fallback_exec].
   now apply nested_candidate_lift_returns.
Qed.
End Preferred.

(** Keep lifted computations opaque while proving recursive-worker invariants. *)
Lemma nested_candidate_lift_ind {Q R} q pre post {A}(p:partial A)
 (k:A->orec Q R(R q)) :
 (forall result,p ↦ result -> orec_ind_step q pre post(k result)) ->
 orec_ind_step q pre post(orec_bind(o_lift p)k).
Proof.
 intro checked. cbn[o_lift orec_bind orec_ind_step]. intro domain.
 apply checked. apply(proj2(hasdef_equiv _ _ domain)). reflexivity.
Qed.
