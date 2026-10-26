(* Distributed under the terms of the MIT license. *)
(** Postconditions for partial executions with an independent result predicate.
    These rules establish rejection/acceptance properties of completed runs;
    they do not assert termination. Candidate coverage therefore needs neither
    a source-normality premise nor accessibility of unexplored field calls. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.SafeChecker Require Import PartialFixpoint PartialFixpointGraph
 TemplateNestedPositivityAbstractionCandidates TemplateNestedPositivityCandidateSearch.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Post.
Context {Q:Type}{R:Q->Type}(recursive_post:forall q,R q->Prop).
Fixpoint nested_orec_post {A}(tree:orec Q R A)(post:A->Prop):Prop:=
 match tree with
 | o_ret value=>post value
 | o_grd P k=>forall h,nested_orec_post(k h)post
 | o_rec q k=>True /\ forall value,recursive_post q value -> nested_orec_post(k value)post
 end.
Lemma nested_orec_post_true {A}(tree:orec Q R A):nested_orec_post tree(fun _=>True).
Proof. induction tree;cbn;[exact I|intro;apply H|split;[exact I|intros;apply H]]. Qed.
Lemma nested_orec_post_weaken {A}(tree:orec Q R A)(P P':A->Prop):
 nested_orec_post tree P ->(forall a,P a->P' a)->nested_orec_post tree P'.
Proof.
 induction tree;cbn;intros ready imply.
 - now apply imply.
 - intro h. eapply H;[apply ready|exact imply].
 - split;[exact I|]. intros value checked. eapply H;[exact(proj2 ready value checked)|exact imply].
Qed.
Lemma nested_orec_post_forall {A B}(tree:orec Q R A)(P:B->A->Prop):
 (forall b,nested_orec_post tree(P b))->nested_orec_post tree(fun a=>forall b,P b a).
Proof.
 induction tree;cbn;intro ready.
 - exact ready.
 - intro h. apply H. intro b. exact(ready b h).
 - split;[exact I|]. intros value checked. apply H. intro b. exact(proj2(ready b)value checked).
Qed.
Lemma nested_orec_post_bind {A B}(tree:orec Q R A)(k:A->orec Q R B)(P:A->Prop)(post:B->Prop):
 nested_orec_post tree P ->(forall a,P a->nested_orec_post(k a)post)->
 nested_orec_post(orec_bind tree k)post.
Proof.
 induction tree;cbn;intros ready next.
 - exact(next _ ready).
 - intro h. eapply H;[apply ready|exact next].
 - split;[exact I|]. intros value checked. eapply H;[exact(proj2 ready value checked)|exact next].
Qed.
Lemma nested_orec_post_lift {A}(p:partial A)(post:A->Prop):
 (forall value,p ↦ value->post value)->nested_orec_post(o_lift p)post.
Proof.
 intro valid. cbn[o_lift nested_orec_post]. intro domain.
 apply valid. apply(proj2(hasdef_equiv _ _ domain)). reflexivity.
Qed.
Lemma nested_orec_post_ind q (tree:orec Q R(R q)):
 nested_orec_post tree(recursive_post q) -> orec_ind_step q(fun _=>True)recursive_post tree.
Proof. induction tree;cbn;[trivial|intros ready h;apply H,ready|intros[_ ready];split;[exact I|intros;apply H;now apply ready]]. Qed.
End Post.
Section Candidate.
Context {Q:Type}{R:Q->Type}(post:forall q,R q->Prop)
 (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(parameters:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool).
Lemma nested_candidate_search_post candidates output:
 In output candidates -> nested_orec_post post(check output)(fun result=>result=true)->
 nested_orec_post post(nested_candidate_search check candidates)(fun result=>result=true).
Proof.
 induction candidates as[|head tail ih];intros member checked;[contradiction|].
 cbn[nested_candidate_search]. destruct member as[<-|member].
 - eapply nested_orec_post_bind;[exact checked|]. intros result ->. reflexivity.
 - eapply nested_orec_post_bind;[apply nested_orec_post_true|]. intros[|]unused;[reflexivity|]. now apply ih.
Qed.
Lemma nested_candidate_preferred_post output
 (abstracted:TemplateNestedPositivityAbstraction.nested_raw_abstraction declarations owner marker u nrec parameters source output)
 (checked:nested_orec_post post(check output)(fun result=>result=true)):
 nested_orec_post post(nested_candidate_preferred declarations kn instance arities owner marker u nrec parameters source check)
  (fun result=>result=true).
Proof.
 assert(fallback:nested_orec_post post(nested_candidate_fallback declarations kn instance arities owner marker u nrec parameters source check)
  (fun result=>result=true)).
 { unfold nested_candidate_fallback. eapply nested_orec_post_bind with(P:=fun results=>In output results).
   - apply nested_orec_post_lift. intros results enumerated.
     eapply nested_abstraction_candidates_complete;[exact abstracted|].
     exact(proj2(computational_pfix_graph_iff _ _ _)enumerated).
   - intros results member. eapply nested_candidate_search_post;eassumption. }
 unfold nested_candidate_preferred.
 eapply nested_orec_post_bind;[apply nested_orec_post_true|].
 intros[preferred|]unused;[|exact fallback].
 eapply nested_orec_post_bind;[apply nested_orec_post_true|].
 intros[|]unused2;[reflexivity|exact fallback].
Qed.
End Candidate.
