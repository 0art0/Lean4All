(* Distributed under the terms of the MIT license. *)
(** A completed preferred/fallback search covers every typed abstraction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.SafeChecker Require Import PartialFixpoint PartialFixpointGraph
 TemplateNestedPositivityExecutionPost TemplateNestedPositivityTypedCandidates
 TemplateNestedPositivityTypedCandidatesComplete TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityCandidateSearch.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_typed_candidate_preferred_post {Q:Type}{R:Q->Type}(post:forall q,R q->Prop)
 declarations run owner marker u nrec Γ parameters source(check:Ast.term->orec Q R bool)output
 (abstracted:nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters source output)
 (checked:nested_orec_post post(check output)(fun result=>result=true)):
 nested_orec_post post(nested_typed_candidate_preferred declarations run owner marker u nrec Γ parameters source check)
  (fun result=>result=true).
Proof.
 assert(fallback:nested_orec_post post
   (orec_bind(o_lift(nested_typed_candidates declarations run owner marker u nrec Γ parameters source))
     (nested_candidate_search check))(fun result=>result=true)).
 { eapply nested_orec_post_bind with(P:=fun results=>In output results).
   - apply nested_orec_post_lift. intros results enumerated.
     eapply nested_typed_abstraction_candidates_complete;[exact abstracted|].
     exact(proj2(computational_pfix_graph_iff _ _ _)enumerated).
   - intros results member. eapply nested_candidate_search_post;eassumption. }
 unfold nested_typed_candidate_preferred.
 eapply nested_orec_post_bind;[apply nested_orec_post_true|].
 intros[preferred|]unused;[|exact fallback].
 eapply nested_orec_post_bind;[apply nested_orec_post_true|].
 intros[|]unused2;[reflexivity|exact fallback].
Qed.
