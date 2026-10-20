(* Distributed under the terms of the MIT license. *)
(** Supplied sorts are observed only through proof irrelevance. Relabeling
    those sorts preserves finite executions, including function eta calls. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section BindEdge.
Context {A : Type} {B : A -> Type} (f : forall a, orec A B (B a)).
Lemma template_orec_bind_edge {X a} (tree : orec A B X)
 (k : X -> orec A B (B a)) x child :
 orec_returns f tree x -> orec_lt f child (k x) ->
 orec_lt f child (orec_bind tree k).
Proof.
 intro execution. induction execution; cbn; intro lower.
 - exact lower.
 - eapply guard_lt. apply IHexecution. exact lower.
 - eapply rec_lt; [exact H|]. apply IHexecution. exact lower.
Qed.
End BindEdge.

Section Relevance.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_bind_none {X Y} (tree : TemplateSplit.action X)
 (k : X -> TemplateSplit.action Y) :
 exec tree None -> exec (TemplateSplit.bind tree k) None.
Proof.
 intro failed. unfold TemplateSplit.bind.
 eapply orec_returns_bind; [exact failed|constructor].
Qed.

Lemma template_split_bind_inv {X Y} (tree : TemplateSplit.action X)
 (k : X -> TemplateSplit.action Y) result :
 exec (TemplateSplit.bind tree k) result ->
 (exec tree None /\ result = None) \/
 exists x, exec tree (Some x) /\ exec (k x) result.
Proof.
 intro execution.
 destruct (orec_returns_bind_inv body tree _ result execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|].
   symmetry. exact (orec_returns_ret_inv body None result last).
Qed.

Lemma template_split_call_inv q result :
 exec (o_rec q o_ret) result -> graph body q result.
Proof.
 intro execution.
 destruct (orec_returns_call_inv body q o_ret result execution) as [value [called returned]].
 apply (orec_returns_ret_inv body) in returned. now subst result.
Qed.

Lemma template_split_bind_edge {X Γ A s Δ B r t u}
 (tree : TemplateSplit.action X) (k : X -> TemplateSplit.action bool) x child :
 exec tree (Some x) ->
 @orec_lt _ _ body (split_compare Γ A s Δ B r t u) child (k x) ->
 @orec_lt _ _ body (split_compare Γ A s Δ B r t u) child (TemplateSplit.bind tree k).
Proof.
 intros first next. unfold TemplateSplit.bind.
 eapply (@template_orec_bind_edge template_split_request template_split_response body
   (option X) (split_compare Γ A s Δ B r t u)); [exact first|exact next].
Qed.

Definition template_split_relevance_statement q : Prop :=
 match q with
 | split_compare Γ A s Δ B r t u => forall result,
   graph body (split_compare Γ A s Δ B r t u) result -> forall s' r',
   Sort.is_sprop s = Sort.is_sprop s' -> Sort.is_sprop r = Sort.is_sprop r' ->
   graph body (split_compare Γ A s' Δ B r' t u) result
 | _ => True
 end.

Lemma template_split_relevance_accessible q :
 Acc (partial_lt body) q -> template_split_relevance_statement q.
Proof.
 intro accessible. induction accessible as [q edges earlier].
 destruct q as [q|Γ A s Δ B r t u|Γ Δ t u]; try exact I.
 intros result execution s' r' left_flag right_flag.
 apply orec_graph_returns in execution.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) result) in execution.
 apply (orec_returns_graph body (split_compare Γ A s' Δ B r' t u)).
 change (exec (TemplateSplit.compare_step declarations universes Γ A s' Δ B r' t u) result).
 unfold TemplateSplit.compare_step in execution |- *.
 destruct (template_partial_shortcut t u) eqn:shortcut; [exact execution|].
 rw -left_flag -right_flag.
 destruct (Sort.is_sprop s && Sort.is_sprop r) eqn:irrelevant; [exact execution|].
 destruct (template_split_bind_inv _ _ _ execution)
   as [[failed ->]|[left_type [exposed_left rest]]].
 - apply template_split_bind_none. exact failed.
 - eapply template_split_bind; [exact exposed_left|].
   destruct (template_split_bind_inv _ _ _ rest)
     as [[failed ->]|[right_type [exposed_right rest']]].
   + apply template_split_bind_none. exact failed.
   + eapply template_split_bind; [exact exposed_right|].
     destruct left_type; destruct right_type; try exact rest'.
     destruct (eqb (binder_relevance na) (binder_relevance na0)) eqn:names; [|exact rest'].
     destruct (template_split_bind_inv _ _ _ rest')
       as [[failed ->]|[f [headed_left rest'']]].
     * apply template_split_bind_none. exact failed.
     * eapply template_split_bind; [exact headed_left|].
       destruct (template_split_bind_inv _ _ _ rest'')
         as [[failed ->]|[g [headed_right tail]]].
       -- apply template_split_bind_none. exact failed.
       -- eapply template_split_bind; [exact headed_right|].
          apply template_split_compare.
          set (child := split_compare (Ast.Env.vass na left_type1 :: Γ) left_type2 s
            (Ast.Env.vass na0 right_type1 :: Δ) right_type2 r
            (Ast.mkApps (Ast.lift 1 0 f) [Ast.tRel 0])
            (Ast.mkApps (Ast.lift 1 0 g) [Ast.tRel 0])).
          assert (lower : partial_lt body child (split_compare Γ A s Δ B r t u)).
          { unfold partial_lt.
            change (@orec_lt _ _ body (split_compare Γ A s Δ B r t u) child
              (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u)).
            unfold TemplateSplit.compare_step. rw shortcut irrelevant.
            eapply template_split_bind_edge; [exact exposed_left|].
            eapply template_split_bind_edge; [exact exposed_right|].
            cbn [binder_relevance]. rw names.
            eapply template_split_bind_edge; [exact headed_left|].
            eapply template_split_bind_edge; [exact headed_right|].
            exact (@top_lt template_split_request template_split_response body
              (split_compare Γ A s Δ B r t u) child o_ret). }
          apply (earlier child lower result).
          ++ exact (template_split_call_inv child result tail).
          ++ exact left_flag.
          ++ exact right_flag.
Qed.

Theorem template_split_compare_relevance Γ A s Δ B r s' r' t u result :
 Sort.is_sprop s = Sort.is_sprop s' -> Sort.is_sprop r = Sort.is_sprop r' ->
 graph body (split_compare Γ A s Δ B r t u) result ->
 graph body (split_compare Γ A s' Δ B r' t u) result.
Proof.
 intros left_flag right_flag execution.
 apply (template_split_relevance_accessible (split_compare Γ A s Δ B r t u)
   (partial_lt_acc body _ (ex_intro _ result execution)) result execution s' r' left_flag right_flag).
Qed.
End Relevance.
