(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import TemplateConversionPartial TemplateConversionParityTests TemplateConversionTests.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From Partial Require Import Partial PFix.
Set Default Goal Selector "!".

(** A bounded observer is used only to reflect finite test executions into
    call-graph proofs. It is not the implementation of the partial checker. *)
Section Observation.
Context {Q : Type} {R : Q -> Type} (step : forall q, orec Q R (R q)).
Fixpoint observe_tree {X} (call : forall q, option (R q)) (tree : orec Q R X) : option X :=
 match tree with
 | o_ret result => Some result
 | o_grd _ _ => None
 | o_rec q k => match call q with
   | Some result => observe_tree call (k result)
   | None => None
   end
 end.
Fixpoint observe (depth : nat) (q : Q) : option (R q) :=
 match depth with
 | 0 => None
 | S depth => observe_tree (observe depth) (step q)
 end.
Lemma observe_tree_graph call
 (calls : forall q result, call q = Some result -> graph step q result)
 a (tree : orec Q R (R a)) result :
 observe_tree call tree = Some result -> orec_graph step tree result.
Proof.
 induction tree as [r | P k ih | q k ih] in result |- *; cbn.
 - intro same. inversion same; subst result. exact (@ret_graph Q R step a r).
 - discriminate.
 - destruct (call q) as [r|] eqn:called; [|discriminate].
   intro rest. eapply (@rec_graph Q R step a q k r).
   + apply calls. exact called.
   + apply ih. exact rest.
Qed.
Lemma observe_graph depth q result :
 observe depth q = Some result -> graph step q result.
Proof.
 induction depth as [|depth ih] in q, result |- *; [discriminate|].
 cbn. apply observe_tree_graph. exact ih.
Qed.
End Observation.

Ltac template_graph :=
 match goal with
 | |- @orec_graph ?Q ?R ?step ?q (?step ?q) ?result =>
   apply (@observe_graph Q R step 256 q result); vm_compute; reflexivity
 end.

Definition partial_beta_request :=
 request_compare [] (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.mkApps (Ast.tLambda {| binder_name := nAnon; binder_relevance := Relevant |}
     (Ast.tSort Sort.type0) (Ast.tRel 0)) [Ast.tSort Sort.type0])
   (Ast.tSort Sort.type0).

Lemma partial_beta_graph :
 graph (TemplatePartial.step [] TemplateConversion.template_exact_universes)
   partial_beta_request (Some true).
Proof. unfold graph. template_graph. Qed.

Example partial_beta_computes :
 value (template_partial_run [] TemplateConversion.template_exact_universes partial_beta_request)
   (ex_intro _ _ partial_beta_graph) = Some true.
Proof. vm_compute. reflexivity. Qed.

(** The shortcut must not beta-reduce an ignored proof argument. The raw
    omega term is intentional: this exercises the implementation's irrelevance
    branch, without claiming that omega is well typed. *)
Definition partial_omega :=
 let self := Ast.tLambda {| binder_name := nAnon; binder_relevance := Relevant |}
   (Ast.tSort Sort.type0) (Ast.mkApps (Ast.tRel 0) [Ast.tRel 0]) in
 Ast.mkApps self [self].
Definition partial_irrelevant_request :=
 request_compare [] (Ast.tRel 0) sSProp partial_omega (Ast.tRel 0).
Lemma partial_irrelevant_graph :
 graph (TemplatePartial.step [] TemplateConversion.template_exact_universes)
   partial_irrelevant_request (Some true).
Proof. unfold graph. template_graph. Qed.
Example partial_irrelevant_computes :
 value (template_partial_run [] TemplateConversion.template_exact_universes partial_irrelevant_request)
   (ex_intro _ _ partial_irrelevant_graph) = Some true.
Proof. vm_compute. reflexivity. Qed.

(** Oracle failure is a defined result, rather than nontermination. *)
Definition partial_oracle_request :=
 request_compare [] (Ast.tSort (Sort.super Sort.type0))
   (Sort.super (Sort.super Sort.type0))
   (Ast.tSort Sort.type0) (Ast.tSort (Sort.super Sort.type0)).
Lemma partial_oracle_graph :
 graph (TemplatePartial.step [] TemplateConversion.template_exact_universes)
   partial_oracle_request None.
Proof. unfold graph. template_graph. Qed.
Example partial_oracle_failure_computes :
 value (template_partial_run [] TemplateConversion.template_exact_universes partial_oracle_request)
   (ex_intro _ _ partial_oracle_graph) = None.
Proof. vm_compute. reflexivity. Qed.

(** Exercise actual recursive fixed-point calls, through an opaque graph
    witness, rather than accepting through the positive shortcut. *)
Definition partial_beta_head_request :=
 request_whnf []
   (Ast.mkApps (Ast.tLambda {| binder_name := nAnon; binder_relevance := Relevant |}
     (Ast.tSort Sort.type0) (Ast.tRel 0)) [Ast.tSort Sort.type0]).
Lemma partial_beta_head_graph :
 graph (TemplatePartial.step [] TemplateConversion.template_exact_universes)
   partial_beta_head_request (Some (Ast.tSort Sort.type0)).
Proof. unfold graph. template_graph. Qed.
Example partial_beta_head_computes :
 value (template_partial_run [] TemplateConversion.template_exact_universes partial_beta_head_request)
   (ex_intro _ _ partial_beta_head_graph) = Some (Ast.tSort Sort.type0).
Proof. vm_compute. reflexivity. Qed.

Definition partial_indexed_data_request :=
 request_whnf
   [Ast.Env.vass direct_irrelevant_name
     (Ast.mkApps (Ast.tInd direct_indexed_data_ind []) [direct_true])]
   (direct_indexed_data_case (Ast.tRel 0)).
Lemma partial_indexed_data_graph :
 graph (TemplatePartial.step direct_indexed_data_env TemplateConversion.template_exact_universes)
   partial_indexed_data_request (Some (direct_indexed_data_case (Ast.tRel 0))).
Proof. unfold graph. template_graph. Qed.
Example partial_indexed_data_computes :
 value (template_partial_run direct_indexed_data_env TemplateConversion.template_exact_universes
   partial_indexed_data_request) (ex_intro _ _ partial_indexed_data_graph) =
 Some (direct_indexed_data_case (Ast.tRel 0)).
Proof. vm_compute. reflexivity. Qed.
