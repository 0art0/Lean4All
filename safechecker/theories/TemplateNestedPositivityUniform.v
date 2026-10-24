(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity PartialFixpointGraph.
From Partial Require Import Util Partial PFix.

(** This relation records the actual head reductions chosen by the raw worker.
    Relating them to PCUIC reduction is a separate typed reflection obligation. *)
Inductive nested_uniform_reduction declarations : Ast.term -> Ast.term -> Type :=
| nur_refl t : nested_uniform_reduction declarations t t
| nur_step t next result : direct_positivity_reduct declarations t = Some next ->
    nested_uniform_reduction declarations next result ->
    nested_uniform_reduction declarations t result.

Section UniformWorker.
Context (declarations : Ast.Env.global_declarations) (kn : kername)
 (u : Instance.t) (arities : list nat).
Let worker := nested_template_body declarations kn u arities.
Definition nested_uniform_pre q := match q with nt_uniform _ _ => True | _ => False end.
Definition nested_uniform_post q : nested_template_response q -> Prop :=
 match q with nt_uniform args parameters => fun accepted => accepted = true ->
 squash (All2 (nested_uniform_reduction declarations) args parameters)
 | _ => fun _ => True end.
Lemma nested_uniform_worker_sound : funind worker nested_uniform_pre nested_uniform_post.
Proof.
 intros q pre. destruct q; try contradiction.
 destruct args as [|arg args], parameters as [|expected parameters];
 cbn [worker nested_template_body nested_template_uniform_body orec_ind_step nested_uniform_post];
 try (intro impossible; discriminate).
 - intros _. constructor. constructor.
 - destruct (eqb arg expected) eqn:same.
   + apply eqb_eq in same. subst arg. split; [exact I|].
     intros result good accepted. destruct (good accepted) as [rest].
     constructor. constructor; [constructor|exact rest].
   + destruct (direct_positivity_reduct declarations arg) as [next|] eqn:reduced;
       cbn [orec_ind_step nested_uniform_post]; [|intro impossible; discriminate].
     split; [exact I|]. intros result good accepted. destruct (good accepted) as [rest].
     inversion rest; subst. constructor. constructor; [eapply nur_step; eassumption|assumption].
Qed.
Theorem nested_template_uniform_sound args parameters :
 graph worker (nt_uniform args parameters) true ->
 squash (All2 (nested_uniform_reduction declarations) args parameters).
Proof.
 intro execution. exact (funind_graph worker nested_uniform_pre nested_uniform_post (nt_uniform args parameters) true
 nested_uniform_worker_sound I execution eq_refl).
Qed.

Theorem nested_template_uniform_complete args parameters :
 All2 (nested_uniform_reduction declarations) args parameters ->
 graph worker (nt_uniform args parameters) true.
Proof.
 intro supported. induction supported as [|arg expected args parameters same rest tail].
 - constructor.
 - induction same as [term|source next target reduced same ih].
   + unfold graph. apply orec_returns_graph. cbn [worker nested_template_body nested_template_uniform_body].
     rewrite eqb_refl. eapply returns_call; [exact tail|constructor].
   + unfold graph. apply orec_returns_graph. cbn [worker nested_template_body nested_template_uniform_body].
     destruct (eqb source target).
     * eapply returns_call; [exact tail|constructor].
     * rewrite reduced. eapply returns_call; [exact ih|constructor].
Qed.
(** Termination is conditional only on accessibility of the selected reduction
    for the original arguments. Typed normalization can discharge this premise. *)
Theorem nested_template_uniform_total args parameters :
 All (Acc (fun next source => direct_positivity_reduct declarations source = Some next)) args ->
 exists accepted, graph worker (nt_uniform args parameters) accepted.
Proof.
 intro normal. revert parameters.
 induction normal as [|arg args accessible normal tail]; intros parameters.
 - destruct parameters; eexists; constructor.
 - destruct parameters as [|expected parameters]; [eexists; constructor|].
   induction accessible as [arg descendants ih].
   destruct (eqb arg expected) eqn:same.
   + destruct (tail parameters) as [accepted execution]. exists accepted.
     unfold graph. apply orec_returns_graph.
     cbn [worker nested_template_body nested_template_uniform_body]. rewrite same.
     eapply returns_call; [exact execution|constructor].
   + destruct (direct_positivity_reduct declarations arg) as [next|] eqn:step.
     * destruct (ih next eq_refl) as [accepted execution]. exists accepted.
       unfold graph. apply orec_returns_graph.
       cbn [worker nested_template_body nested_template_uniform_body]. rewrite same, step.
       eapply returns_call; [exact execution|constructor].
     * exists false. unfold graph.
       cbn [worker nested_template_body nested_template_uniform_body]. rewrite same, step. constructor.
Qed.
End UniformWorker.
