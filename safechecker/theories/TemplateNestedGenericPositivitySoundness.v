(* Distributed under the terms of the MIT license. *)
(** Generic runs produce certificates whose every opened constructor is checked
    with residual parameters quantified. The abstraction witness preserves the
    original source and records the exact adapter, rather than treating its
    output as an ordinary source abstraction. Typed reflection remains separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateIndCheck PartialFixpoint TemplateConversion TemplateDirectPositivity TemplateNestedPositivityReduction
 TemplateNestedPositivity TemplateNestedPositivityAbstraction TemplateNestedPositivityUniform
 TemplateNestedPositivityFresh.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityRawSoundness
 TemplateNestedPositivityExhaustive TemplateNestedGenericPositivity.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_generic_abstraction declarations ind marker md nrec source output :=
 ∑ abstracted, nested_reduction_abstraction declarations ind marker md nrec source abstracted *
   (output = nested_template_generic_source md nrec abstracted).
Definition nested_generic_argument declarations kn instance arities :=
 nested_raw_argument_using declarations kn instance arities (nested_generic_abstraction declarations).
Definition nested_generic_constructor declarations kn instance arities :=
 nested_raw_constructor_using declarations kn instance arities (nested_generic_abstraction declarations).


Section Soundness.
Context (declarations : Ast.Env.global_declarations) (kn : kername)
 (instance : Instance.t) (arities : list nat).
Let worker := nested_generic_body declarations kn instance arities.
Let generic_search := nested_generic_constructor_search nested_direct_constructor_search.
Definition nested_generic_post q : nested_template_response q -> Prop :=
 match q with
 | nt_argument heads depth t => fun accepted => accepted = true ->
     squash (nested_generic_argument declarations kn instance arities heads depth t)
 | nt_constructor heads depth head u reduce t => fun accepted => accepted = true ->
     squash (nested_generic_constructor declarations kn instance arities heads depth head u reduce t)
 | nt_abstract owner marker u nrec parameters t => fun result => forall output, result=Some output ->
     squash (nested_raw_abstraction declarations owner marker u nrec parameters t output)
 | nt_uniform args parameters => fun accepted => accepted=true ->
     squash (All2 (nested_uniform_reduction declarations) args parameters)
 | nt_fresh candidate heads args sources => fun result =>
     nested_template_freshb declarations kn result heads args sources = true
 end.
Definition nested_generic_fields heads depth ind marker u md nrec actual sources :=
 All (fun source => ∑ abstracted,
   nested_generic_abstraction declarations ind marker md nrec source abstracted *
   nested_generic_constructor declarations kn instance arities ((marker,u)::heads) depth marker u true
     (Ast.subst0 (List.rev actual) (subst_instance u abstracted))) sources.

Lemma nested_generic_constructors_sound heads depth ind marker u md nrec actual sources q
 (k : bool -> orec nested_template_request nested_template_response (nested_template_response q)) :
 orec_ind_step q (fun _ => True) nested_generic_post (k false) ->
 (nested_generic_fields heads depth ind marker u md nrec actual sources ->
  orec_ind_step q (fun _ => True) nested_generic_post (k true)) ->
 orec_ind_step q (fun _ => True) nested_generic_post
   (orec_bind (nested_exhaustive_constructors_with generic_search heads depth ind marker u md nrec actual sources) k).
Proof.
 revert k. induction sources as [|source sources ih]; intros k failed accepted;
 cbn [nested_exhaustive_constructors_with generic_search nested_generic_constructor_search nested_direct_constructor_search nested_template_call orec_bind orec_ind_step nested_generic_post].
 - apply accepted. constructor.
 - split; [exact I|]. intros [abstracted|] checked; [|exact failed].
   destruct (checked abstracted eq_refl) as [abstracts]. split; [exact I|].
   intros [|] positive; [|exact failed]. destruct (positive eq_refl) as [fields].
   apply ih; [exact failed|]. intros rest. apply accepted. constructor; [|exact rest].
   exists (nested_template_generic_source md nrec abstracted). split; [|exact fields].
   exists abstracted. split; [exact abstracts|reflexivity].
Qed.

Lemma nested_generic_prefixes_sound heads depth ind marker u md actual sources candidates q
 (k : bool -> orec nested_template_request nested_template_response (nested_template_response q)) :
 orec_ind_step q (fun _ => True) nested_generic_post (k false) ->
 (forall nrec, In nrec candidates -> nested_generic_fields heads depth ind marker u md nrec actual sources ->
   orec_ind_step q (fun _ => True) nested_generic_post (k true)) ->
 orec_ind_step q (fun _ => True) nested_generic_post
   (orec_bind (nested_exhaustive_prefixes_with generic_search heads depth ind marker u md actual sources candidates) k).
Proof.
 revert k. induction candidates as [|nrec candidates ih]; intros k failed accepted;
 cbn [nested_exhaustive_prefixes_with orec_bind].
 - exact failed.
 - apply nested_ind_bind_assoc. apply nested_generic_constructors_sound.
   + apply ih; [exact failed|]. intros n member fields. apply (accepted n); [now right|exact fields].
   + intros fields. apply (accepted nrec); [now left|exact fields].
Qed.
Lemma nested_generic_open_sound heads depth t ind u args
 (shape : AstUtils.decompose_app t = (Ast.tInd ind u,args)) :
 orec_ind_step (nt_argument heads depth t) (fun _ => True) nested_generic_post
   (nested_exhaustive_open_with declarations kn generic_search heads depth ind u args).
Proof.
 unfold nested_exhaustive_open_with.
 destruct (template_inductive declarations ind) as [[md body]|] eqn:found;
 [|cbn [orec_ind_step nested_generic_post]; intro impossible; discriminate].
 fold (nested_raw_open_valid kn depth ind u args md body).
 destruct (nested_raw_open_valid kn depth ind u args md body) eqn:valid;
 [|cbn [orec_ind_step nested_generic_post]; intro impossible; discriminate].
 cbn [nested_template_call orec_ind_step nested_generic_post]. split; [exact I|].
 intros marker fresh. apply nested_ind_bind_return. apply nested_generic_prefixes_sound.
 - cbn [orec_ind_step nested_generic_post]. intro impossible. discriminate.
 - intros nrec candidate fields. cbn [orec_ind_step nested_generic_post]. intros _. apply sq.
   eapply nrp_nested; eassumption.
Qed.

Lemma nested_generic_worker_sound : funind worker (fun _ => True) nested_generic_post.
Proof.
 intros q _. destruct q.
 - unfold worker, nested_generic_body, nested_generic_body_with, nested_exhaustive_argument_body_with.
   destruct (nested_template_absent kn depth t) eqn:absent.
   + cbn [orec_ind_step nested_generic_post]. intros _. apply sq. now apply nrp_closed.
   + assert (reduce : orec_ind_step (nt_argument heads depth t) (fun _ => True) nested_generic_post
       (match nested_template_reduct declarations t with
        | Some next => nested_template_call (nt_argument heads depth next) o_ret
        | None => o_ret false end)).
     { destruct (nested_template_reduct declarations t) as [next|] eqn:step;
       cbn [nested_template_call orec_ind_step nested_generic_post].
       - split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [proof].
         apply sq. eapply nrp_reduction; eassumption.
       - intro impossible. discriminate. }
     assert (fallback : orec_ind_step (nt_argument heads depth t) (fun _ => True) nested_generic_post
       (let '(head,args) := AstUtils.decompose_app t in
        match head with
        | Ast.tInd ind u =>
          if existsb (fun h => eqb h (ind,u)) heads then o_ret (forallb (nested_template_absent kn depth) args)
          else if eqb ind.(inductive_mind) kn then o_ret (direct_positive_occurrence kn instance arities t &&
            forallb (nested_template_absent kn depth) args)
          else nested_exhaustive_open_with declarations kn generic_search heads depth ind u args
        | _ => match nested_template_reduct declarations t with
          | Some next => nested_template_call (nt_argument heads depth next) o_ret
          | None => o_ret false end end)).
     { destruct (AstUtils.decompose_app t) as [head args] eqn:shape.
       destruct head; try exact reduce.
       destruct (existsb (fun h => eqb h (ind,u)) heads) eqn:member.
       - cbn [orec_ind_step nested_generic_post]. intros free. apply sq. eapply nrp_head; [exact shape| |exact free].
         apply existsb_exists in member as [h [present same]]. apply eqb_eq in same. now subst h.
       - destruct (eqb ind.(inductive_mind) kn).
         + cbn [orec_ind_step nested_generic_post]. intros accepted.
           apply andb_and in accepted as [recursive free]. apply sq. eapply nrp_recursive; eassumption.
         + now apply nested_generic_open_sound. }
     destruct t; try exact fallback.
     * destruct (nested_template_absent kn depth t1) eqn:domain;
         cbn [nested_template_call orec_ind_step nested_generic_post]; [|intro impossible; discriminate].
       split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [positive].
       apply sq. now apply nrp_product.
 - unfold worker, nested_generic_body, nested_generic_body_with, nested_template_constructor_body.
   assert (reduct : orec_ind_step (nt_constructor heads depth head u reduce t) (fun _ => True) nested_generic_post
    (if reduce then match nested_template_reduct declarations t with
      | Some next => nested_template_call (nt_constructor heads depth head u reduce next) o_ret
      | None => o_ret false end else o_ret false)).
   { destruct reduce; [|cbn [orec_ind_step nested_generic_post]; intro impossible; discriminate].
     destruct (nested_template_reduct declarations t) as [next|] eqn:step;
       cbn [nested_template_call orec_ind_step nested_generic_post]; [|intro impossible; discriminate].
     split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [positive].
     apply sq. eapply nrc_reduction; eassumption. }
   assert (fallback : orec_ind_step (nt_constructor heads depth head u reduce t) (fun _ => True) nested_generic_post
     (let '(h,args) := AstUtils.decompose_app t in
      if match h with Ast.tInd i v => eqb i head && eqb v u &&
          forallb (nested_template_absent kn depth) args | _ => false end
      then o_ret true else if reduce then match nested_template_reduct declarations t with
        | Some next => nested_template_call (nt_constructor heads depth head u reduce next) o_ret
        | None => o_ret false end else o_ret false)).
   { destruct (AstUtils.decompose_app t) as [h args] eqn:shape. destruct h; try exact reduct.
     destruct (eqb ind head && eqb u0 u && forallb (nested_template_absent kn depth) args) eqn:checks;
       [|exact reduct].
     apply andb_and in checks as [both free]. apply andb_and in both as [same instance_same].
     apply eqb_eq in same. apply eqb_eq in instance_same. subst ind u0.
     cbn [orec_ind_step nested_generic_post]. intros _. apply sq. eapply nrc_conclusion; eassumption. }
   destruct t; try exact fallback.
   + cbn [nested_template_call orec_ind_step nested_generic_post]. split; [exact I|].
     intros [|] checked; [|intro impossible; discriminate]. destruct (checked eq_refl) as [domain].
     split; [exact I|]. intros result checked_body accepted. destruct (checked_body accepted) as [body].
     apply sq. now apply nrc_product.
   + cbn [nested_template_call orec_ind_step nested_generic_post]. split; [exact I|].
     intros result checked accepted. destruct (checked accepted) as [body]. apply sq. now apply nrc_let.
 - eapply nested_ind_step_strengthen with (pre:=nested_abstraction_pre)
     (post:=nested_abstraction_post declarations).
   + intros. exact I.
   + intros request result ready accepted. destruct request; cbn in ready |- *; try contradiction; exact accepted.
   + intros result accepted. exact accepted.
   + exact (nested_abstraction_worker_sound declarations kn instance arities
       (nt_abstract owner marker u nrec parameters t) I).
 - eapply nested_ind_step_strengthen with (pre:=nested_uniform_pre)
     (post:=nested_uniform_post declarations).
   + intros. exact I.
   + intros request result ready accepted. destruct request; cbn in ready |- *; try contradiction; exact accepted.
   + intros result accepted. exact accepted.
   + exact (nested_uniform_worker_sound declarations kn instance arities (nt_uniform args parameters) I).
 - eapply nested_ind_step_strengthen with (pre:=nested_fresh_pre)
     (post:=nested_fresh_post declarations kn).
   + intros. exact I.
   + intros request result ready accepted. destruct request; cbn in ready |- *; try contradiction; exact accepted.
   + intros result accepted. exact accepted.
   + exact (nested_fresh_worker_sound declarations kn instance arities (nt_fresh candidate heads args sources) I).
Qed.

Theorem nested_generic_argument_raw_sound heads depth t :
 graph worker (nt_argument heads depth t) true ->
 squash (nested_generic_argument declarations kn instance arities heads depth t).
Proof.
 intro execution.
 exact (funind_graph worker (fun _ => True) nested_generic_post (nt_argument heads depth t) true nested_generic_worker_sound I execution eq_refl).
Qed.
Theorem nested_generic_constructor_raw_sound heads depth head u reduce t :
 graph worker (nt_constructor heads depth head u reduce t) true ->
 squash (nested_generic_constructor declarations kn instance arities heads depth head u reduce t).
Proof.
 intro execution.
 exact (funind_graph worker (fun _ => True) nested_generic_post (nt_constructor heads depth head u reduce t) true nested_generic_worker_sound I execution eq_refl).
Qed.
End Soundness.

(** Public execution result, retaining generic certificates at every recursive
    opening. This does not identify them with the older actual-only rule. *)
Theorem template_nested_generic_argument_certified declarations kn instance arities depth t :
 template_nested_generic_argument declarations kn instance arities depth t ↦ true ->
 squash (nested_generic_argument declarations kn instance arities [] depth t).
Proof.
 intro execution. apply nested_generic_argument_raw_sound.
 exact (proj2 (computational_pfix_graph_iff _ _ _) execution).
Qed.
