(* Distributed under the terms of the MIT license. *)
(** Accepted executions produce structural raw positivity certificates. The
    certificate records original abstraction/uniformity, a fresh symbolic head,
    an admissible prefix, and every instantiated constructor. The PCUIC interpretation
    of symbolic fields is in TemplateNestedPositivityFieldInterpretation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateIndCheck PartialFixpoint TemplateConversion TemplateDirectPositivity TemplateNestedPositivityReduction
 TemplateNestedPositivity TemplateNestedPositivityAbstraction TemplateNestedPositivityUniform
 TemplateNestedPositivityFresh.
From Partial Require Import Util Partial PFix.
Local Open Scope type_scope.

Definition nested_raw_open_valid kn depth ind u args md body :=
 let actual := firstn md.(Ast.Env.ind_npars) args in
 let nrec := nested_template_prefix kn actual in
 let singleton := match md.(Ast.Env.ind_bodies) with [_] => true | _ => false end in
 singleton && Nat.eqb ind.(inductive_ind) 0 && negb (eqb ind.(inductive_mind) kn) &&
 Nat.eqb md.(Ast.Env.ind_npars) (template_assumptions md.(Ast.Env.ind_params)) &&
 Nat.eqb #|args| (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices)) &&
 nested_template_indices kn u md.(Ast.Env.ind_params) actual body.(Ast.Env.ind_indices) &&
 forallb (nested_template_absent kn depth) (skipn nrec args) &&
 Ast.closedn depth (Ast.mkApps (Ast.tInd ind u) args).

Section RawJudgments.
Context (declarations : Ast.Env.global_declarations) (kn : kername)
 (instance : Instance.t) (arities : list nat).
Context (abstraction : inductive -> inductive -> Ast.Env.mutual_inductive_body -> nat -> Ast.term -> Ast.term -> Type).
Inductive nested_raw_argument_using : list nested_template_head -> list bool -> nat -> Ast.term -> Type :=
| nrp_closed heads rec depth t : nested_template_absent kn depth t -> nested_raw_argument_using heads rec depth t
| nrp_product heads rec depth na A B : nested_template_absent kn depth A ->
 nested_raw_argument_using heads (nested_template_recursive declarations A :: rec) (S depth) B -> nested_raw_argument_using heads rec depth (Ast.tProd na A B)
| nrp_let heads rec depth na b A B : nested_raw_argument_using heads rec depth (Ast.subst0 [b] B) ->
 nested_raw_argument_using heads rec depth (Ast.tLetIn na b A B)
| nrp_head heads rec depth t ind u args : AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 In (ind,u) heads -> forallb (nested_template_absent kn depth) args -> nested_raw_argument_using heads rec depth t
| nrp_recursive heads rec depth t args ind u : AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 direct_positive_occurrence kn instance arities t -> forallb (nested_template_absent kn depth) args ->
 nested_raw_argument_using heads rec depth t
| nrp_reduction heads rec depth t next : nested_template_reduct declarations t = Some next ->
 nested_raw_argument_using heads rec depth next -> nested_raw_argument_using heads rec depth t
| nrp_nested heads rec depth t ind u args md body marker nrec :
 AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 template_inductive declarations ind = Some (md,body) ->
 nested_raw_open_valid kn depth ind u args md body ->
 nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) ->
 nested_template_freshb declarations kn marker heads args
   (map (nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 In nrec (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
   (S (nested_template_uniform_bound md) - nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))) ->
 All (fun source => ∑ abstracted,
   abstraction ind (mkInd marker 0) md nrec source abstracted *
   nested_raw_constructor_using ((mkInd marker 0,u)::heads) rec depth (mkInd marker 0) u true
     (Ast.subst0 (List.rev (firstn md.(Ast.Env.ind_npars) args)) (subst_instance u abstracted)))
   (map (nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 nested_raw_argument_using heads rec depth t
with nested_raw_constructor_using : list nested_template_head -> list bool -> nat -> inductive -> Instance.t -> bool -> Ast.term -> Type :=
| nrc_conclusion heads rec depth head u reduce t args :
 AstUtils.decompose_app t = (Ast.tInd head u,args) ->
 forallb (nested_template_absent kn depth) args -> nested_raw_constructor_using heads rec depth head u reduce t
| nrc_product heads rec depth head u reduce na A B : nested_raw_argument_using heads rec depth A ->
 nested_raw_constructor_using heads (nested_template_recursive declarations A :: rec) (S depth) head u reduce B ->
 nested_raw_constructor_using heads rec depth head u reduce (Ast.tProd na A B)
| nrc_let heads rec depth head u reduce na b A B :
 nested_raw_constructor_using heads rec depth head u reduce (Ast.subst0 [b] B) ->
 nested_raw_constructor_using heads rec depth head u reduce (Ast.tLetIn na b A B)
| nrc_reduction heads rec depth head u t next : nested_template_reduct declarations t = Some next ->
 nested_raw_constructor_using heads rec depth head u true next -> nested_raw_constructor_using heads rec depth head u true t.
End RawJudgments.

(** The inspection grammar is independent of the abstraction policy. The
    original reduction-based API remains this specialization during migration. *)
Definition nested_reduction_abstraction declarations ind marker md nrec source abstracted :=
 nested_raw_abstraction declarations ind marker(nested_template_instance md)nrec
   (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source abstracted.
Definition nested_raw_argument declarations kn instance arities :=
 nested_raw_argument_using declarations kn instance arities(nested_reduction_abstraction declarations).
Definition nested_raw_constructor declarations kn instance arities :=
 nested_raw_constructor_using declarations kn instance arities(nested_reduction_abstraction declarations).


Lemma nested_ind_step_strengthen {Q R} q (pre pre' : Q -> Prop)
 (post post' : forall q, R q -> Prop) (tree : orec Q R (R q))
 (ready : forall q, pre q -> pre' q)
 (calls : forall q r, pre q -> post' q r -> post q r)
 (result : forall r, post q r -> post' q r) :
 orec_ind_step q pre post tree -> orec_ind_step q pre' post' tree.
Proof.
 induction tree as [v|P k ih|request k ih]; cbn.
 - exact (result v).
 - intros checked h. apply ih. apply checked.
 - intros [before after]. split; [now apply ready|]. intros v accepted.
   apply ih. apply after. now apply calls.
Qed.

Lemma nested_ind_bind_return {Q R} q (pre : Q -> Prop)
 (post : forall q, R q -> Prop) (tree : orec Q R (R q)) :
 orec_ind_step q pre post (orec_bind tree o_ret) -> orec_ind_step q pre post tree.
Proof.
 induction tree as [v|P k ih|request k ih]; cbn.
 - trivial.
 - intros checked h. apply ih. apply checked.
 - intros [before after]. split; [exact before|]. intros v accepted. apply ih. now apply after.
Qed.

Section Soundness.
Context (declarations : Ast.Env.global_declarations) (kn : kername)
 (instance : Instance.t) (arities : list nat).
Let worker := nested_template_body declarations kn instance arities.
Definition nested_raw_post q : nested_template_response q -> Prop :=
 match q with
 | nt_argument heads bound rec depth t => fun accepted => accepted = true ->
     squash (nested_raw_argument declarations kn instance arities heads rec depth t)
 | nt_constructor heads bound rec depth head u reduce t => fun accepted => accepted = true ->
     squash (nested_raw_constructor declarations kn instance arities heads rec depth head u reduce t)
 | nt_abstract owner marker u nrec parameters t => fun result => forall output, result=Some output ->
     squash (nested_raw_abstraction declarations owner marker u nrec parameters t output)
 | nt_uniform args parameters => fun accepted => accepted=true ->
     squash (All2 (nested_uniform_reduction declarations) args parameters)
 | nt_fresh candidate heads args sources => fun result =>
     nested_template_freshb declarations kn result heads args sources = true
 end.
Definition nested_raw_fields heads rec depth ind marker u md nrec actual sources :=
 All (fun source => ∑ abstracted,
   nested_raw_abstraction declarations ind marker (nested_template_instance md) nrec
     (firstn nrec (map Ast.tRel (List.rev (seq 0 md.(Ast.Env.ind_npars))))) source abstracted *
   nested_raw_constructor declarations kn instance arities ((marker,u)::heads) rec depth marker u true
     (Ast.subst0 (List.rev actual) (subst_instance u abstracted))) sources.

Lemma nested_raw_constructors_sound heads bound rec depth ind marker u md nrec actual sources q
 (k : bool -> orec nested_template_request nested_template_response (nested_template_response q)) :
 orec_ind_step q (fun _ => True) nested_raw_post (k false) ->
 (nested_raw_fields heads rec depth ind marker u md nrec actual sources ->
  orec_ind_step q (fun _ => True) nested_raw_post (k true)) ->
 orec_ind_step q (fun _ => True) nested_raw_post
   (orec_bind (nested_template_constructors heads bound rec depth ind marker u md nrec actual sources) k).
Proof.
 revert k. induction sources as [|source sources ih]; intros k failed accepted;
 cbn [nested_template_constructors nested_template_call orec_bind orec_ind_step nested_raw_post].
 - apply accepted. constructor.
 - split; [exact I|]. intros [abstracted|] checked; [|exact failed].
   destruct (checked abstracted eq_refl) as [abstracts]. split; [exact I|].
   intros [|] positive; [|exact failed]. destruct (positive eq_refl) as [fields].
   apply ih; [exact failed|]. intros rest. apply accepted. constructor; [exists abstracted; split; assumption|exact rest].
Qed.

Lemma nested_raw_prefixes_sound heads bound rec depth ind marker u md actual sources candidates q
 (k : bool -> orec nested_template_request nested_template_response (nested_template_response q)) :
 orec_ind_step q (fun _ => True) nested_raw_post (k false) ->
 (forall nrec, In nrec candidates -> nested_raw_fields heads rec depth ind marker u md nrec actual sources ->
   orec_ind_step q (fun _ => True) nested_raw_post (k true)) ->
 orec_ind_step q (fun _ => True) nested_raw_post
   (orec_bind (nested_template_prefixes heads bound rec depth ind marker u md actual sources candidates) k).
Proof.
 revert k. induction candidates as [|nrec candidates ih]; intros k failed accepted;
 cbn [nested_template_prefixes orec_bind].
 - exact failed.
 - apply nested_ind_bind_assoc. apply nested_raw_constructors_sound.
   + apply ih; [exact failed|]. intros n member fields. apply (accepted n); [now right|exact fields].
   + intros fields. apply (accepted nrec); [now left|exact fields].
Qed.
Lemma nested_raw_open_sound heads bound rec depth t ind u args
 (shape : AstUtils.decompose_app t = (Ast.tInd ind u,args)) :
 orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) nested_raw_post
   (nested_template_open declarations kn heads bound rec depth ind u args).
Proof.
 unfold nested_template_open.
 destruct (template_inductive declarations ind) as [[md body]|] eqn:found;
 [|cbn [orec_ind_step nested_raw_post]; intro impossible; discriminate].
 fold (nested_raw_open_valid kn depth ind u args md body).
 destruct (nested_raw_open_valid kn depth ind u args md body) eqn:valid;
 [|cbn [orec_ind_step nested_raw_post]; intro impossible; discriminate].
 destruct (nested_bound_admits bound (nested_boundary declarations ind u args)) eqn:admits;
 [|cbn [orec_ind_step nested_raw_post]; intro impossible; discriminate].
 destruct (nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)) eqn:captures;
 [|cbn [orec_ind_step nested_raw_post]; intro impossible; discriminate].
 cbn [nested_template_call orec_ind_step nested_raw_post]. split; [exact I|].
 intros marker fresh. apply nested_ind_bind_return. apply nested_raw_prefixes_sound.
 - cbn [orec_ind_step nested_raw_post]. intro impossible. discriminate.
 - intros nrec candidate fields. cbn [orec_ind_step nested_raw_post]. intros _. apply sq.
   eapply nrp_nested; eassumption.
Qed.

Lemma nested_raw_worker_sound : funind worker (fun _ => True) nested_raw_post.
Proof.
 intros q _. destruct q.
 - unfold worker, nested_template_body, nested_template_argument_body.
   destruct (nested_template_absent kn depth t) eqn:absent.
   + cbn [orec_ind_step nested_raw_post]. intros _. apply sq. now apply nrp_closed.
   + assert (reduce : orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) nested_raw_post
       (match nested_inspection_reduct declarations kn heads t with
        | Some next => nested_template_call (nt_argument heads bound rec depth next) o_ret
        | None => o_ret false end)).
     { destruct (nested_inspection_reduct declarations kn heads t) as [next|] eqn:step; [pose proof (nested_inspection_reduct_selected _ _ _ _ _ step)|];
       cbn [nested_template_call orec_ind_step nested_raw_post].
       - split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [proof].
         apply sq. eapply nrp_reduction; eassumption.
       - intro impossible. discriminate. }
     assert (fallback : orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) nested_raw_post
       (let '(head,args) := AstUtils.decompose_app t in
        match head with
        | Ast.tInd ind u =>
          if existsb (fun h => eqb h (ind,u)) heads then o_ret (forallb (nested_template_absent kn depth) args)
          else if eqb ind.(inductive_mind) kn then o_ret (direct_positive_occurrence kn instance arities t &&
            forallb (nested_template_absent kn depth) args)
          else nested_template_open declarations kn heads bound rec depth ind u args
        | _ => match nested_inspection_reduct declarations kn heads t with
          | Some next => nested_template_call (nt_argument heads bound rec depth next) o_ret
          | None => o_ret false end end)).
     { destruct (AstUtils.decompose_app t) as [head args] eqn:shape.
       destruct head; try exact reduce.
       destruct (existsb (fun h => eqb h (ind,u)) heads) eqn:member.
       - cbn [orec_ind_step nested_raw_post]. intros free. apply sq. eapply nrp_head; [exact shape| |exact free].
         apply existsb_exists in member as [h [present same]]. apply eqb_eq in same. now subst h.
       - destruct (eqb ind.(inductive_mind) kn).
         + cbn [orec_ind_step nested_raw_post]. intros accepted.
           apply andb_and in accepted as [recursive free]. apply sq. eapply nrp_recursive; eassumption.
         + now apply nested_raw_open_sound. }
     destruct t; try exact fallback.
     * destruct (nested_template_absent kn depth t1) eqn:domain;
         cbn [nested_template_call orec_ind_step nested_raw_post]; [|intro impossible; discriminate].
       split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [positive].
       apply sq. now apply nrp_product.
 - unfold worker, nested_template_body, nested_template_constructor_body.
   assert (reduct : orec_ind_step (nt_constructor heads bound rec depth head u reduce t) (fun _ => True) nested_raw_post
    (if reduce then match nested_inspection_reduct declarations kn heads t with
      | Some next => nested_template_call (nt_constructor heads bound rec depth head u reduce next) o_ret
      | None => o_ret false end else o_ret false)).
   { destruct reduce; [|cbn [orec_ind_step nested_raw_post]; intro impossible; discriminate].
     destruct (nested_inspection_reduct declarations kn heads t) as [next|] eqn:step; [pose proof (nested_inspection_reduct_selected _ _ _ _ _ step)|];
       cbn [nested_template_call orec_ind_step nested_raw_post]; [|intro impossible; discriminate].
     split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [positive].
     apply sq. eapply nrc_reduction; eassumption. }
   assert (fallback : orec_ind_step (nt_constructor heads bound rec depth head u reduce t) (fun _ => True) nested_raw_post
     (let '(h,args) := AstUtils.decompose_app t in
      if match h with Ast.tInd i v => eqb i head && eqb v u &&
          forallb (nested_template_absent kn depth) args | _ => false end
      then o_ret true else if reduce then match nested_inspection_reduct declarations kn heads t with
        | Some next => nested_template_call (nt_constructor heads bound rec depth head u reduce next) o_ret
        | None => o_ret false end else o_ret false)).
   { destruct (AstUtils.decompose_app t) as [h args] eqn:shape. destruct h; try exact reduct.
     destruct (eqb ind head && eqb u0 u && forallb (nested_template_absent kn depth) args) eqn:checks;
       [|exact reduct].
     apply andb_and in checks as [both free]. apply andb_and in both as [same instance_same].
     apply eqb_eq in same. apply eqb_eq in instance_same. subst ind u0.
     cbn [orec_ind_step nested_raw_post]. intros _. apply sq. eapply nrc_conclusion; eassumption. }
   destruct t; try exact fallback.
   + cbn [nested_template_call orec_ind_step nested_raw_post]. split; [exact I|].
     intros [|] checked; [|intro impossible; discriminate]. destruct (checked eq_refl) as [domain].
     split; [exact I|]. intros result checked_body accepted. destruct (checked_body accepted) as [body].
     apply sq. now apply nrc_product.
   + cbn [nested_template_call orec_ind_step nested_raw_post]. split; [exact I|].
     intros result checked accepted. destruct (checked accepted) as [body]. apply sq. now apply nrc_let.
 - eapply nested_ind_step_strengthen with (pre:=nested_abstraction_pre)
     (post:=nested_abstraction_post declarations).
   + intros. exact I.
   + intros request result ready accepted. destruct request; cbn in ready |- *; try contradiction; exact accepted.
   + intros result accepted. exact accepted.
   + apply nested_abstraction_worker_sound. exact I.
 - eapply nested_ind_step_strengthen with (pre:=nested_uniform_pre)
     (post:=nested_uniform_post declarations).
   + intros. exact I.
   + intros request result ready accepted. destruct request; cbn in ready |- *; try contradiction; exact accepted.
   + intros result accepted. exact accepted.
   + apply nested_uniform_worker_sound. exact I.
 - eapply nested_ind_step_strengthen with (pre:=nested_fresh_pre)
     (post:=nested_fresh_post declarations kn).
   + intros. exact I.
   + intros request result ready accepted. destruct request; cbn in ready |- *; try contradiction; exact accepted.
   + intros result accepted. exact accepted.
   + apply nested_fresh_worker_sound. exact I.
Qed.

Theorem nested_template_argument_raw_sound heads bound rec depth t :
 graph worker (nt_argument heads bound rec depth t) true ->
 squash (nested_raw_argument declarations kn instance arities heads rec depth t).
Proof.
 intro execution.
 exact (funind_graph worker (fun _ => True) nested_raw_post (nt_argument heads bound rec depth t) true nested_raw_worker_sound I execution eq_refl).
Qed.
Theorem nested_template_constructor_raw_sound heads bound rec depth head u reduce t :
 graph worker (nt_constructor heads bound rec depth head u reduce t) true ->
 squash (nested_raw_constructor declarations kn instance arities heads rec depth head u reduce t).
Proof.
 intro execution.
 exact (funind_graph worker (fun _ => True) nested_raw_post (nt_constructor heads bound rec depth head u reduce t) true nested_raw_worker_sound I execution eq_refl).
Qed.
End Soundness.

Lemma nested_partial_bind_inv {A B} (p : partial A) (k : A -> partial B) result :
 p_bind p k ↦ result -> exists value, p ↦ value /\ k value ↦ result.
Proof.
 destruct p as [domain compute]. intros [defined computed].
 destruct defined as [before after]. exists (compute before). split.
 - split; [exact before|]. intro other. exact (unique_value {| defined := domain; value := compute |} other before).
 - split; [exact after|]. intro other.
   specialize (computed (ex_intro _ before after)). cbn in computed.
   rewrite <- computed. apply unique_value.
Qed.

Theorem nested_template_constructors_raw_sound declarations kn md arities i constructors :
 nested_template_check_constructors declarations kn md arities i constructors ↦ true ->
 squash (All (fun cd => nested_raw_constructor declarations kn (nested_template_instance md) arities [] [] 0
   (mkInd kn i) (nested_template_instance md) false
   (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0 (nested_template_instance md) cd.(Ast.Env.cstr_type))) constructors).
Proof.
 induction constructors as [|cd constructors ih]; intro execution.
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [first rest]].
   + destruct (ih rest) as [tail].
     apply (proj2 (computational_pfix_graph_iff _ _ _)) in first.
     destruct (nested_template_constructor_raw_sound _ _ _ _ _ _ _ _ _ _ _ _ first) as [head].
     apply sq. now constructor.
   + destruct rest as [defined impossible]. discriminate (impossible defined).
Qed.

Definition nested_raw_body declarations kn md arities i (body : Ast.Env.one_inductive_body) :=
 All (fun cd => nested_raw_constructor declarations kn (nested_template_instance md) arities [] [] 0
   (mkInd kn i) (nested_template_instance md) false
   (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0 (nested_template_instance md) cd.(Ast.Env.cstr_type)))
 body.(Ast.Env.ind_ctors).

Theorem nested_template_bodies_raw_sound declarations kn md arities i bodies :
 nested_template_check_bodies declarations kn md arities i bodies ↦ true ->
 squash (Alli (nested_raw_body declarations kn md arities) i bodies).
Proof.
 induction bodies as [|body bodies ih] in i |- *; intro execution.
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [first rest]].
   + destruct (ih (S i) rest) as [tail].
     destruct (nested_template_constructors_raw_sound _ _ _ _ _ _ first) as [head].
     apply sq. now constructor.
   + destruct rest as [defined impossible]. discriminate (impossible defined).
Qed.

Definition nested_raw_block declarations kn md :=
 Alli (nested_raw_body declarations kn md
   (map (fun body => (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices))%nat)
     md.(Ast.Env.ind_bodies))) 0 md.(Ast.Env.ind_bodies).

Theorem template_nested_positive_block_raw_sound declarations kn md :
 template_nested_positive_block declarations kn md ↦ true ->
 squash (nested_raw_block declarations kn md).
Proof. apply nested_template_bodies_raw_sound. Qed.
