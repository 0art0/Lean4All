(* Distributed under the terms of the MIT license. *)
(** Erasure-level correctness of constructor abstraction. This intermediate
    grammar exposes original uniform arguments and every traversed field;
    reflection to the PCUIC abstraction judgment is a separate obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity TemplateNestedPositivityUniform.
From Partial Require Import Util Partial PFix.

Inductive nested_raw_abstraction declarations owner marker u nrec :
 list Ast.term -> Ast.term -> Ast.term -> Type :=
| nra_closed parameters t : template_no_ind_occ owner.(inductive_mind) t ->
 nested_raw_abstraction declarations owner marker u nrec parameters t t
| nra_recursive parameters t args :
 AstUtils.decompose_app t = (Ast.tInd owner u,args) ->
 All2 (nested_uniform_reduction declarations) (firstn nrec args) parameters ->
 forallb (template_no_ind_occ owner.(inductive_mind)) args ->
 nested_raw_abstraction declarations owner marker u nrec parameters t
   (Ast.mkApps (Ast.tInd marker u) (skipn nrec args))
| nra_inductive parameters t ind v args output :
 AstUtils.decompose_app t = (Ast.tInd ind v,args) ->
 ind.(inductive_mind) <> owner.(inductive_mind) ->
 All2 (nested_raw_abstraction declarations owner marker u nrec parameters) args output ->
 nested_raw_abstraction declarations owner marker u nrec parameters t
   (Ast.mkApps (Ast.tInd ind v) output)
| nra_product parameters na A B A' B' :
 nested_raw_abstraction declarations owner marker u nrec parameters A A' ->
 nested_raw_abstraction declarations owner marker u nrec (map (Ast.lift 1 0) parameters) B B' ->
 nested_raw_abstraction declarations owner marker u nrec parameters (Ast.tProd na A B) (Ast.tProd na A' B')
| nra_lambda parameters na A B A' B' :
 nested_raw_abstraction declarations owner marker u nrec parameters A A' ->
 nested_raw_abstraction declarations owner marker u nrec (map (Ast.lift 1 0) parameters) B B' ->
 nested_raw_abstraction declarations owner marker u nrec parameters (Ast.tLambda na A B) (Ast.tLambda na A' B')
| nra_reduction parameters t next output :
 direct_positivity_reduct declarations t = Some next ->
 nested_raw_abstraction declarations owner marker u nrec parameters next output ->
 nested_raw_abstraction declarations owner marker u nrec parameters t output.

Lemma nested_ind_bind_assoc {A B C D} (a : A) (pre : A -> Prop)
 (post : forall q, B q -> Prop) (tree : orec A B C)
 (k : C -> orec A B D) (l : D -> orec A B (B a)) :
 orec_ind_step a pre post (orec_bind tree (fun x => orec_bind (k x) l)) ->
 orec_ind_step a pre post (orec_bind (orec_bind tree k) l).
Proof.
 induction tree as [x|P branch ih|q branch ih]; cbn.
 - trivial.
 - intros valid h. apply ih. apply valid.
 - intros [ready valid]. split; [exact ready|]. intros v good. apply ih. now apply valid.
Qed.

Lemma nested_raw_abstraction_absent declarations owner marker u nrec
 (different : marker.(inductive_mind) <> owner.(inductive_mind)) :
 forall parameters source output,
 nested_raw_abstraction declarations owner marker u nrec parameters source output ->
 template_no_ind_occ owner.(inductive_mind) output.
Proof.
 fix ih 4. intros parameters source output abstracted. destruct abstracted.
 - assumption.
 - rewrite template_no_ind_occ_mkApps. apply andb_and. split.
   + cbn [template_no_ind_occ]. apply ReflectEq.neqb. congruence.
   + eapply forallb_skipn. eassumption.
 - rewrite template_no_ind_occ_mkApps. apply andb_and. split.
   + cbn [template_no_ind_occ]. apply ReflectEq.neqb. congruence.
   + apply All_forallb. clear e. revert args output a. fix fields 3.
     intros args output mapped. destruct mapped; constructor.
     * eapply ih. eassumption.
     * eapply fields. eassumption.
 - apply andb_and. split; eapply ih; eassumption.
 - apply andb_and. split; eapply ih; eassumption.
 - eapply ih. eassumption.
Qed.

Section AbstractionWorker.
Context (declarations : Ast.Env.global_declarations) (kn : kername) (instance : Instance.t) (arities : list nat).
Let worker := nested_template_body declarations kn instance arities.
Definition nested_abstraction_pre q :=
 match q with nt_abstract _ _ _ _ _ _ | nt_uniform _ _ => True | _ => False end.
Definition nested_abstraction_post q : nested_template_response q -> Prop :=
 match q with
 | nt_abstract owner marker u nrec parameters source => fun result =>
     forall output, result = Some output -> squash (nested_raw_abstraction declarations owner marker u nrec parameters source output)
 | nt_uniform args parameters => fun accepted => accepted = true ->
     squash (All2 (nested_uniform_reduction declarations) args parameters)
 | _ => fun _ => True end.

Lemma nested_abstraction_args_sound owner marker u nrec parameters args a
 (k : option (list Ast.term) -> orec nested_template_request nested_template_response (nested_template_response a)) :
 orec_ind_step a nested_abstraction_pre nested_abstraction_post (k None) ->
 (forall output, All2 (nested_raw_abstraction declarations owner marker u nrec parameters) args output ->
    orec_ind_step a nested_abstraction_pre nested_abstraction_post (k (Some output))) ->
 orec_ind_step a nested_abstraction_pre nested_abstraction_post
   (orec_bind (nested_template_abstract_args owner marker u nrec parameters args) k).
Proof.
 revert k. induction args as [|arg args ih]; intros k failed accepted;
 cbn [nested_template_abstract_args nested_template_call orec_bind orec_ind_step nested_abstraction_pre nested_abstraction_post].
 - apply accepted. constructor.
 - split; [exact I|]. intros [output|] checked; [|exact failed].
   destruct (checked output eq_refl) as [head].
   apply nested_ind_bind_assoc. apply ih.
   + exact failed.
   + intros tail rest. apply accepted. constructor; assumption.
Qed.
Lemma nested_abstraction_worker_sound : funind worker nested_abstraction_pre nested_abstraction_post.
Proof.
 intros q ready. destruct q; try contradiction.
 - unfold worker, nested_template_body, nested_template_abstraction_body.
   destruct(nested_template_abstraction_shortcut owner parameters t) eqn:closed_free.
   + unfold nested_template_abstraction_shortcut in closed_free.
     apply andb_and in closed_free as [absent closed].
     cbn[orec_ind_step nested_abstraction_post]. intros output same. injection same as <-.
     apply sq. now apply nra_closed.
   + assert (reduce : orec_ind_step (nt_abstract owner marker u nrec parameters t)
       nested_abstraction_pre nested_abstraction_post
       (match direct_positivity_reduct declarations t with
        | Some next => nested_template_call (nt_abstract owner marker u nrec parameters next) o_ret
        | None => o_ret (if template_no_ind_occ owner.(inductive_mind) t then Some t else None) end)).
     { destruct (direct_positivity_reduct declarations t) as [next|] eqn:step;
         cbn [nested_template_call orec_ind_step nested_abstraction_pre nested_abstraction_post].
       - split; [exact I|]. intros value checked output same.
         destruct (checked output same) as [proof]. apply sq. eapply nra_reduction; eassumption.
       - destruct(template_no_ind_occ owner.(inductive_mind) t) eqn:absent;
           intros output same; [|discriminate].
         injection same as <-. apply sq. now apply nra_closed. }
     assert (fallback : orec_ind_step (nt_abstract owner marker u nrec parameters t)
       nested_abstraction_pre nested_abstraction_post
       (let '(head,args) := AstUtils.decompose_app t in
        match head with
        | Ast.tInd ind v =>
          if eqb ind.(inductive_mind) owner.(inductive_mind) then
            if eqb ind owner && eqb v u && forallb (template_no_ind_occ owner.(inductive_mind)) args then
              nested_template_call (nt_uniform (firstn nrec args) parameters) (fun uniform =>
                o_ret (if uniform then Some (Ast.mkApps (Ast.tInd marker u) (skipn nrec args)) else None))
            else o_ret None
          else orec_bind (nested_template_abstract_args owner marker u nrec parameters args)
            (fun output => o_ret (option_map (Ast.mkApps (Ast.tInd ind v)) output))
        | _ => match direct_positivity_reduct declarations t with
          | Some next => nested_template_call (nt_abstract owner marker u nrec parameters next) o_ret
          | None => o_ret (if template_no_ind_occ owner.(inductive_mind) t then Some t else None) end end)).
     { destruct (AstUtils.decompose_app t) as [head args] eqn:shape.
       destruct head; try exact reduce.
       destruct (eqb ind.(inductive_mind) owner.(inductive_mind)) eqn:same_block.
       - destruct (eqb ind owner && eqb u0 u && forallb (template_no_ind_occ owner.(inductive_mind)) args) eqn:checks;
           cbn [nested_template_call orec_ind_step nested_abstraction_pre nested_abstraction_post].
         + apply andb_and in checks as [names free]. apply andb_and in names as [name universe].
           apply eqb_eq in name. apply eqb_eq in universe. subst ind u0.
           split; [exact I|]. intros [|] checked output same; [|discriminate].
           injection same as <-. destruct (checked eq_refl) as [uniform].
           apply sq. eapply nra_recursive; eassumption.
         + intros output impossible. discriminate.
       - apply nested_abstraction_args_sound.
         + cbn [orec_ind_step nested_abstraction_post]. intros output impossible. discriminate.
         + intros output mapped. cbn [orec_ind_step nested_abstraction_post].
           intros result same. injection same as <-. apply sq. eapply nra_inductive.
           * exact shape.
           * intro equality. rewrite equality, eqb_refl in same_block. discriminate.
           * exact mapped. }
     destruct t; try exact fallback;
       cbn [nested_template_call orec_ind_step nested_abstraction_pre nested_abstraction_post].
     all: split; [exact I|]; intros [left|] left_ok; [|intros output impossible; discriminate].
     all: destruct (left_ok left eq_refl) as [left_proof]; split; [exact I|].
     all: intros [right|] right_ok output same; [|discriminate].
     all: injection same as <-; destruct (right_ok right eq_refl) as [right_proof]; apply sq.
     * now apply nra_product.
     * now apply nra_lambda.
 - destruct args as [|arg args], parameters as [|expected parameters];
     cbn [worker nested_template_body nested_template_uniform_body orec_ind_step nested_abstraction_post];
     try (intro impossible; discriminate).
   + intros _. apply sq. constructor.
   + destruct (eqb arg expected) eqn:same.
     * apply eqb_eq in same. subst arg. split; [exact I|].
       intros result good accepted. destruct (good accepted) as [rest].
       apply sq. constructor; [constructor|exact rest].
     * destruct (direct_positivity_reduct declarations arg) as [next|] eqn:reduced;
         cbn [orec_ind_step nested_abstraction_post]; [|intro impossible; discriminate].
       split; [exact I|]. intros result good accepted. destruct (good accepted) as [rest].
       inversion rest; subst. apply sq. constructor; [eapply nur_step; eassumption|assumption].
Qed.
Theorem nested_template_abstraction_sound owner marker u nrec parameters source output :
 graph worker (nt_abstract owner marker u nrec parameters source) (Some output) ->
 squash (nested_raw_abstraction declarations owner marker u nrec parameters source output).
Proof.
 intro execution. exact (funind_graph worker nested_abstraction_pre nested_abstraction_post
  (nt_abstract owner marker u nrec parameters source) (Some output)
  nested_abstraction_worker_sound I execution output eq_refl).
Qed.
Theorem nested_template_abstraction_removes_owner owner marker u nrec parameters source output
 (different : marker.(inductive_mind) <> owner.(inductive_mind)) :
 graph worker (nt_abstract owner marker u nrec parameters source) (Some output) ->
 template_no_ind_occ owner.(inductive_mind) output.
Proof.
 intro execution. destruct (nested_template_abstraction_sound _ _ _ _ _ _ _ execution) as [abstracted].
 exact (nested_raw_abstraction_absent _ _ _ _ _ different _ _ _ abstracted).
Qed.
End AbstractionWorker.
