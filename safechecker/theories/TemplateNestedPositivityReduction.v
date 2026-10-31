(* Distributed under the terms of the MIT license. *)
(** Symbolic fields have structural invariants rather than typing judgments.
    Check exact constructor application at the selected projection/iota redex;
    the ordinary reducer otherwise relies on its typed-input contract for this.
    The guard follows only the selected reduction path, without a step budget. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectPositivity.

Definition nested_template_constructor_count declarations ind c (args:list Ast.term) :=
 match template_constructor declarations ind c with
 | Some (md,cd) => Nat.eqb #|args| (md.(Ast.Env.ind_npars) + template_assumptions cd.(Ast.Env.cstr_args))
 | None => false
 end.
Fixpoint nested_template_reduction_guard declarations (t:Ast.term) : bool :=
 match t with
 | Ast.tApp f args =>
   match f,args with
   | Ast.tLambda _ _ _, _::_ => true
   | Ast.tFix ds idx,_ =>
     match template_fix_relevance ds idx, template_unfold false ds idx with
     | Some Relevant,Some(narg,_) =>
       match nth_error args narg with
       | Some arg => match AstUtils.decompose_app arg with
         | (Ast.tConstruct ind k _, arguments) => nested_template_constructor_count declarations ind k arguments
         | _ => match direct_positivity_select (nested_template_reduction_guard declarations) args narg with
           | Some valid => valid | None => true end
         end
       | None => true end
     | _,_ => true end
   | _,_ => nested_template_reduction_guard declarations f
   end
 | Ast.tCase ci p c _ =>
   let '(head,args) := AstUtils.decompose_app c in
   match head with
   | Ast.tConstruct ind k _ =>
     match template_inductive declarations ci.(ci_ind) with
     | Some(md,_) => Nat.eqb ci.(ci_npar) md.(Ast.Env.ind_npars) &&
       eqb (subst_instance p.(Ast.puinst)
         (Instance.of_level_instance (abstract_instance md.(Ast.Env.ind_universes)))) p.(Ast.puinst) &&
       Nat.eqb #|p.(Ast.pparams)| md.(Ast.Env.ind_npars) &&
       nested_template_constructor_count declarations ind k args
     | None => false end
   | _ => nested_template_reduction_guard declarations c end
 | Ast.tProj _ c =>
   let '(head,args) := AstUtils.decompose_app c in
   match head with
   | Ast.tConstruct ind k _ => nested_template_constructor_count declarations ind k args
   | Ast.tCoFix _ _ => true
   | _ => nested_template_reduction_guard declarations c end
 | _ => true
 end.
Definition nested_template_reduct declarations t :=
 if nested_template_reduction_guard declarations t then direct_positivity_reduct declarations t else None.
Lemma nested_template_reduct_selected declarations t result :
 nested_template_reduct declarations t=Some result ->
 direct_positivity_reduct declarations t=Some result.
Proof. unfold nested_template_reduct. destruct nested_template_reduction_guard; congruence. Qed.

(** Inside a container opening some active head is a fresh marker rather than
    an inductive of the block being checked. There the checker refuses to
    reduce a match, projection or fixpoint at the head of a field type: such a
    field computes its type by eliminating a value, possibly an argument of
    the opened container, and termination of the inspection would then depend
    on the termination of that recursion. Outside openings reductions are
    unrestricted, so ordinary positivity is unaffected. *)
Definition nested_opened kn (heads : list (inductive * Instance.t)) :=
 existsb (fun h => negb (eqb (fst h).(inductive_mind) kn)) heads.
(** Inside an opened container, unfolding a fixpoint is refused: recursion on a
    container argument is the case the termination argument cannot bound. Case
    and projection redexes stay allowed, since they compute on data the field
    itself builds, as in [lift_sorting] on [j_vass na t]. *)
Definition nested_elimination_head (t:Ast.term) :=
 match fst (AstUtils.decompose_app t) with
 | Ast.tFix _ _ => true
 | _ => false
 end.
Definition nested_inspection_reduct declarations kn heads t :=
 if nested_elimination_head t && nested_opened kn heads then None
 else nested_template_reduct declarations t.
Lemma nested_inspection_reduct_selected declarations kn heads t result :
 nested_inspection_reduct declarations kn heads t=Some result ->
 nested_template_reduct declarations t=Some result.
Proof. unfold nested_inspection_reduct. destruct (_ && _); congruence. Qed.
Lemma nested_inspection_reduct_unopened declarations kn heads t :
 nested_opened kn heads=false ->
 nested_inspection_reduct declarations kn heads t=nested_template_reduct declarations t.
Proof. intro closed. unfold nested_inspection_reduct. rewrite closed, andb_false_r. reflexivity. Qed.
