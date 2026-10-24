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
