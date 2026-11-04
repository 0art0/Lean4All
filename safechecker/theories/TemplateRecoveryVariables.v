(* Distributed under the terms of the MIT license. *)
(** Test free variables in Template syntax against a predicate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICOnFreeVars.
From MetaRocq.Template Require Ast TemplateBasicAst.

Fixpoint template_free_vars (P : nat -> bool) (t : Ast.term) : bool :=
  match t with
  | Ast.tRel n => P n
  | Ast.tVar _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _
  | Ast.tConstruct _ _ _ | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ => true
  | Ast.tEvar _ args => forallb (template_free_vars P) args
  | Ast.tCast t _ A => template_free_vars P t && template_free_vars P A
  | Ast.tProd _ A B | Ast.tLambda _ A B =>
    template_free_vars P A && template_free_vars (shiftnP 1 P) B
  | Ast.tLetIn _ b A t => template_free_vars P b && template_free_vars P A
    && template_free_vars (shiftnP 1 P) t
  | Ast.tApp f args => template_free_vars P f && forallb (template_free_vars P) args
  | Ast.tProj _ c => template_free_vars P c
  | Ast.tCase _ p c brs => forallb (template_free_vars P) p.(Ast.pparams)
    && (match p.(Ast.pinvert) with
        | Some indices => forallb (template_free_vars P) indices
        | None => true
        end)
    && template_free_vars (shiftnP #|p.(Ast.pcontext)| P) p.(Ast.preturn)
    && template_free_vars P c
    && forallb (fun b => template_free_vars (shiftnP #|b.(Ast.bcontext)| P) b.(Ast.bbody)) brs
  | Ast.tFix defs _ | Ast.tCoFix defs _ =>
    forallb (fun d => template_free_vars P d.(TemplateBasicAst.dtype)
      && template_free_vars (shiftnP #|defs| P) d.(TemplateBasicAst.dbody)) defs
  | Ast.tArray _ arr def ty => forallb (template_free_vars P) arr
    && template_free_vars P def && template_free_vars P ty
  end.
