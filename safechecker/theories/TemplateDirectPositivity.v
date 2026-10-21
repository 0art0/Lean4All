(* Distributed under the terms of the MIT license. *)
(** Positivity runs on checked Template types. The structural one-step
    reducer deliberately omits local delta and irrelevant iota. Iteration
    and telescope descent are recorded in a partial fixed point. The typed
    reduction and product-descent ranks justify the total API in
    TemplateDirectPositivityTotal; source witnesses remain in proofs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Notation "'let*' x ':=' p 'in' q" :=
  (match p with Some x => q | None => None end)
  (at level 10, x pattern, p at level 100, q at level 200).

(** Only the selected argument is visited, even after extraction. *)
Fixpoint direct_positivity_select {X Y} (visit : X -> Y) (args : list X) n : option Y :=
  match args, n with
  | [], _ => None
  | arg :: _, 0 => Some (visit arg)
  | _ :: args, S n => direct_positivity_select visit args n
  end.

Definition direct_positivity_fix ds idx args (argument : nat -> option (option Ast.term)) :=
  match template_fix_relevance ds idx, template_unfold false ds idx with
  | Some Relevant, Some (narg, body) =>
      let* a := nth_error args narg in
      match fst (AstUtils.decompose_app a) with
      | Ast.tConstruct _ _ _ => Some (Ast.mkApps body args)
      | _ => let* answer := argument narg in
             let* a' := answer in
             Some (Ast.mkApps (Ast.tFix ds idx)
               (firstn narg args ++ a' :: skipn (S narg) args))
      end
  | _, _ => None
  end.

Definition direct_positivity_iota declarations ci (p : Ast.predicate Ast.term) args brs k :=
  let* (md, id) := template_inductive declarations ci.(ci_ind) in
  let* cd := nth_error id.(Ast.Env.ind_ctors) k in
  let* br := nth_error brs k in
  let* fields := template_fields_context ci.(ci_ind) p.(Ast.puinst) md cd
    p.(Ast.pparams) br.(Ast.bcontext) in
  let* values := template_context_values fields (skipn ci.(ci_npar) args) in
  Some (Ast.subst0 values br.(Ast.bbody)).

Fixpoint direct_positivity_reduct (declarations : Ast.Env.global_declarations)
    (t : Ast.term) : option Ast.term :=
  match t with
  | Ast.tLetIn _ b _ body => Some (Ast.subst0 [b] body)
  | Ast.tConst kn inst =>
      let* d := template_lookup declarations kn in
      match d with
      | Ast.Env.ConstantDecl cb => option_map (subst_instance inst) cb.(Ast.Env.cst_body)
      | _ => None
      end
  | Ast.tApp f args =>
      match f, args with
      | Ast.tFix ds idx, _ =>
          direct_positivity_fix ds idx args
            (direct_positivity_select (direct_positivity_reduct declarations) args)
      | Ast.tLambda _ _ body, a :: rest => Some (Ast.mkApps (Ast.subst0 [a] body) rest)
      | _, _ => option_map (fun f' => Ast.mkApps f' args) (direct_positivity_reduct declarations f)
      end
  | Ast.tCase ci p c brs =>
      let* (_, id) := template_inductive declarations ci.(ci_ind) in
      match id.(Ast.Env.ind_relevance) with
      | Relevant =>
          let '(head, args) := AstUtils.decompose_app c in
          match head with
          | Ast.tConstruct ind k _ =>
              if eqb ind ci.(ci_ind) then direct_positivity_iota declarations ci p args brs k else None
          | _ => option_map (fun c' => Ast.tCase ci p c' brs) (direct_positivity_reduct declarations c)
          end
      | Irrelevant => None
      end
  | Ast.tProj pr c =>
      let '(head, args) := AstUtils.decompose_app c in
      match head with
      | Ast.tConstruct ind k _ =>
          if eqb ind pr.(proj_ind) && Nat.eqb k 0
          then nth_error args (pr.(proj_npars) + pr.(proj_arg)) else None
      | Ast.tCoFix ds idx => option_map (fun '(_, body) => Ast.tProj pr (Ast.mkApps body args))
          (template_unfold true ds idx)
      | _ => option_map (fun c' => Ast.tProj pr c') (direct_positivity_reduct declarations c)
      end
  | _ => None
  end.

(** Both checks read a named block. The constructor check requires its own
    telescope to be manifest; only argument types undergo head reduction. *)
Inductive direct_positivity_request :=
| positive_argument_request (t : Ast.term)
| positive_constructor_request (i : nat) (t : Ast.term).
Definition direct_positivity_response (_ : direct_positivity_request) := bool.

Definition direct_positive_occurrence kn u (arities : list nat) t : bool :=
  let '(head, args) := AstUtils.decompose_app t in
  match head with
  | Ast.tInd ind inst =>
      eqb ind.(inductive_mind) kn && eqb inst u &&
      match nth_error arities ind.(inductive_ind) with
      | Some n => Nat.eqb #|args| n && forallb (template_no_ind_occ kn) args
      | None => false
      end
  | _ => false
  end.

Definition direct_positive_conclusion kn u i t : bool :=
  let '(head, args) := AstUtils.decompose_app t in
  match head with
  | Ast.tInd ind inst => eqb ind (mkInd kn i) && eqb inst u && forallb (template_no_ind_occ kn) args
  | _ => false
  end.

Definition direct_positivity_body declarations kn u arities (q : direct_positivity_request) :
    orec direct_positivity_request direct_positivity_response bool :=
  match q with
  | positive_argument_request t =>
      if template_no_ind_occ kn t then o_ret true else
      match t with
      | Ast.tProd _ A B =>
          if template_no_ind_occ kn A then o_rec (positive_argument_request B) o_ret else o_ret false
      | Ast.tLetIn _ b _ B => o_rec (positive_argument_request (Ast.subst0 [b] B)) o_ret
      | _ =>
          if direct_positive_occurrence kn u arities t then o_ret true else
          match direct_positivity_reduct declarations t with
          | Some t' => o_rec (positive_argument_request t') o_ret
          | None => o_ret false
          end
      end
  | positive_constructor_request i t =>
      match t with
      | Ast.tProd _ A B => o_rec (positive_argument_request A) (fun accepted =>
          if accepted then o_rec (positive_constructor_request i B) o_ret else o_ret false)
      | Ast.tLetIn _ b _ B => o_rec (positive_constructor_request i (Ast.subst0 [b] B)) o_ret
      | _ => o_ret (direct_positive_conclusion kn u i t)
      end
  end.

Definition direct_positivity declarations kn u arities :=
  computational_pfix (direct_positivity_body declarations kn u arities).

Lemma direct_positivity_graph_value declarations kn u arities q answer :
  graph (direct_positivity_body declarations kn u arities) q answer ->
  direct_positivity declarations kn u arities q ↦ answer.
Proof.
  intro execution. split.
  - exists answer. exact execution.
  - intro domain. eapply graph_functional.
    + exact (computational_pfix_graph _ _ domain).
    + exact execution.
Qed.
