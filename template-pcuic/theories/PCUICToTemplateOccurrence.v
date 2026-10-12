(* Distributed under the terms of the MIT license. *)
(** Positivity occurrence tests depend only on syntax retained by Template. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Fixpoint template_no_ind_occ (kn : kername) (t : Ast.term) : bool :=
  match t with
  | Ast.tRel _ | Ast.tVar _ | Ast.tSort _ | Ast.tConst _ _
  | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ => true
  | Ast.tEvar _ args => forallb (template_no_ind_occ kn) args
  | Ast.tCast t _ A => template_no_ind_occ kn t && template_no_ind_occ kn A
  | Ast.tProd _ A B | Ast.tLambda _ A B => template_no_ind_occ kn A && template_no_ind_occ kn B
  | Ast.tLetIn _ b A t => template_no_ind_occ kn b && template_no_ind_occ kn A && template_no_ind_occ kn t
  | Ast.tApp f args => template_no_ind_occ kn f && forallb (template_no_ind_occ kn) args
  | Ast.tInd ind _ | Ast.tConstruct ind _ _ => negb (kn == ind.(inductive_mind))
  | Ast.tCase ci p c brs => negb (kn == ci.(ci_ind).(inductive_mind))
      && forallb (template_no_ind_occ kn) p.(Ast.pparams) && template_no_ind_occ kn p.(Ast.preturn)
      && template_no_ind_occ kn c && forallb (fun b => template_no_ind_occ kn b.(Ast.bbody)) brs
  | Ast.tProj p c => negb (kn == p.(proj_ind).(inductive_mind)) && template_no_ind_occ kn c
  | Ast.tFix defs _ | Ast.tCoFix defs _ =>
      forallb (fun d => template_no_ind_occ kn d.(TemplateBasicAst.dtype)
        && template_no_ind_occ kn d.(TemplateBasicAst.dbody)) defs
  | Ast.tArray _ arr def ty => forallb (template_no_ind_occ kn) arr
      && template_no_ind_occ kn def && template_no_ind_occ kn ty
  end.

Lemma template_no_ind_occ_mkApps kn f args :
  template_no_ind_occ kn (Ast.mkApps f args) = template_no_ind_occ kn f && forallb (template_no_ind_occ kn) args.
Proof.
  destruct args as [|a args]; [cbn; now rw Bool.andb_true_r|].
  destruct f; cbn; try reflexivity.
  rw forallb_app. now rw Bool.andb_assoc.
Qed.

Lemma no_ind_occ_trans kn t : template_no_ind_occ kn (trans t) = no_ind_occ kn t.
Proof.
  induction t using term_forall_list_ind;
    cbn [trans no_ind_occ template_no_ind_occ];
    try rw template_no_ind_occ_mkApps;
    cbn [template_no_ind_occ]; autorewrite with map;
    unfold test_def in *; cbn in *; solve_all; try easy;
    try (repeat (f_equal; solve_all)).
  - now rw Bool.andb_true_r IHt4.
  - destruct p as [tag value]. destruct value; cbn in *;
    autorewrite with map; solve_all; try easy;
    repeat (f_equal; solve_all).
Qed.

Lemma no_ind_occ_erasure kn t u (same : trans t = trans u) :
  no_ind_occ kn t = no_ind_occ kn u.
Proof. rw -!no_ind_occ_trans. now rw same. Qed.
