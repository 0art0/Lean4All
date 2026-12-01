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
  | Ast.tNat ind _ => negb (kn == ind.(inductive_mind))
  | Ast.tStr n _ e => forallb (fun k => negb (kn == k)) (string_names_blocks n) && template_no_ind_occ kn e
  | Ast.tEvar _ args => forallb (template_no_ind_occ kn) args
  | Ast.tCast t _ A => template_no_ind_occ kn t && template_no_ind_occ kn A
  | Ast.tProd _ A B | Ast.tLambda _ A B => template_no_ind_occ kn A && template_no_ind_occ kn B
  | Ast.tLetIn _ b A t => template_no_ind_occ kn b && template_no_ind_occ kn A && template_no_ind_occ kn t
  | Ast.tApp f args => template_no_ind_occ kn f && forallb (template_no_ind_occ kn) args
  | Ast.tInd ind _ | Ast.tConstruct ind _ _ => negb (kn == ind.(inductive_mind))
  | Ast.tCase ci p c brs => negb (kn == ci.(ci_ind).(inductive_mind))
      && forallb (template_no_ind_occ kn) p.(Ast.pparams)
      && (match p.(Ast.pinvert) with
          | Some indices => forallb (template_no_ind_occ kn) indices
          | None => true
          end)
      && template_no_ind_occ kn p.(Ast.preturn)
      && template_no_ind_occ kn c && forallb (fun b => template_no_ind_occ kn b.(Ast.bbody)) brs
  | Ast.tProj p c => negb (kn == p.(proj_ind).(inductive_mind)) && template_no_ind_occ kn c
  | Ast.tFix defs _ | Ast.tCoFix defs _ =>
      forallb (fun d => template_no_ind_occ kn d.(TemplateBasicAst.dtype)
        && template_no_ind_occ kn d.(TemplateBasicAst.dbody)) defs
  | Ast.tArray _ arr def ty => forallb (template_no_ind_occ kn) arr
      && template_no_ind_occ kn def && template_no_ind_occ kn ty
  end.

(** The Template counterpart of [all_ind_occ]. *)
Fixpoint template_all_ind_occ (P : kername -> bool) (t : Ast.term) : bool :=
  match t with
  | Ast.tRel _ | Ast.tVar _ | Ast.tSort _ | Ast.tConst _ _
  | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ => true
  | Ast.tNat ind _ => P ind.(inductive_mind)
  | Ast.tStr n _ e => forallb P (string_names_blocks n) && template_all_ind_occ P e
  | Ast.tEvar _ args => forallb (template_all_ind_occ P) args
  | Ast.tCast t _ A => template_all_ind_occ P t && template_all_ind_occ P A
  | Ast.tProd _ A B | Ast.tLambda _ A B => template_all_ind_occ P A && template_all_ind_occ P B
  | Ast.tLetIn _ b A t => template_all_ind_occ P b && template_all_ind_occ P A && template_all_ind_occ P t
  | Ast.tApp f args => template_all_ind_occ P f && forallb (template_all_ind_occ P) args
  | Ast.tInd ind _ | Ast.tConstruct ind _ _ => P ind.(inductive_mind)
  | Ast.tCase ci p c brs => P ci.(ci_ind).(inductive_mind)
      && forallb (template_all_ind_occ P) p.(Ast.pparams)
      && (match p.(Ast.pinvert) with
          | Some indices => forallb (template_all_ind_occ P) indices
          | None => true
          end)
      && template_all_ind_occ P p.(Ast.preturn)
      && template_all_ind_occ P c && forallb (fun b => template_all_ind_occ P b.(Ast.bbody)) brs
  | Ast.tProj p c => P p.(proj_ind).(inductive_mind) && template_all_ind_occ P c
  | Ast.tFix defs _ | Ast.tCoFix defs _ =>
      forallb (fun d => template_all_ind_occ P d.(TemplateBasicAst.dtype)
        && template_all_ind_occ P d.(TemplateBasicAst.dbody)) defs
  | Ast.tArray _ arr def ty => forallb (template_all_ind_occ P) arr
      && template_all_ind_occ P def && template_all_ind_occ P ty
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

Lemma template_all_ind_occ_mkApps P f args :
  template_all_ind_occ P (Ast.mkApps f args) = template_all_ind_occ P f && forallb (template_all_ind_occ P) args.
Proof.
  destruct args; cbn; [now rw Bool.andb_true_r|].
  destruct f; cbn; try reflexivity.
  rw forallb_app. cbn. now rw !Bool.andb_assoc.
Qed.

Lemma all_ind_occ_trans P t : template_all_ind_occ P (trans t) = all_ind_occ P t.
Proof.
  induction t using term_forall_list_ind;
    cbn [trans all_ind_occ template_all_ind_occ];
    try rw template_all_ind_occ_mkApps;
    cbn [template_all_ind_occ]; autorewrite with map;
    unfold test_def in *; cbn in *; solve_all; try easy;
    try (repeat (f_equal; solve_all)).
  - now rw Bool.andb_true_r IHt4.
  - destruct p as [tag value]. destruct value; cbn in *;
    autorewrite with map; solve_all; try easy;
    repeat (f_equal; solve_all).
Qed.

(** The computational occurrence test of Template terms: the mirror of
    [noccur_plain], ignoring the case-inversion indices and every
    annotation. *)
Fixpoint template_noccur_plain k n (t : Ast.term) : bool :=
  match t with
  | Ast.tRel i => Nat.ltb i k || Nat.leb (k + n) i
  | Ast.tEvar ev args => forallb (template_noccur_plain k n) args
  | Ast.tLambda _ T M | Ast.tProd _ T M =>
    template_noccur_plain k n T && template_noccur_plain (S k) n M
  | Ast.tApp u v => template_noccur_plain k n u && forallb (template_noccur_plain k n) v
  | Ast.tCast c kind t => template_noccur_plain k n c && template_noccur_plain k n t
  | Ast.tLetIn na b t b' =>
    template_noccur_plain k n b && template_noccur_plain k n t && template_noccur_plain (S k) n b'
  | Ast.tCase ind p c brs =>
    (forallb (template_noccur_plain k n) p.(Ast.pparams)
     && template_noccur_plain (#|p.(Ast.pcontext)| + k) n p.(Ast.preturn))
    && template_noccur_plain k n c
    && forallb (fun b => template_noccur_plain (#|b.(Ast.bcontext)| + k) n b.(Ast.bbody)) brs
  | Ast.tProj p c => template_noccur_plain k n c
  | Ast.tFix mfix idx | Ast.tCoFix mfix idx =>
    let k' := #|mfix| + k in
    forallb (TemplateBasicAst.test_def (template_noccur_plain k n) (template_noccur_plain k' n)) mfix
  | Ast.tArray u arr def ty =>
    forallb (template_noccur_plain k n) arr
    && template_noccur_plain k n def && template_noccur_plain k n ty
  | _ => true
  end.

Lemma template_noccur_plain_mkApps k n f args :
  template_noccur_plain k n (Ast.mkApps f args)
  = template_noccur_plain k n f && forallb (template_noccur_plain k n) args.
Proof.
  destruct args as [|a args]; [cbn; now rw Bool.andb_true_r|].
  destruct f; cbn; try reflexivity.
  rw forallb_app. now rw Bool.andb_assoc.
Qed.

(** The annotation-free occurrence test is preserved by the translation. *)
Lemma noccur_plain_trans k n t : template_noccur_plain k n (trans t) = noccur_plain k n t.
Proof.
  induction t in k |- * using term_forall_list_ind;
    cbn [trans noccur_plain template_noccur_plain];
    try rw template_noccur_plain_mkApps;
    cbn [template_noccur_plain]; autorewrite with map;
    unfold test_def in *; cbn in *; solve_all; try easy;
    try (repeat (f_equal; solve_all)).
  all: try (now rw Bool.andb_true_r).
  all: try (destruct p as [tag value]; destruct value; cbn in *;
    autorewrite with map; solve_all; try easy; repeat (f_equal; solve_all)).
  all: try (unfold TemplateBasicAst.test_def; cbn;
    autorewrite with map; solve_all; try easy; repeat (f_equal; solve_all)).
  all: cbn [Ast.pparams Ast.pcontext Ast.preturn Ast.bcontext Ast.bbody];
    autorewrite with map; cbn [andb forallb];
    repeat match goal with |- (_ && _) = (_ && _) => f_equal end.
  all: try solve [eapply All_forallb_eq_forallb; [eassumption|]; cbn; intros ? ih; now apply ih].
  all: try solve [solve_all].
  all: try (match goal with a0 : All _ (_ :: _) |- _ =>
    inversion a0 as [|? ? h1 h2]; subst;
    first [now apply h1 | rw forallb_map; eapply All_forallb_eq_forallb; [exact h2|]; cbn; intros ? ih; now apply ih] end).
Qed.
