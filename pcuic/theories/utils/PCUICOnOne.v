(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.

From Stdlib Require Import ssreflect.
From Equations.Prop Require Import DepElim.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
Set Equations Transparent.
Set Default Goal Selector "!".

Abbreviation rtrans_clos := clos_refl_trans_n1.

Definition tDummy := tVar String.EmptyString.
Definition dummy_branch : branch term := mk_branch [] tDummy.

(** ** Reduction *)

(** *** One step strong beta-zeta-iota-fix-delta reduction

  Inspired by the reduction relation from Rocq in Rocq [Barras'99].
*)

Arguments OnOne2 {A} P%_type l l'.

Definition set_pcontext (p : predicate term) (pctx' : context) : predicate term :=
  {| pparams := p.(pparams);
      pindices := p.(pindices);
      psort := p.(psort);
      puinst := p.(puinst);
      pcontext := pctx';
      preturn := p.(preturn) |}.

Definition set_pcontext_two {p x} x' :
  set_pcontext (set_pcontext p x') x = set_pcontext p x :=
  eq_refl.

Definition set_preturn (p : predicate term) (pret' : term) : predicate term :=
  {| pparams := p.(pparams);
      pindices := p.(pindices);
      psort := p.(psort);
      puinst := p.(puinst);
      pcontext := p.(pcontext);
      preturn := pret' |}.

Definition set_preturn_two {p} pret pret' : set_preturn (set_preturn p pret') pret = set_preturn p pret :=
  eq_refl.

Definition set_pparams (p : predicate term) (pars' : list term) : predicate term :=
  {| pparams := pars';
     pindices := p.(pindices);
     psort := p.(psort);
     puinst := p.(puinst);
     pcontext := p.(pcontext);
     preturn := p.(preturn) |}.

Definition set_pparams_two {p pars} pars' : set_pparams (set_pparams p pars') pars = set_pparams p pars :=
  eq_refl.

Definition map_decl_na (f : aname -> aname) (g : term -> term) (d : context_decl) :=
  {| decl_name := f (decl_name d);
     decl_body := option_map g (decl_body d);
     decl_type := g (decl_type d);
     decl_sort := decl_sort d |}.

(** We do not allow alpha-conversion and P applies to only one of the
  fields in the context declaration. Used to define one-step context reduction. *)
(** A declaration's SORT is unchanged: reducing the declared type does not
    change the sort it was declared at, and the relation is used to define
    one-step context reduction. *)
Definition on_one_decl (P : term -> term -> Type)
  (d : context_decl) (d' : context_decl) : Type :=
  match d, d' with
  | {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |},
    {| decl_name := na'; decl_body := None; decl_type := ty'; decl_sort := s' |} =>
      Box (na = na') × Box (s = s') × P ty ty'
  | {| decl_name := na; decl_body := Some b; decl_type := ty; decl_sort := s |},
    {| decl_name := na'; decl_body := Some b'; decl_type := ty'; decl_sort := s' |} =>
      Box (na = na') × Box (s = s') ×
      ((P ty ty' × Box (b = b')) +
        (P b b' × Box (ty = ty')))
  | _, _ => Empty_set
  end.

Abbreviation on_one_decl1 P Γ := (on_one_decl (P Γ)).

Section OnOne_local_2.
  Context (P : forall (Γ : context), context_decl -> context_decl -> Type).

  Inductive OnOne2_local_env : context -> context -> Type :=
  | onone2_localenv_cons_abs Γ na na' s s' t t' :
      P Γ (vass na s t) (vass na' s' t') ->
      OnOne2_local_env (Γ ,, vass na s t) (Γ ,, vass na' s' t')
  | onone2_localenv_def Γ na na' s s' b b' t t' :
      P Γ (vdef na s b t) (vdef na' s' b' t') ->
      OnOne2_local_env (Γ ,, vdef na s b t) (Γ ,, vdef na' s' b' t')
  | onone2_localenv_cons_tl Γ Γ' d :
      OnOne2_local_env Γ Γ' ->
      OnOne2_local_env (Γ ,, d) (Γ' ,, d).
End OnOne_local_2.

#[global]
Instance OnOne2_local_env_length {P ctx ctx'} :
  HasLen (OnOne2_local_env P ctx ctx') #|ctx| #|ctx'|.
Proof.
  induction 1; simpl; lia.
Qed.
