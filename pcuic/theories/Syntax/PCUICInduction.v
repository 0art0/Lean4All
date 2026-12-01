(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Program Lia BinPos Compare_dec Bool.
From MetaRocq.Utils Require Import utils LibHypsNaming.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICSize.
From Stdlib Require Import List.
From Equations Require Import Equations.
From Equations.Prop Require Import Subterm.

Set Asymmetric Patterns.
(* Deprecated since Rocq 9.3, but patterns across the development still spell
   out implicit constructor arguments, which this flag keeps accepting. *)
#[warning="-unknown-option,-deprecated-option-since-9.3"] Set Asymmetric Patterns No Implicits.
Import PCUICEnvTyping.

(** Derive the well-founded subterm relation for terms. Not so useful
  yet as it doesn't go throught lists.
  *)
(* Derive Subterm for term. *)

(** * Deriving a compact induction principle for terms

  Allows to get the right induction principle on lists of terms appearing
  in the term syntax (in evar, applications, branches of cases and (co-)fixpoints. *)

(** Custom induction principle on syntax, dealing with the various lists appearing in terms. *)

(** The binder domains of an arity, as a conjunction of [P]: the induction
    case of an arity lift [tUpA T s' f] receives them, since its type
    [arity_up T s'] is built from those domains and is not a subterm. *)
Fixpoint arity_doms (P : term -> Type) (T : term) : Type :=
  match T with
  | tProd _ _ _ A B => P A × arity_doms P B
  | _ => unit
  end.

Lemma term_forall_list_ind :
  forall P : term -> Type,
    (forall n : nat, P (tRel n)) ->
    (forall i : ident, P (tVar i)) ->
    (forall (n : nat) (l : list term), All P l -> P (tEvar n l)) ->
    (forall s, P (tSort s)) ->
    (forall (n : aname) (sA sB : sort) (A : term), P A -> forall B : term, P B ->
        P (tProd n sA sB A B)) ->
    (forall (n : aname) (sA sB : sort) (A : term), P A -> forall B : term, P B ->
        forall t : term, P t -> P (tLambda n sA sB A B t)) ->
    (forall (n : aname) (sB : sort) (b : term),
        P b -> forall B : term, P B -> forall t : term, P t ->
        forall T : term, P T -> P (tLetIn n sB b B t T)) ->
    (forall (n : aname) (sA sB : sort) (A : term), P A -> forall B : term, P B ->
        forall f a : term, P f -> P a -> P (tApp n sA sB A B f a)) ->
    (forall s (u : Instance.t), P (tConst s u)) ->
    (forall (i : inductive) (u : Instance.t) (args : list term),
        All P args -> P (tInd i u args)) ->
    (forall (i : inductive) (n : nat) (u : Instance.t) (args : list term),
        All P args -> P (tConstruct i n u args)) ->
    (forall (ind : case_info) (p : predicate term),
        tCasePredProp P P p -> forall c : term, P c -> forall l : list (branch term),
        tCaseBrsProp P l -> P (tCase ind p c l)) ->
    (forall (s : projection) (u : Instance.t) (pars : list term) (sp : sort)
        (t : term), All P pars -> P t -> P (tProj s u pars sp t)) ->
    (forall (m : mfixpoint) (n : nat), tFixProp P P m -> P (tFix m n)) ->
    (forall (m : mfixpoint) (n : nat), tFixProp P P m -> P (tCoFix m n)) ->
    (forall p, tPrimProp P p -> P (tPrim p)) ->
    (* last, so that bullet-ordered proofs keep their order *)
    (forall s s' (A : term), P A -> P (tUp s s' A)) ->
    (forall T s' (f : term), P T -> arity_doms P T -> P f -> P (tUpA T s' f)) ->
    (forall ind value, P (tNat ind value)) ->
    (forall n p e, P e -> P (tStr n p e)) ->
    forall t : term, P t.
Proof.
  intros until t. revert t.
  fix auxt 1.
  move auxt at top.
  destruct t; match goal with
                 H : _ |- _ => apply H
              end; auto.
  (* the domains of an arity lift's annotation *)
  all: try (match goal with |- arity_doms _ ?T => revert T end;
       fix auxd 1; intro T; destruct T; cbn; try exact tt;
       split; [apply auxt|apply auxd]).
  * revert l.
    fix auxl' 1.
    destruct l; constructor; [|apply auxl'].
    apply auxt.
  (* The arguments of a fully applied inductive type, then of a fully applied
     constructor. *)
  * revert args.
    fix auxl' 1.
    destruct args; constructor; [|apply auxl'].
    apply auxt.
  * revert args.
    fix auxl' 1.
    destruct args; constructor; [|apply auxl'].
    apply auxt.
  * split.
    generalize (pparams p).
    fix auxl' 1.
    destruct l; constructor; [|apply auxl'].
    apply auxt.
    split.
    { generalize (pindices p).
      fix auxl' 1.
      destruct l; constructor; [|apply auxl']. apply auxt. }
    split.
    + generalize (pcontext p).
      fix auxc 1.
      destruct l; constructor; [|apply auxc].
      destruct c. split. 2: apply auxt.
      simpl. destruct decl_body; simpl. apply auxt. constructor.
    + apply auxt.

  * revert brs.
    fix auxl' 1.
    destruct brs; constructor; [|apply auxl'].
    split.
    + generalize (bcontext b).
      fix auxc 1.
      destruct l; constructor; [|apply auxc].
      destruct c. split. 2: apply auxt.
      simpl. destruct decl_body; simpl. apply auxt. constructor.
    + apply auxt.

  * revert params.
    fix auxl' 1.
    destruct params; constructor; [|apply auxl'].
    apply auxt.

  * revert mfix.
    fix auxm 1.
    destruct mfix; constructor; [|apply auxm].
    split; apply auxt.
  * revert mfix.
    fix auxm 1.
    destruct mfix; constructor; [|apply auxm].
    split; apply auxt.

  * destruct prim. destruct p; cbn; intuition auto.
    destruct a. cbn.
    revert array_value.
    fix auxm 1; destruct array_value; constructor; [|apply auxm].
    apply auxt.
Defined.

Definition mkApps_decompose_app_rec t l :
  mkApps t l = mkApps (fst (decompose_app_rec t l)) (snd (decompose_app_rec t l)).
Proof.
  revert l; induction t; try reflexivity.
  intro l; cbn in *.
  exact (IHt3 (mk_app_annot na sA sB t1 t2 t4 :: l)).
Defined.

Definition mkApps_decompose_app t :
  t = mkApps  (fst (decompose_app t)) (snd (decompose_app t))
  := mkApps_decompose_app_rec t [].

  Section Reverse_Induction.

    Variable A : Type.
    Set Suggest Proof Using.

    Lemma rev_list_ind : forall P:list A-> Type,
      P [] ->
      (forall (a:A) (l:list A), P (rev l) -> P (rev (a :: l))) ->
      forall l:list A, P (rev l).
    Proof.
      induction l; auto.
    Defined.

    Let app_nil_r : forall l:list A, l ++ [] = l.
    Proof.
      induction l; simpl; f_equal; auto.
    Defined.

    Let app_assoc : forall l m n:list A, l ++ m ++ n = (l ++ m) ++ n.
    Proof.
      intros l m n; induction l; simpl; f_equal; auto.
    Defined.

    Let rev_app_distr : forall x y:list A, rev (x ++ y) = rev y ++ rev x.
    Proof.
      induction x as [| a l IHl].
      destruct y as [| a l].
      simpl.
      auto.

      simpl.
      rw app_nil_r; auto.

      intro y.
      simpl.
      rewrite -> (IHl y).
      rw app_assoc; trivial.
    Defined.

    Let rev_unit : forall (l:list A) (a:A), rev (l ++ [a]) = a :: rev l.
    Proof.
      intros.
      apply (rev_app_distr l [a]); simpl; auto.
    Defined.

    Let rev_involutive : forall l:list A, rev (rev l) = l.
    Proof.
      induction l as [| a l IHl].
      simpl; auto.

      simpl.
      rw (rev_unit (rev l) a).
      rw IHl; auto.
    Defined.

    Theorem rev_rec : forall P:list A -> Type,
      P [] ->
      (forall (x:A) (l:list A), P l -> P (l ++ [x])) -> forall l:list A, P l.
    Proof.
      intros.
      generalize (rev_involutive l).
      intros E; rewrite <- E.
      apply (rev_list_ind P).
      - auto.
      - simpl.
        intros.
        apply (X0 a (rev l0)).
        auto.
    Defined.

  End Reverse_Induction.


Lemma liftP_ctx_ind (P : term -> Type) (ctx : context) :
  (forall y, size y < context_size size ctx -> P y) ->
  All (ondecl P) ctx.
Proof.
  induction ctx; simpl; constructor; auto.
  * split.
    + destruct decl_body eqn:db; cbn. apply X; unfold decl_size.
      rw db; simpl; lia. exact tt.
    + apply X; cbn. unfold decl_size. simpl. lia.
  * apply IHctx; intros; apply X. lia.
Qed.

Lemma ctx_length_ind (P : context -> Type) (p0 : P [])
  (pS : forall d Γ, (forall Γ', #|Γ'| <= #|Γ| -> P Γ') -> P (d :: Γ))
  Γ : P Γ.
Proof.
  generalize (le_n #|Γ|).
  generalize #|Γ| at 2.
  induction n in Γ |- *.
  destruct Γ; [|simpl; intros; exfalso; lia].
  intros. apply p0.
  intros.
  destruct Γ; simpl in *.
  apply p0. apply pS. intros. apply IHn. simpl. lia.
Qed.

Lemma ctx_length_rev_ind (P : context -> Type) (p0 : P [])
  (pS : forall d Γ, (forall Γ', #|Γ'| <= #|Γ|  -> P Γ') -> P (Γ ++ [d]))
  Γ : P Γ.
Proof.
  generalize (le_n #|Γ|).
  generalize #|Γ| at 2.
  induction n in Γ |- *.
  destruct Γ using MRList.rev_ind; [|simpl; rw length_app; simpl; intros; exfalso; try lia].
  intros. apply p0.
  destruct Γ using MRList.rev_ind; simpl in *; rw ?length_app; simpl; intros Hlen.
  intros. apply p0.
  apply pS. intros. apply IHn. simpl. lia.
Qed.

Definition on_local_decl (P : context -> term -> Type) := lift_wf_term1 P.

(* TODO: remove List.rev *)
Lemma list_size_rev {A} size (l : list A)
  : list_size size (List.rev l) = list_size size l.
Proof.
  induction l; simpl. reflexivity.
  rw list_size_app IHl; cbn; lia.
Qed.

Definition onctx_rel (P : context -> term -> Type) (Γ Δ : context) :=
  All_local_env (on_local_decl (fun Δ => P (Γ ,,,  Δ))) Δ.

(** An application node's codomain lives under the node's own binder, so a
    context-indexed property reaches it in an extended context. *)
Definition on_annot_ctx (P : context -> term -> Type) Γ (a : app_annot) :=
  P Γ a.(aa_dom) ×
  P (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom)) a.(aa_cod) ×
  P Γ a.(aa_arg).

Definition CasePredProp (P : context -> term -> Type) Γ (p : predicate term) :=
  All (P Γ) p.(pparams) × onctx_rel P Γ (pcontext p) ×
  P (Γ ,,, inst_case_context p.(pparams) p.(puinst) p.(pcontext)) p.(preturn).

Definition CaseBrsProp p P Γ (brs : list (branch term)) :=
  All (fun x : branch term => onctx_rel P Γ (bcontext x) *
    P (Γ ,,, inst_case_context p.(pparams) p.(puinst)
    x.(bcontext)) (bbody x)) brs.
