(* Distributed under the terms of the MIT license. *)
(** * Run 48: a lambda over a lifted reference to an indexed copy

    The key-argument class of route G (the arity-lift class for a
    polymorphic container whose family parameter is an arity, such as
    [sigT]).  After the normaliser step of NestedMvpUpIndA.v and one
    certified eta step, the family argument of such a container is

      [fun t : A => tUp v v' X]          (codomain annotation [tSort v'])

    with [X] an inner occurrence.  Its compiled form is a lambda over a
    lift chain over a reference to a copy,

      [fun t : A => tUp c v' (I_j params captures t)]

    where [c] is the sort of the copy.  [mvp_lamupc_arg_mb] reads it: the
    chain is read by [mvp_upc] (the reader of run 39) from the codomain
    sort [v'] of the lambda, and the lambda over the stripped reference,
    re-annotated at the innermost lift source [c], is the run 11 class
    [mvp_lamccopyref_arg_mb] at the parameter type re-annotated the same
    way.  No arity lift [tUpA] is read.

    STATUS (run 48): this file is the argument reader and its inversion
    only; NestedMvpCtorTyping.v types the class ([copy_arg_tgt_lamupc]) and
    ModelNestedTauSource.v gives its semantic form ([tau_lamn_of_lamupc]).
    Nothing on the gate path reads the class yet: the dispatcher
    [mvp_arg_capb] is unchanged, and the compiler does not produce the
    form.  The definition is flag-free apart from the switches read by
    [mvp_lamccopyref_arg_mb] itself. *)
From Stdlib Require Import List ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
 NestedSupportedTarget NestedMvpCompile ModelNestedBlockRealization NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpCvLead NestedMvpInferX.
From MetaRocq.SetModel Require Import NestedMvpTarget.

Set Default Goal Selector "!".

Section LamUp.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (ue : option LevelSet.t) (D : global_declarations) (target : kername) (md : mutual_inductive_body) (kn : kername).

Definition mvp_lamupc_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) body, tProd na' sA' sS' A' (tSort b') =>
    if mvp_noup body then false else
    if b' == b then if sS == Sort.super b then if sS' == sS then
      match mvp_upc ue body b with
      | Some (c, x) =>
        if closedu 0 (tProd na' sA' (Sort.super c) A' (tSort c)) then
          mvp_lamccopyref_arg_mb ue D target md kn caps ui (tLambda na sA (Sort.super c) A (tSort c) x)
            (vass p.(decl_name) p.(decl_sort) (tProd na' sA' (Sort.super c) A' (tSort c)))
        else false
      | None => false
      end
    else false else false else false
  | _, _ => false
  end.

(** The class is disjoint from the unlifted one: the body is a lift. *)
Lemma mvp_lamupc_arg_mb_inv caps ui a p : mvp_lamupc_arg_mb caps ui a p = true ->
  ∑ na na' sA b c j bd A rs body,
    a = tLambda na sA (Sort.super b) A (tSort b) body /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    mvp_noup body = false /\
    mvp_upc ue body b =
      Some (c, tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs)) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    closedu 0 A /\ mvp_ufreeb ue A /\ closedn 0 A /\ mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error (mvp_compile D kn target md).(ind_bodies) j = Some bd /\ bd.(ind_sort) = c /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
        (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) /\
    forallb2 (mvp_lccap_typeb target A caps) rs (List.rev bd.(ind_indices)).
Proof.
  rewrite /mvp_lamupc_arg_mb. destruct a; try discriminate. destruct a2; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  destruct (mvp_noup a3) eqn:hn; [discriminate|].
  case: ifP => // e1. case: ifP => // e2. case: ifP => // e3.
  apply eqb_eq in e1, e2, e3. subst.
  lazymatch goal with |- context [mvp_upc ue a3 ?b] => destruct (mvp_upc ue a3 b) as [[c x]|] eqn:hu; [|discriminate] end.
  case: ifP => // hcl h.
  destruct (mvp_lamccopyref_arg_mb_inv _ _ _ _ _ _ _ _ _ h)
    as (xna & xna' & xsA & xb & j & bd & xA & rs & ea & ep' & hrel & hcu & hfree & hca & hck & hr & hj & hb & eb & hri & hty).
  cbn [decl_type vass] in ep'. rewrite (PCUICUnivSubst.closedu_subst_instance ui _ hcl) in ep'.
  injection ea as ? ? _ ? ? ?. injection ep' as ? ? _ ? _. subst.
  repeat eexists; first [reflexivity | eassumption | idtac].
Qed.

Lemma mvp_lamupc_arg_mb_none caps ui a p : ue = None -> mvp_lamupc_arg_mb caps ui a p = false.
Proof.
  intros e. destruct (mvp_lamupc_arg_mb caps ui a p) eqn:h; [|reflexivity].
  destruct (mvp_lamupc_arg_mb_inv _ _ _ _ h) as (na & na' & sA & b & c & j & bd & A & rs & body & _ & _ & hn & hu & _).
  exfalso. move: hn hu. destruct body; try discriminate. intros _. cbn [mvp_upc].
  rewrite /mvp_ue_sortb e. cbv iota. rewrite andb_false_r.
  case: (_ == _); [|discriminate]. case: (mvp_upb _ _); discriminate.
Qed.

(** ** The β-field of the class

    The field [P x] of a key whose argument [P] is [λ t. Up .. (copy .. t)].
    The compiler's reduct ([mvp_beta_leaf]) drops the lifts, so the copy
    field is the bare reference [copy .. x], typed at the source [b] of the
    innermost lift ([mvp_beta_src]), which must be the sort of the copy:
    the check is the local-index check [mvp_beta_redlcb] at [b] instead of
    the field sort [s], plus the lift chain of the lambda body from [b] to
    [s] ([mvp_upc]).  [mvp_beta_lccopyb] is the same check for an unlifted
    body ([mvp_beta_src] undefined). *)
Definition mvp_beta_lcupb (caps : list nested_binder) (q : nat) (X : term) (s : sort) : bool :=
  if mvp_cx then
    match mvp_beta_src target X with
    | Some b =>
      match mvp_lam_body #|mvp_args X| (mvp_head X) with
      | Some bdy =>
        match mvp_upc ue bdy s with
        | Some (b', _) => if b' == b then mvp_beta_redlcb ue D target md kn caps q X b else false
        | None => false
        end
      | None => false
      end
    | None => false
    end
  else false.

Lemma mvp_upc_chain t : forall s c x, mvp_upc ue t s = Some (c, x) -> mvp_up_chain c s.
Proof.
  induction t; intros s0 c x; cbn [mvp_upc]; try solve [intros [= <- _]; constructor].
  case: eqb_spec => // ->. destruct (mvp_upb _ _) eqn:hu; [|discriminate].
  destruct (mvp_ue_sortb ue s) ; [|discriminate]. destruct (mvp_ue_sortb ue _); [|discriminate].
  intros h. exact (mvp_up_chain_step _ _ _ (IHt _ _ _ h) hu).
Qed.

Lemma mvp_beta_lcupb_inv caps q X s : mvp_beta_lcupb caps q X s = true ->
  ∑ b, mvp_beta_src target X = Some b /\ mvp_up_chain b s /\
       mvp_beta_redlcb ue D target md kn caps q X b = true.
Proof.
  rewrite /mvp_beta_lcupb. destruct mvp_cx; [|discriminate].
  destruct (mvp_beta_src target X) as [b|]; [|discriminate].
  destruct (mvp_lam_body _ _) as [bdy|]; [|discriminate].
  destruct (mvp_upc ue bdy s) as [[b' x]|] eqn:hu; [|discriminate].
  destruct (b' == b) eqn:e; [|discriminate]. apply eqb_eq in e. intros h. subst b'. exists b. repeat split; [exact (mvp_upc_chain _ _ _ _ hu)|exact h].
Qed.

Lemma mvp_beta_lcupb_off caps q X s : mvp_cx = false -> mvp_beta_lcupb caps q X s = false.
Proof. rewrite /mvp_beta_lcupb. by move=> ->. Qed.

Lemma mvp_beta_lcupb_nosrc caps q X s : mvp_beta_src target X = None -> mvp_beta_lcupb caps q X s = false.
Proof. rewrite /mvp_beta_lcupb. move=> ->. by destruct mvp_cx. Qed.

(** ** Twins over a given compiled target

    As for the other classes of NestedMvpTarget.v, the same texts with the
    compiled target [mt] as a parameter, so that a gate that shares one
    compiled target can read them; at [mt := mvp_compile ..] they are the
    checks above. *)
Section LamUpIn.
Context (mt : mutual_inductive_body).

Definition mvp_lamupc_arg_mb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) body, tProd na' sA' sS' A' (tSort b') =>
    if mvp_noup body then false else
    if b' == b then if sS == Sort.super b then if sS' == sS then
      match mvp_upc ue body b with
      | Some (c, x) =>
        if closedu 0 (tProd na' sA' (Sort.super c) A' (tSort c)) then
          mvp_lamccopyref_arg_mb_mt ue D target md mt caps ui (tLambda na sA (Sort.super c) A (tSort c) x)
            (vass p.(decl_name) p.(decl_sort) (tProd na' sA' (Sort.super c) A' (tSort c)))
        else false
      | None => false
      end
    else false else false else false
  | _, _ => false
  end.

Definition mvp_beta_lcupb_mt (caps : list nested_binder) (q : nat) (X : term) (s : sort) : bool :=
  if mvp_cx then
    match mvp_beta_src target X with
    | Some b =>
      match mvp_lam_body #|mvp_args X| (mvp_head X) with
      | Some bdy =>
        match mvp_upc ue bdy s with
        | Some (b', _) => if b' == b then mvp_beta_redlcb_mt ue D target md mt caps q X b else false
        | None => false
        end
      | None => false
      end
    | None => false
    end
  else false.

End LamUpIn.

Lemma mvp_lamupc_arg_mb_mt_eq caps ui a p :
  mvp_lamupc_arg_mb_mt (mvp_compile D kn target md) caps ui a p = mvp_lamupc_arg_mb caps ui a p.
Proof. reflexivity. Qed.

Lemma mvp_beta_lcupb_mt_eq caps q X s :
  mvp_beta_lcupb_mt (mvp_compile D kn target md) caps q X s = mvp_beta_lcupb caps q X s.
Proof. reflexivity. Qed.

End LamUp.
