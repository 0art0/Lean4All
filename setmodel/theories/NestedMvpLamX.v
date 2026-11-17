(* Distributed under the terms of the MIT license. *)
(** * Run 51: a lambda at a lifted domain over a lifted reference to an indexed copy

    The key-argument class of route E, first stage (the shape of the
    argument of [All] in the [on_obligation] premise of [type_Fix]): the
    family argument of a container whose family parameter is
    [P : Up A0 -> Type_b'], written in the source as a lambda.  The
    elaborator gives it literally the parameter type,

      [fun x : Up A0 => tUp b b' X]      (codomain annotation [tSort b'])

    and its compiled form is a lambda over a lift chain over a reference
    to a copy, [fun x : Up A0 => tUp c b' (I_j params captures x)].

    This is the run 48 class [mvp_lamupc_arg_mb] (NestedMvpTarget.v) with
    two differences, both on the lambda domain [A]:

    - (a) the domain is accepted by [mvp_dom_wb] (run 43): the previous
      test (universe-free and [mvp_check] at the empty instance) or, with
      a level set, closed, within the level set up to lifts
      ([mvp_levels_wb]) and inferred at sort [sA] by the conversion-aware
      inference at the copy-side oracle;
    - (b) a capture of the copy that is the lambda variable is accepted
      when its binder type is syntactically [A] ([mvp_lxcap_typeb]); the
      previous test also asked [A] to be in the lift-free fragment
      [mvp_wfct].  The fact the model needs (the domain is closed and
      free of the target, [tau_free]) follows from [mvp_dom_wb].

    The class contains the run 48 one ([mvp_lamupx_of_lamupc]).

    STATUS (run 51): reader, inversion and containment only.
    NestedMvpCtorTyping.v types the class ([copy_arg_tgt_lamupx]) and
    ModelNestedTauSource.v gives its semantic form
    ([tau_lamn_of_lamupx]).  Nothing on the gate path reads the class: the
    dispatcher [mvp_arg_capb] is unchanged.  The definitions read no
    switch other than [mvp_cx] (as [mvp_lccap_typeb] does). *)
From Stdlib Require Import List ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
 NestedSupportedTarget NestedMvpCompile ModelNestedBlockRealization NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpCvLead NestedMvpInferX.
From MetaRocq.SetModel Require Import NestedMvpTarget.

Set Default Goal Selector "!".

Section LamX.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (ue : option LevelSet.t) (D : global_declarations) (target : kername) (md : mutual_inductive_body) (kn : kername).

(** (b): the capture test; the lambda variable at the domain itself. *)
Definition mvp_lxcap_typeb (A : term) (caps : list nested_binder) (r : term) (d : context_decl) : bool :=
  match r with
  | tRel (S r) => mvp_ccap_typeb caps (tRel r) d
  | tRel 0 => if mvp_cx then d.(decl_type) == A else false
  | _ => false
  end.

Lemma mvp_lxcap_of_lccap A caps r d : mvp_lccap_typeb target A caps r d = true -> mvp_lxcap_typeb A caps r d = true.
Proof.
  rewrite /mvp_lccap_typeb /mvp_lxcap_typeb. destruct r as [[|r]| | | | | | | | | | | | | | | | |]; try discriminate; [|exact id].
  move=> /andP [/andP [-> _] ->]. reflexivity.
Qed.

Lemma mvp_forallb2_impl {X Y : Type} (f g : X -> Y -> bool) : (forall x y, f x y = true -> g x y = true) ->
  forall l l', forallb2 f l l' = true -> forallb2 g l l' = true.
Proof.
  intros hfg. induction l as [|x l IH]; intros [|y l']; cbn; try discriminate; [reflexivity|].
  move=> /andP [h1 h2]. by rewrite (hfg _ _ h1) (IH _ h2).
Qed.

Section LamXIn.
Context (mt : mutual_inductive_body).

(** The lambda over the stripped reference: [mvp_lamccopyref_arg_mb] with
    (a) and (b).  The tests are sequenced by explicit [if]s, cheapest
    first. *)
Definition mvp_lamxcopyref_arg_mb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) (tInd ind u pars), tProd na' sA' sS' A' (tSort b') =>
    if sA' == sA then if sS' == sS then if A' == A then if b' == b then
    if na'.(binder_relevance) == na.(binder_relevance) then
    if relevance_of_sort sA == na.(binder_relevance) then if sS == Sort.super b then
    if ind.(inductive_mind) == target then if u == mvp_instance md then
    if #|md.(ind_bodies)| <=? ind.(inductive_ind) then
      match nth_error mt.(ind_bodies) ind.(inductive_ind) with
      | Some bd =>
        let rs := skipn #|md.(ind_params)| pars in
        if bd.(ind_sort) == b then
        if pars == mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs then
        if forallb2 (mvp_lxcap_typeb A caps) rs (List.rev bd.(ind_indices)) then
        if mvp_dom_wb ue D A sA then
          mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
            (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
              (List.rev (subst_instance (mvp_instance md) bd.(ind_indices))))
        else false else false else false else false
      | None => false
      end
    else false else false else false else false else false else false else false else false else false else false
  | _, _ => false
  end.

Lemma mvp_lamxcopyref_arg_mb_mt_inv caps ui a p : mvp_lamxcopyref_arg_mb_mt caps ui a p = true ->
  ∑ na na' sA b j bd A rs,
    a = tLambda na sA (Sort.super b) A (tSort b)
          (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs)) /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    mvp_dom_wb ue D A sA = true /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error mt.(ind_bodies) j = Some bd /\ bd.(ind_sort) = b /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
        (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) /\
    forallb2 (mvp_lxcap_typeb A caps) rs (List.rev bd.(ind_indices)).
Proof.
  rewrite /mvp_lamxcopyref_arg_mb_mt. destruct a; try discriminate. destruct a2; try discriminate. destruct a3; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  case: ifP => // e1. case: ifP => // e2. case: ifP => // e3. case: ifP => // e4.
  case: ifP => // e5. case: ifP => // e6. case: ifP => // e7. case: ifP => // e8. case: ifP => // e9.
  case: ifP => // hle. move/Nat.leb_le: hle => hle.
  apply eqb_eq in e1, e2, e3, e4, e5, e6, e7, e8, e9. destruct ind as [mi j]. cbn in e8, hle. subst.
  change (inductive_ind (mkInd target j)) with j.
  destruct (nth_error (ind_bodies mt) j) as [bd|] eqn:hb; [|discriminate]. cbv zeta.
  case: ifP => // e10. case: ifP => // e11. case: ifP => // hty. case: ifP => // hdom. intros hrel.
  apply eqb_eq in e10, e11.
  eexists _, _, _, _, j, bd, _, (skipn #|md.(ind_params)| args). rewrite -e11.
  repeat split; try eassumption; reflexivity.
Qed.

(** The lambda over the lift chain: the text of [mvp_lamupc_arg_mb] over
    the reader above. *)
Definition mvp_lamupx_arg_mb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) body, tProd na' sA' sS' A' (tSort b') =>
    if mvp_noup body then false else
    if b' == b then if sS == Sort.super b then if sS' == sS then
      match mvp_upc ue body b with
      | Some (c, x) =>
        if closedu 0 (tProd na' sA' (Sort.super c) A' (tSort c)) then
          mvp_lamxcopyref_arg_mb_mt caps ui (tLambda na sA (Sort.super c) A (tSort c) x)
            (vass p.(decl_name) p.(decl_sort) (tProd na' sA' (Sort.super c) A' (tSort c)))
        else false
      | None => false
      end
    else false else false else false
  | _, _ => false
  end.

Lemma mvp_lamupx_arg_mb_mt_inv caps ui a p : mvp_lamupx_arg_mb_mt caps ui a p = true ->
  ∑ na na' sA b c j bd A rs body,
    a = tLambda na sA (Sort.super b) A (tSort b) body /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    mvp_noup body = false /\
    mvp_upc ue body b =
      Some (c, tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs)) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    mvp_dom_wb ue D A sA = true /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error mt.(ind_bodies) j = Some bd /\ bd.(ind_sort) = c /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
        (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) /\
    forallb2 (mvp_lxcap_typeb A caps) rs (List.rev bd.(ind_indices)).
Proof.
  rewrite /mvp_lamupx_arg_mb_mt. destruct a; try discriminate. destruct a2; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  destruct (mvp_noup a3) eqn:hn; [discriminate|].
  case: ifP => // e1. case: ifP => // e2. case: ifP => // e3.
  apply eqb_eq in e1, e2, e3. subst.
  lazymatch goal with |- context [mvp_upc ue a3 ?b] => destruct (mvp_upc ue a3 b) as [[c x]|] eqn:hu; [|discriminate] end.
  case: ifP => // hcl h.
  destruct (mvp_lamxcopyref_arg_mb_mt_inv _ _ _ _ h)
    as (xna & xna' & xsA & xb & j & bd & xA & rs & ea & ep' & hrel & hdom & hr & hj & hb & eb & hri & hty).
  cbn [decl_type vass] in ep'. rewrite (PCUICUnivSubst.closedu_subst_instance ui _ hcl) in ep'.
  injection ea as ? ? _ ? ? ?. injection ep' as ? ? _ ? _. subst.
  repeat eexists; first [reflexivity | eassumption | idtac].
Qed.

(** The class contains the run 48 class. *)
Lemma mvp_lamxcopyref_of_lamccopyref caps ui a p :
  mvp_lamccopyref_arg_mb_mt ue D target md mt caps ui a p = true -> mvp_lamxcopyref_arg_mb_mt caps ui a p = true.
Proof.
  rewrite /mvp_lamccopyref_arg_mb_mt /mvp_lamxcopyref_arg_mb_mt. destruct a; try discriminate. destruct a2; try discriminate. destruct a3; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [e1 e2] e3] e4] e5] hcu] hfree] hcl] hck] e6] e7] e8] e9] hle] hm].
  move: hm. rewrite e1 e2 e3 e4 e5 e6 e7 e8 e9 hle.
  destruct (nth_error (ind_bodies mt) (inductive_ind ind)) as [bd|]; [|discriminate]. cbv zeta.
  move=> /andP [/andP [/andP [e10 e11] hrel] hty]. rewrite e10 e11 hrel.
  rewrite (mvp_forallb2_impl _ _ (mvp_lxcap_of_lccap _ _) _ _ hty) (mvp_dom_wb_of_okb _ _ _ _ hcu hfree hcl hck). reflexivity.
Qed.

Lemma mvp_lamupx_of_lamupc caps ui a p :
  mvp_lamupc_arg_mb_mt ue D target md mt caps ui a p = true -> mvp_lamupx_arg_mb_mt caps ui a p = true.
Proof.
  rewrite /mvp_lamupc_arg_mb_mt /mvp_lamupx_arg_mb_mt. destruct a; try discriminate. destruct a2; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  destruct (mvp_noup a3); [discriminate|].
  case: ifP => // _. case: ifP => // _. case: ifP => // _.
  lazymatch goal with |- context [mvp_upc ue a3 ?b] => destruct (mvp_upc ue a3 b) as [[c x]|]; [|discriminate] end.
  case: ifP => // _. exact (mvp_lamxcopyref_of_lamccopyref _ _ _ _).
Qed.

End LamXIn.

(** At the compiled target. *)
Definition mvp_lamupx_arg_mb : list nested_binder -> Instance.t -> term -> context_decl -> bool :=
  mvp_lamupx_arg_mb_mt (mvp_compile D kn target md).

Lemma mvp_lamupx_arg_mb_of_lamupc caps ui a p :
  mvp_lamupc_arg_mb ue D target md kn caps ui a p = true -> mvp_lamupx_arg_mb caps ui a p = true.
Proof. exact (mvp_lamupx_of_lamupc _ caps ui a p). Qed.

(** As the run 48 class, the class is empty without a level set. *)
Lemma mvp_lamupx_arg_mb_mt_none mt caps ui a p : ue = None -> mvp_lamupx_arg_mb_mt mt caps ui a p = false.
Proof.
  intros e. destruct (mvp_lamupx_arg_mb_mt mt caps ui a p) eqn:h; [|reflexivity].
  destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ h) as (na & na' & sA & b & c & j & bd & A & rs & body & _ & _ & hn & hu & _).
  exfalso. move: hn hu. destruct body; try discriminate. intros _. cbn [mvp_upc].
  rewrite /mvp_ue_sortb e. cbv iota. rewrite andb_false_r.
  case: (_ == _); [|discriminate]. case: (mvp_upb _ _); discriminate.
Qed.

End LamX.
