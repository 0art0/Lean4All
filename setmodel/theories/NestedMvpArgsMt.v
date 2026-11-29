(** * Run 65: inversions of the key-argument checks at an arbitrary block

    The key-argument checks of [NestedMvpTarget.v] read the bodies of
    [mvp_compile]; their twins [mvp_*_mt] (Section [CopyChecksIn]) read
    those of an arbitrary block [mt].  This file gives the inversions of
    the twins (same statements as the [mvp_compile] ones, the lookup in
    [mt]), the decomposition of [mvp_arg_capb_mt] and the capture
    telescope of [mvp_args_capb_mt].  [NestedMvpCtorTyping.v] (Section
    [Copy]) reads the key arguments through them at a block [mt0] whose
    bodies agree with the generic block in sort and indices: [mvp_compile]
    for the old keys, the born block for the born ones. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualDeclarations
  NestedMvpCompile NestedMvpInfer NestedMvpTarget.
Set Default Goal Selector "!".

Section WithOrc.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Section ArgsMt.
Context (ue : option LevelSet.t) (D : global_declarations) (target : kername) (md : mutual_inductive_body)
  (mt : mutual_inductive_body).

Lemma mvp_copyref_arg_mb_mt_inv m ui a p : mvp_copyref_arg_mb_mt target md mt m ui a p ->
  ∑ j b, a = tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| m) /\
    #|md.(ind_bodies)| <= j /\ nth_error mt.(ind_bodies) j = Some b /\
    subst_instance ui p.(decl_type) = tSort b.(ind_sort) /\ b.(ind_indices) = [].
Proof.
  rewrite /mvp_copyref_arg_mb_mt. destruct a as [| | | | | | | | | | [mind j] u pars| | | | | | | |]; try discriminate.
  cbn [inductive_mind inductive_ind].
  destruct (mind == target) eqn:e1; [|discriminate]. destruct (#|md.(ind_bodies)| <=? j) eqn:e2; [|discriminate].
  cbn [andb]. destruct (u == mvp_instance md) eqn:e3; [|discriminate].
  destruct (pars == mvp_params_at #|md.(ind_params)| m) eqn:e4; [|discriminate]. cbn [andb].
  destruct (nth_error _ j) as [b|] eqn:hb; [|discriminate].
  destruct (subst_instance ui (decl_type p) == tSort (ind_sort b)) eqn:e5; [|discriminate]. cbn [andb].
  intros hi. exists j, b.
  rewrite (eqb_eq _ _ e1) (eqb_eq _ _ e3) (eqb_eq _ _ e4).
  split; [reflexivity|split; [exact (proj1 (Nat.leb_le _ _) e2)|split; [exact hb|split; [exact (eqb_eq _ _ e5)|]]]].
  destruct (ind_indices b); [reflexivity|discriminate].
Qed.

Lemma mvp_lamcopyref_arg_mb_mt_inv m ui a p : mvp_lamcopyref_arg_mb_mt ue D target md mt m ui a p = true ->
  ∑ na na' sA b j bd A, a = tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S m))) /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    closedu 0 A /\ mvp_ufreeb ue A /\ closedn 0 A /\
    mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error mt.(ind_bodies) j = Some bd /\ bd.(ind_sort) = b /\ bd.(ind_indices) = [].
Proof.
  rewrite /mvp_lamcopyref_arg_mb_mt. destruct a; try by []. destruct a2; try by []. destruct a3; try by [].
  destruct (subst_instance ui (decl_type p)) eqn:ep; try by []. destruct t2; try by [].
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7] h8] h9] h10] h11] h12] h13] h14] hle] h15].
  move/Nat.leb_le: hle => hle.
  repeat match goal with H : is_true (_ == _) |- _ => apply eqb_eq in H end.
  destruct ind as [mi j]. cbn [inductive_mind inductive_ind] in *. subst.
  destruct (nth_error (ind_bodies mt) j) as [bd|] eqn:hb; [|discriminate].
  move/andP: h15 => [e15 hi]. apply eqb_eq in e15. subst u.
  exists na, na0, sA, (ind_sort bd), j, bd, a1. repeat split; try assumption.
  all: try reflexivity. all: by destruct (ind_indices bd).
Qed.

Lemma mvp_ccopyref_arg_mb_mt_inv caps ui a p : mvp_ccopyref_arg_mb_mt target md mt caps ui a p ->
  ∑ j b rs, a = tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| #|caps| ++ rs) /\
    #|md.(ind_bodies)| <= j /\ nth_error mt.(ind_bodies) j = Some b /\
    subst_instance ui p.(decl_type) = tSort b.(ind_sort) /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|caps|)) 0
        (List.rev (subst_instance (mvp_instance md) b.(ind_indices)))) /\
    forallb2 (mvp_ccap_typeb caps) rs (List.rev b.(ind_indices)).
Proof.
  rewrite /mvp_ccopyref_arg_mb_mt. destruct a as [| | | | | | | | | | [mind j] u pars| | | | | | | |]; try discriminate.
  cbn [inductive_mind inductive_ind].
  destruct (mind == target) eqn:e1; [|discriminate]. destruct (#|md.(ind_bodies)| <=? j) eqn:e2; [|discriminate].
  cbn [andb]. destruct (u == mvp_instance md) eqn:e3; [|discriminate]. cbn [andb].
  destruct (nth_error _ j) as [b|] eqn:hb; [|discriminate].
  move=> /andP [/andP [/andP [e4 e5] hc] hty]. exists j, b, (skipn #|md.(ind_params)| pars).
  rewrite (eqb_eq _ _ e1) (eqb_eq _ _ e3) -(eqb_eq _ _ e4).
  split; [reflexivity|split; [exact (proj1 (Nat.leb_le _ _) e2)|split; [exact hb|split; [exact (eqb_eq _ _ e5)|split; [exact hc|exact hty]]]]].
Qed.

Lemma mvp_lamccopyref_arg_mb_mt_inv caps ui a p : mvp_lamccopyref_arg_mb_mt ue D target md mt caps ui a p = true ->
  ∑ na na' sA b j bd A rs,
    a = tLambda na sA (Sort.super b) A (tSort b)
          (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs)) /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    closedu 0 A /\ mvp_ufreeb ue A /\ closedn 0 A /\ mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error mt.(ind_bodies) j = Some bd /\ bd.(ind_sort) = b /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
        (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) /\
    forallb2 (mvp_lccap_typeb target A caps) rs (List.rev bd.(ind_indices)).
Proof.
  rewrite /mvp_lamccopyref_arg_mb_mt. destruct a; try by []. destruct a2; try by []. destruct a3; try by [].
  destruct (subst_instance ui (decl_type p)) eqn:ep; try by []. destruct t2; try by [].
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [e1 e2] e3] e4] e5] hcu] hfree] hcl] hck] e6] e7] e8] e9] hle] h].
  move/Nat.leb_le: hle => hle.
  apply eqb_eq in e1, e2, e3, e4, e5, e6, e7, e8, e9. destruct ind as [mi j]. cbn in e8, hle. subst.
  move: h. change (inductive_ind (mkInd target j)) with j.
  destruct (nth_error (ind_bodies mt) j) as [bd|] eqn:hb; [|discriminate].
  move=> /andP [/andP [/andP [e10 e11] hrel] hty]. apply eqb_eq in e10, e11.
  eexists _, _, _, _, j, bd, _, (skipn #|md.(ind_params)| args). rewrite -e11.
  repeat split; try eassumption; reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_mt_inv caps ui a p : mvp_upcopy_arg_mb_mt ue target md mt caps ui a p = true ->
  { s' : sort & { s0 : sort & { x : term |
    mvp_noup a = false /\ subst_instance ui p.(decl_type) = tSort s' /\
    mvp_upc ue a s' = Some (s0, x) /\ closedu 0 (tSort s0) /\
    mvp_ccopyref_arg_mb_mt target md mt caps ui x (vass p.(decl_name) p.(decl_sort) (tSort s0)) = true } } }.
Proof.
  rewrite /mvp_upcopy_arg_mb_mt /mvp_upc_wb.
  destruct (mvp_noup a) eqn:hn; [discriminate|].
  destruct (subst_instance ui p.(decl_type)) eqn:hT; try discriminate.
  lazymatch type of hT with _ = tSort ?s1 =>
    destruct (mvp_upc ue a s1) as [[s0 x]|] eqn:hu; [|discriminate];
    destruct (closedu 0 (tSort s0)) eqn:hc; [|discriminate];
    intros h; exists s1, s0, x; repeat split; assumption end.
Qed.

(** The decomposition of [mvp_arg_capb_mt] (as [mvp_arg_capb_orb]). *)
Lemma mvp_arg_capb_mt_orb caps ui a p : mvp_arg_capb_mt ue D target md mt caps ui a p =
  mvp_arg_r14_capb_mt ue D target md mt caps ui a p || mvp_hole_x_mb D target md caps ui a p || mvp_s2_arg_mb ue D target md caps ui a p ||
  (mvp_lx && mvp_upcopy_arg_mb_mt ue target md mt caps ui a p) || (mvp_ox && mvp_open_arg_wb ue D md mvp_px caps ui a p) ||
  (mvp_tx && mvp_clamn_arg_db ue D target md mvp_dx mvp_px caps ui a p) || (mvp_gx && mvp_lamupc_arg_mb_mt ue D target md mt caps ui a p) ||
  (mvp_ax && mvp_lamupx_arg_mb_mt ue D target md mt caps ui a p).
Proof.
  rewrite /mvp_arg_capb_mt.
  case: (mvp_arg_r14_capb_mt _ _ _ _ _ _ _ _ _) => //. case: (mvp_hole_x_mb _ _ _ _ _ _ _) => //. case: (mvp_s2_arg_mb _ _ _ _ _ _ _ _) => //.
  case: mvp_lx; case: (mvp_upcopy_arg_mb_mt _ _ _ _ _ _ _ _) => //.
  all: case: mvp_ox; case: (mvp_open_arg_wb _ _ _ _ _ _ _ _) => //.
  all: case: mvp_tx; case: (mvp_clamn_arg_db _ _ _ _ _ _ _ _ _ _) => //.
  all: case: mvp_gx; case: (mvp_lamupc_arg_mb_mt _ _ _ _ _ _ _ _ _) => //.
  all: case: mvp_ax; case: (mvp_lamupx_arg_mb_mt _ _ _ _ _ _ _ _ _) => //.
Qed.

Lemma mvp_args_capb_mt_telescope caps k cmd : mvp_args_capb_mt ue D target md mt caps k cmd -> mvp_cap_tel_wb ue D mvp_wx caps.
Proof. rewrite /mvp_args_capb_mt /mvp_args_r11_capb_mt /mvp_dargs_capb_mt. by move=> /orP [/andP [_ ->]|/andP [_ ->]]. Qed.

End ArgsMt.
End WithOrc.
