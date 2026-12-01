(* Distributed under the terms of the MIT license. *)
(* Stage 0 port of upstream Typing/PCUICClosedTyp.v.  Uses only [typing_ind_env].
   Dropped: red1_on_free_vars, red_on_free_vars (no red1_ind_all in this fork).
   [declared_inductive_closed_params] is reproved via [declared_minductive_closed]
   since [on_declared_inductive] is unavailable. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
     PCUICLiftSubst PCUICUnivSubst PCUICSigmaCalculus PCUICClosed
     PCUICOnFreeVars PCUICTyping PCUICGlobalEnv PCUICWeakeningEnvConv
     PCUICWeakeningEnv PCUICWeakeningEnvTyp.

From MetaRocq.PCUIC Require Import PCUICClosedConv.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion}.


Lemma declared_projection_closed_ind {cf:checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ}{mdecl idecl cdecl p pdecl} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  on_global_env (fun _ => closed_judgment) Σ ->
  closedn (S (ind_npars mdecl)) pdecl.(proj_type).
Proof.
  intros isdecl X0.
  pose proof (declared_minductive_to_gen (P:=lift_typing typing)
    (wfΣ:=wfΣ) isdecl.p1.p1.p1) as found.
  destruct (lookup_on_global_env X0 found) as [prefix [valid [extends formed]]].
  change (on_inductive (fun _ => closed_judgment)
    prefix p.(proj_ind).(inductive_mind) mdecl) in formed.
  pose proof (onParams formed) as onpars.
  pose proof (onNpars formed) as parslen.
  pose proof isdecl.p1.p1.p2 as selected.
  pose proof (nth_error_alli selected (onInductives formed)) as oib.
  pose proof (onProjections oib) as projections.
  pose proof isdecl.p2.p1 as projection_found.
  destruct (ind_projs idecl) as [|projection rest] eqn:projected.
  { destruct p.(proj_arg); discriminate projection_found. }
  destruct (ind_ctors idecl) as [|? []] eqn:Heq; try contradiction.
  apply on_projs in projections. rw projected in projections.
  pose proof (unbox (nth_error_alli projection_found projections)) as onp.
  red in onp.
  destruct (nth_error (smash_context [] _) _) eqn:Heq'; try contradiction.
  destruct onp as [onna onp]. rw onp.
  pose proof (onConstructors oib) as onc.
  red in onc. rw Heq in onc. inv onc. clear X1.
  eapply on_cargs in X.
  simpl.
  (* ONE substitution, the projections.  The [inds] layer is gone: a
     constructor's type names its block, so nothing substitutes the block's
     inductives away, and [on_cargs] lives in a context holding the parameters
     alone rather than the arities context followed by them. *)
  eapply closedn_subst0.
  { (* the projections a [tProj] node records are closed, because the
       parameters it records are the SMASHED ones, of which there are
       [ind_npars] *)
    assert (hp : forallb (closedn (S (ind_npars mdecl)))
                   (to_extended_list_k (smash_context [] (ind_params mdecl)) 1)).
    { replace (S (ind_npars mdecl))
        with (1 + #|smash_context [] (ind_params mdecl)|) by (len; lia).
      apply closedn_to_extended_list_k. }
    clear -hp. induction p.(proj_arg); simpl; auto. }
  rw projs_length /=.
  eapply (@closed_upwards (ind_npars mdecl + p.(proj_arg) + 1)).
  2:lia.
  eapply closedn_lift.
  clear -parslen isdecl Heq' onpars X.
  rename X into args.
  apply sorts_local_ctx_Pclosed in args.
  red in onpars.
  eapply All_local_env_Pclosed in onpars.
  epose proof (Alli_app_inv onpars) as Xa.
  rw List.length_rev in Xa.
  eapply (Alli_shiftn (P:=fun i d => Box (closed_decl i d))) in args.
  rw Nat.add_0_r in args.
  rw Nat.add_0_l in Xa.
  specialize (Xa args).
  rw -List.rev_app_distr in Xa.
  clear onpars args.
  apply (closed_smash_context_unfold 0) in Xa.
  eapply Alli_rev_nth_error in Xa; eauto.
  destruct Xa as [Xa].
  rw smash_context_length in Xa. simpl in Xa.
  eapply nth_error_Some_length in Heq'.
  rw smash_context_length in Heq'. simpl in Heq'.
  unfold closed_decl in Xa.
  move/andP: Xa => [] _ cl.
  eapply closed_upwards. eauto.
  rw context_assumptions_app parslen.
  rw context_assumptions_app in Heq'. lia.
Qed.


Lemma declared_decl_closed_ind {cf : checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ} {cst decl} :
  lookup_env Σ cst = Some decl ->
  on_global_env (fun _ => closed_judgment) Σ ->
  ∑ prefix, on_global_decl (fun _ => closed_judgment)
                 prefix cst decl.
Proof.
  intros hl hg.
  destruct (lookup_on_global_env hg hl) as [prefix [valid [extends checked]]].
  now exists prefix.
Qed.

Lemma declared_minductive_closed_ind {cf:checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ}{mdecl mind} :
  on_global_env (fun _ => closed_judgment) Σ ->
  declared_minductive Σ mind mdecl ->
  closed_inductive_decl mdecl.
Proof.
  intros HΣ decl. pose proof (decl_ := decl).
  unshelve eapply declared_minductive_to_gen in decl; tea.
  pose proof (declared_decl_closed_ind decl) as decl'.
  destruct (decl' HΣ) as [prefix checked]. clear decl'. rename checked into decl'.
  red in decl'.
  unfold closed_inductive_decl.
  apply andb_and. split. apply onParams in decl'.
  now apply closedn_All_local_env in decl'; auto.
  apply onInductives in decl'.
  eapply All_forallb.

  assert (Alli (fun i =>  declared_inductive Σ {| inductive_mind := mind; inductive_ind := i |} mdecl)
    0 (ind_bodies mdecl)).
  { eapply forall_nth_error_Alli. intros.
    split; auto.  }
  eapply Alli_mix in decl'; eauto. clear X.
  clear decl.
  eapply Alli_All; eauto.
  intros n x [decli oib].
  rw /closed_inductive_body.
  apply andb_and; split. apply andb_and. split.
  - rw andb_and. split.
    * apply onArity in oib.
      destruct oib as [oib]. now move/andP: oib => [] /=.
    * pose proof (onArity oib) as X. unfold on_type_rel in X. destruct X as [X].
      rw oib.(ind_arity_eq) in X.
      cbn in X.
      rw !closedn_it_mkProd_or_LetIn /= !andb_true_r in X.
      now move/andP: X.
  - pose proof (onConstructors oib).
    red in X. eapply All_forallb. eapply All2_All_left; eauto.
    intros cdecl cs X0;
    move: (on_ctype X0) => [Hty] /=. move: Hty. unfold on_type_rel. cbn.
    simpl. unfold closed_constructor_body.
    intros Hty.
    (* [cstr_type] is CLOSED, so there is no arities depth to strip, and the
       conclusion is a [tInd] NODE, so its closedness is that of its arguments
       rather than a [mkApps] head plus a spine. *)
    rw Hty.
    rw X0.(cstr_eq) closedn_it_mkProd_or_LetIn in Hty.
    move/andP: Hty => [] _.
    rw closedn_it_mkProd_or_LetIn.
    move/andP=> [] ->.
    rw /cstr_concl /= forallb_app.
    move/andP=> [] _ ->.
    now rw andb_true_r.

  - eapply All_forallb.
    pose proof (onProjections oib).
    destruct (eq_dec (ind_projs x) []) as [->|eq]; try constructor.
    destruct (ind_projs x) in X, eq; try congruence. clear eq.
    destruct (ind_ctors x) as [|cdecl []] eqn:hcdecl; try contradiction.
    apply on_projs in X.
    assert (Alli (fun i pdecl => declared_projection Σ
      (mkProjection {| inductive_mind := mind; inductive_ind := n |} mdecl.(ind_npars) i) mdecl x cdecl pdecl)
      0 (ind_projs x)).
    { eapply forall_nth_error_Alli.
      intros. split; auto. split; auto. cbn. now rw hcdecl. }
    eapply (Alli_All X0). intros.
    now eapply declared_projection_closed_ind in H.
Qed.

Arguments Nat.ltb : simpl never.

Lemma typecheck_closed `{cf : checker_flags} {gc : GuardChecker} :
  env_prop (fun Σ Γ t T =>
              Box (closedn #|Γ| t && closedn #|Γ| T))
           (fun _ => closed_judgment)
           (fun Σ Γ => Box (closed_ctx Γ)).
Proof.
  assert (X := weaken_env_prop_closed).
  apply typing_ind_env; intros * wfΣ Γ wfΓ *; intros; unfold closed_judgment in *;
  apply box; repeat match goal with h : Box _ |- _ => destruct h as [h] end;
  unfold lift_wfb_term in *; cbn in *;
  rewrite -> ?andb_and in *; try solve [intuition auto].

  - destruct X0 as (Htm & s & (_ & [Hty]) & _).
    rw /= andb_true_r in Hty. split; tas.
    destruct j_term => //=.
    move:Htm => [] _ [/andP []] //.

  - now apply closedn_All_local_closed in X0.

  - pose proof (nth_error_Some_length H).
    elim (Nat.ltb_spec n #|Γ|); intuition auto. all: try lia. clear H1.

    induction Γ in n, H, H0, X0 |- *.
    { rw nth_error_nil in H. cbn in *. discriminate. }
    destruct n.
    simpl in H. noconf H. simpl.
    rw -Nat.add_1_r. apply closedn_lift.
    rw closedn_ctx_cons in X0. move/andP: X0 => [_ ca].
    destruct a as [na [b|] ty]. simpl in ca.
    rw /test_decl /= in ca.
    now move/andP: ca => [_ cty].
    now rw /test_decl /= in ca.
    simpl.
    rw -Nat.add_1_r.
    rw -(simpl_lift _ (S n) 0 1 0); try lia.
    apply closedn_lift. apply IHΓ; auto.
    rw closedn_ctx_cons in X0.
    now move/andP: X0 => [closed_tail _]. simpl in H0; lia.

  (* [type_LetIn] types a let by its zeta reduct, so this case substitutes the
     definition into the body's type. *)
  - intuition auto.
    generalize (closedn_subst [b] #|Γ| 0 b'_ty). rw Nat.add_0_r.
    move=> Hs. apply: Hs => /=; [now rw andb_true_r|].
    rw Nat.add_1_r. auto.

  (* [type_App]: the conclusion type is the codomain under the argument. *)
  - intuition auto.
    generalize (closedn_subst [u] #|Γ| 0 B). rw Nat.add_0_r.
    move=> Hs. apply: Hs => /=; [now rw andb_true_r|].
    rw Nat.add_1_r. auto.

  - unshelve eapply declared_constant_to_gen in H; tea.
    rw closedn_subst_instance.
    eapply lookup_on_global_env in X0; eauto.
    destruct X0 as (Σ' & hext & [onu HΣ'] & [[[IHtm IHty]%andb_and] _]).
    simpl in *.
    eauto using closed_upwards with arith.

  (* [type_Ind]: the node is SATURATED, so what has to be closed is its
     arguments, which the [ctx_inst] premise gives one by one; its type is a
     sort, which is closed outright.  The declaration's arity does not come into
     it any more. *)
  - split; [|reflexivity]. now eapply closedn_args_of_ctx_inst; tea.

  (* [type_Construct]: the node's ARGUMENTS, read off the [ctx_inst] premise as
     at [type_Ind], and then the type the node gets, whose parameters are among
     those arguments and whose indices are the declared ones under the
     substitution they make. *)
  - assert (hargs : forallb (closedn #|Γ|) args)
      by (eapply closedn_args_of_ctx_inst; tea).
    assert (hlen : #|args| = context_assumptions (cstr_telescope ind mdecl cdecl u)).
    { erewrite ctx_inst_length; tea. now rw context_assumptions_rev. }
    split; [exact hargs|].
    rw forallb_app. apply/andP; split.
    + move/forallb_All: hargs => hall.
      apply All_forallb. now apply All_firstn.
    + destruct isdecl as [Hidecl Hcdecl].
      eapply declared_minductive_closed_ind in X0; tea. 2:exact Hidecl.p1.
      eapply closedn_cstr_node_indices; tea.
      eapply closed_ind_closed_cstrs in X0; tea.
      now eapply nth_error_all in Hcdecl; tea.

  - destruct X4 as [clret _].
    destruct X8 as [clc clty].
    (* the scrutinee's type is a saturated NODE, so its closedness is that of
       its arguments rather than a [mkApps] head plus a spine *)
    cbn in clty.
    rw forallb_app in clty. move/andP: clty => [clpar clinds].
    rw app_context_length in clret.
    red in H5. eapply Forall2_All2 in H5; [|exact (fun _ _ shape => shape)].
    eapply All2i_All2_mix_left in X9; eauto.
    eapply declared_minductive_closed_ind in X0; tea. 2:exact isdecl.
    pose proof (closed_ind_closed_cstrs X0 isdecl).
    eapply All2i_All_mix_left in X9; tea. clear X10.
    intuition auto.
    + unfold test_predicate_k. simpl. rtoProp; intuition eauto.
      { now rw H7. }
      rw (closedn_ctx_alpha X2).
      eapply closed_ind_predicate_context in X0; tea.
      rw (wf_predicate_length_pars H0).
      now rw (declared_minductive_ind_npars isdecl).
      rw (All2_length X2).
      rw /predctx in clret.
      rw case_predicate_context_length_indices // in clret.
      { now rw ind_predicate_context_length. }
    + clear H5. solve_all. unfold test_branch_k.
      repeat match goal with h : Box _ |- _ => destruct h as [h] end. solve_all.
      * rw (closedn_ctx_alpha a2).
        unshelve eapply (closed_cstr_branch_context_gen
          (positivity_criterion := positivity_criterion)) in X0; tea. exact ci.
        rw (wf_predicate_length_pars H0).
        now rw (declared_minductive_ind_npars isdecl).
      * rw (All2_length a2).
        len in H12.
        rw case_branch_context_length_args in H12 => //.
        now rw cstr_branch_context_length.
  (* [type_Proj]'s case is closed by the [try solve [intuition auto]] above:
     the rule carries the typing of its conclusion type, so the induction
     hypothesis at that premise IS the closedness this case needs. *)

  - clear H.
    split. solve_all.
    rw /on_def_type /on_def_body ?andb_and in a0, b |- *. cbn in *.
    simpl in *. unfold test_def.
    rewrite -> app_context_length in *.
    subst types.
    rw fix_context_length in b. intuition auto.
    { destruct a0 as [hty], b as [hb]. move/andP: hb => [hbody _].
      now apply/andP. }
    exact (unbox (nth_error_all H0 X2)).

  - split. solve_all.
    rw /on_def_type /on_def_body ?andb_and in a0, b |- *. cbn in *.
    simpl in *. unfold test_def.
    rewrite -> app_context_length in *.
    subst types.
    rw fix_context_length in b. intuition auto.
    { destruct a0 as [hty], b as [hb]. move/andP: hb => [hbody _].
      now apply/andP. }
    exact (unbox (nth_error_all H0 X2)).

  (* [type_Prim]: a scalar is closed and its type is a constant; an array is
     closed when its type, default and values are, and its type is an
     application of the array constant to the (closed) element type. *)
  - destruct X1 as [i|f|s|a wfl hty hdef hvals]; cbn.
    1-3: split; reflexivity.
    rewrite -> ?andb_and in *. cbn in *.
    inversion X2; subst.
    solve_all.
    all: repeat match goal with h : Box _ |- _ => destruct h end.
    all: try solve [move/andP: i => [? _]; assumption | move/andP: i0 => [? _]; assumption | move/andP: i1 => [? _]; assumption].

Qed.

Lemma declared_minductive_closed {cf:checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ} {mdecl mind} :
  declared_minductive Σ mind mdecl ->
  closed_inductive_decl mdecl.
Proof.
  eapply declared_minductive_closed_ind; tea.
  now apply (env_prop_sigma typecheck_closed).
Qed.

Lemma declared_inductive_closed {cf:checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ} {mdecl mind idecl} :
  declared_inductive Σ mind mdecl idecl ->
  closed_inductive_body mdecl idecl.
Proof.
  intros [decli hnth].
  eapply declared_minductive_closed in decli; tea.
  move/andP: decli => [clpars cli].
  solve_all. eapply nth_error_all in cli; eauto.
  now simpl in cli.
Qed.

Lemma declared_projection_closed {cf:checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ}{mdecl idecl p cdecl pdecl} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  closedn (S (ind_npars mdecl)) pdecl.(proj_type).
Proof.
  intros; unshelve eapply declared_projection_closed_ind; eauto.
  unshelve eapply (env_prop_sigma typecheck_closed); eauto.
Qed.

Lemma declared_inductive_closed_pars_indices {cf:checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ} {mdecl mind idecl} :
  declared_inductive Σ mind mdecl idecl ->
  closed_ctx (ind_params mdecl ,,, ind_indices idecl).
Proof.
  intros decli.
  pose proof (declared_minductive_closed (proj1 decli)).
  move/andP: H => [] clpars _. move: decli.
  move/declared_inductive_closed.
  move/andP => [] /andP [] clind clbodies.
  move/andP: clind => [] _ indpars _.
  now rw closedn_ctx_app clpars indpars.
Qed.

Lemma declared_constructor_closed {cf:checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ} {mdecl idecl c cdecl} :
  declared_constructor Σ c mdecl idecl cdecl ->
  closed_constructor_body mdecl cdecl.
Proof.
  intros declc.
  generalize (declared_minductive_closed declc).
  rw /closed_inductive_decl.
  rw /closed_inductive_body.
  move/andP=> [_ clbs].
  destruct declc.
  destruct H.
  solve_all.
  eapply nth_error_all in clbs; eauto.
  simpl in clbs.
  move/andP: clbs => [] /andP [] _ clc _.
  solve_all.
  eapply nth_error_all in clc; eauto. now simpl in clc.
Qed.


Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Lemma subject_closed {cf} {gc : GuardChecker} {Σ} {wfΣ : wf Σ.1} {Γ t T} :
  Σ ⨾ Γ ⊢ t : T ->
  closedn #|Γ| t.
Proof.
  now move/(env_prop_typing typecheck_closed) => [/andP [ct _]].
Qed.

Lemma type_closed {cf} {gc : GuardChecker} {Σ} {wfΣ : wf Σ.1} {Γ t T} :
  Σ ⨾ Γ ⊢ t : T ->
  closedn #|Γ| T.
Proof.
  now move/typecheck_closed => [_ [_ [/andP [_ ct]]]].
Qed.

#[local] Hint Extern 4 (closedn #|?Γ| ?A = true) =>
  match goal with
  | [ H : _ ;;; Γ |- A : _ |- _ ] => exact (subject_closed H)
  end : fvs.

#[local] Hint Extern 4 (closedn #|?Γ| ?A = true) =>
  match goal with
  | [ H : _ ;;; Γ |- _ : A |- _ ] => exact (type_closed H)
  end : fvs.

#[local] Hint Extern 10 => progress unfold PCUICTypingDef.typing in * : fvs.

Lemma lift_typing_closed {cf:checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ j} :
  lift_typing typing Σ Γ j ->
  lift_wf_term (fun t => Box (closedn #|Γ| t)) j.
Proof.
  intro Hj. apply lift_typing_subject with (1 := Hj) => t T.
  intros Ht. exact (box (subject_closed Ht)).
Qed.

Lemma isTypeRel_closed {cf:checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ T r} : isTypeRel Σ Γ T r -> closedn #|Γ| T.
Proof. move/lift_typing_closed => [_ [h]]. exact h. Qed.

Lemma isType_closed {cf:checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ T} : isType Σ Γ T -> closedn #|Γ| T.
Proof. move/lift_typing_closed => [_ [h]]. exact h. Qed.

#[local] Hint Extern 4 (closedn #|?Γ| ?A = true) =>
  match goal with
  | [ H : isType _ Γ A |- _ ] => exact (isType_closed H)
  | [ H : isTypeRel _ Γ A _ |- _ ] => exact (isTypeRel_closed H)
  end : fvs.

Lemma is_open_term_closed (Γ : context) t :
  closedn #|Γ| t = is_open_term Γ t.
Proof.
  rw closedP_on_free_vars.
  eapply on_free_vars_ext.
  now rw closedP_shiftnP.
Qed.

Lemma is_closed_ctx_closed (Γ : context) :
  closed_ctx Γ = is_closed_context Γ.
Proof.
  rw closedn_ctx_on_free_vars //.
Qed.

#[local] Hint Rewrite is_open_term_closed is_closed_ctx_closed : fvs.
#[local] Hint Extern 4 => progress autorewrite with fvs : fvs.

Lemma subject_is_open_term {cf:checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ t T} :
  Σ ⨾ Γ ⊢ t : T ->
  is_open_term Γ t.
Proof.
  move/subject_closed.
  now rw is_open_term_closed.
Qed.

Lemma type_is_open_term {cf:checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ t T} :
  Σ ⨾ Γ ⊢ t : T ->
  is_open_term Γ T.
Proof.
  move/type_closed. now rw is_open_term_closed.
Qed.

Lemma isTypeRel_is_open_term {cf:checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ T r} :
  isTypeRel Σ Γ T r ->
  is_open_term Γ T.
Proof.
  move/isType_closed. now rw is_open_term_closed.
Qed.

Lemma isType_is_open_term {cf:checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ T} :
  isType Σ Γ T ->
  is_open_term Γ T.
Proof.
  move/isType_closed. now rw is_open_term_closed.
Qed.

Lemma closed_wf_local `{checker_flags} {gc : GuardChecker} {Σ Γ} :
  wf Σ.1 ->
  wf_local Σ Γ ->
  closed_ctx Γ.
Proof.
  intros wfΣ wfΓ.
  exact (unbox (env_prop_wf_local typecheck_closed Σ wfΣ _ wfΓ)).
Qed.

#[local] Hint Extern 4 (is_open_term ?Γ ?A = true) =>
  match goal with
  | [ H : _ ;;; Γ |- A : _ |- _ ] => exact (subject_is_open_term H)
  end : fvs.

#[local] Hint Extern 4 (is_open_term ?Γ ?A = true) =>
  match goal with
  | [ H : _ ;;; Γ |- _ : A |- _ ] => exact (type_is_open_term H)
  end : fvs.

#[local] Hint Extern 4 (is_open_term ?Γ ?A = true) =>
  match goal with
  | [ H : isType _ Γ A |- _ ] => exact (isType_is_open_term H)
  end : fvs.

#[local] Hint Extern 4 (is_open_term ?Γ ?A = true) =>
  match goal with
  | [ H : isTypeRel _ Γ A _ |- _ ] => exact (isTypeRel_is_open_term H)
  end : fvs.

Lemma closed_ctx_on_ctx_free_vars Γ : closed_ctx Γ = on_ctx_free_vars (closedP #|Γ| xpredT) Γ.
Proof.
  rw closedn_ctx_on_free_vars.
  now rw -on_free_vars_ctx_on_ctx_free_vars shiftnP_closedP shiftnP_xpredT Nat.add_0_r.
Qed.

Lemma wf_local_closed_context `{checker_flags} {gc : GuardChecker} {Σ Γ} {wfΣ : wf Σ} : wf_local Σ Γ -> on_free_vars_ctx xpred0 Γ.
Proof.
  move/(closed_wf_local wfΣ).
  now rw closed_ctx_on_ctx_free_vars on_free_vars_ctx_on_ctx_free_vars_closedP.
Qed.

Lemma typing_closed_context {cf} {gc : GuardChecker} {Σ} {wfΣ : wf Σ} {Γ T U} :
  Σ ⨾ Γ ⊢ T : U ->
  is_closed_context Γ.
Proof.
  now move/typing_wf_local/wf_local_closed_context.
Qed.

#[local] Hint Extern 4 (is_closed_context ?Γ = true) =>
  match goal with
  | [ H : _ ;;; Γ |- _ : _ |- _ ] => exact (typing_closed_context H)
  end : fvs.

Lemma ctx_inst_closed {cf:checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ i Δ :
  wf Σ.1 -> ctx_inst (typing Σ) Γ i Δ -> All (closedn #|Γ|) i.
Proof.
  intros wfΣ; induction 1; auto; constructor; auto; fvs.
Qed.

#[local] Hint Resolve ctx_inst_closed : fvs.



Lemma declared_constant_closed_type {cf:checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ} {cst decl} :
  declared_constant Σ cst decl ->
  closed decl.(cst_type).
Proof.
  apply (env_prop_sigma typecheck_closed) in wfΣ.
  intros h. unshelve eapply declared_constant_to_gen in h; tea.
  eapply lookup_on_global_env in h. 2: eauto.
  destruct h as (Σ' & ext & wfΣ' & [[[Htm Hty]%andb_and] _]).
  easy.
Qed.


Lemma declared_constant_closed_body {cf : checker_flags} {gc : GuardChecker} :
  forall (Σ : global_env) cst decl body,
    wf Σ ->
    declared_constant Σ cst decl ->
    decl.(cst_body) = Some body ->
    closed body.
Proof.
  intros Σ cst decl body hΣ h e.
  apply (env_prop_sigma typecheck_closed) in hΣ.
  unshelve eapply declared_constant_to_gen in h; tea.
  eapply lookup_on_global_env in h. 2: eauto.
  destruct h as (Σ' & ext & wfΣ' & [[[Htm _]%andb_and] _]).
  simpl in Htm.
  rw e in Htm.
  easy.
Qed.


Lemma declared_inductive_closed_type {cf:checker_flags} {gc : GuardChecker} :
  forall Σ mdecl ind idecl,
    wf Σ ->
    declared_inductive Σ ind mdecl idecl ->
    closed idecl.(ind_type).
Proof.
  intros Σ mdecl ind idecl hΣ h.
  apply (env_prop_sigma typecheck_closed) in hΣ.
  unfold declared_inductive in h.
  destruct h as [h1 h2].
  unshelve eapply declared_minductive_to_gen in h1; tea.
  eapply lookup_on_global_env in h1. 2: eauto.
  destruct h1 as (Σ' & ext & wfΣ' & decl').
  red in decl'. destruct decl' as [h ? ?].
  eapply Alli_nth_error in h. 2: eassumption.
  (* [on_ind_body] gained [ind_type_sort_eq] between [ind_arity_eq] and
     [onArity], so the arity's closedness is one field further along. *)
  simpl in h. now destruct h as [? ? [[? h]%andb_and] ? ? ?].
Qed.


Lemma declared_inductive_closed_params {cf:checker_flags} {gc : GuardChecker} {Σ mdecl ind idecl} {wfΣ : wf Σ} :
  declared_inductive Σ ind mdecl idecl ->
  closed_ctx mdecl.(ind_params).
Proof.
  intros [hmdecl hidecl].
  (* upstream used [on_declared_inductive], which rests on [weaken_env_prop_typing]
     and hence on [weakening_env]; we go through [declared_minductive_closed]
     instead, which only needs [weaken_env_prop_closed]. *)
  pose proof (cl := @declared_minductive_closed cf gc Σ wfΣ mdecl (inductive_mind ind) hmdecl).
  unfold closed_inductive_decl in cl.
  now move/andP: cl => [].
Qed.


Lemma declared_inductive_closed_constructors {cf:checker_flags} {gc : GuardChecker} {Σ ind mdecl idecl} {wfΣ : wf Σ} :
  declared_inductive Σ ind mdecl idecl ->
  All (closed_constructor_body mdecl) idecl.(ind_ctors).
Proof.
  intros [hmdecl hidecl].
  eapply (declared_minductive_closed (Σ:=empty_ext Σ)) in hmdecl; auto.
  unfold closed_inductive_decl in hmdecl.
  move/andP: hmdecl => [clpars clbodies].
  eapply forallb_nth_error in clbodies; eauto.
  erewrite hidecl in clbodies. simpl in clbodies.
  unfold closed_inductive_body in clbodies.
  move/andP: clbodies => [/andP [_ cl] _].
  now eapply forallb_All in cl.
Qed.


(* [declared_minductive_closed_arities] is GONE with [arities_context]: there is
   no context of arities to be closed, since a constructor's type names its block
   instead of taking it from one.  [declared_constructor_closed_gen_type] is gone
   with it, and its content is now [declared_constructor_closed_type] below: the
   stored type is CLOSED. *)

Lemma declared_constructor_closed_type {cf:checker_flags} {gc : GuardChecker}
  {Σ mdecl idecl c cdecl u} {wfΣ : wf Σ} :
  declared_constructor Σ c mdecl idecl cdecl ->
  closed (type_of_constructor mdecl cdecl c u).
Proof.
  intros h.
  unfold declared_constructor in h.
  destruct c as [i ci]. simpl in h. destruct h as [hidecl hcdecl].
  eapply declared_inductive_closed_constructors in hidecl as h.
  (* [type_of_constructor] is a universe substitution alone: the stored type is
     CLOSED, so there is no substitution of the block's inductives to see
     through. *)
  unfold type_of_constructor. simpl.
  eapply All_nth_error in h. 2: eassumption.
  move/andP: h => [/andP [hargs hindices]] hty.
  now rw closedn_subst_instance.
Qed.

Lemma declared_constructor_closed_args {cf:checker_flags} {gc : GuardChecker}
  {Σ mdecl idecl c cdecl} {wfΣ : wf Σ} :
  declared_constructor Σ c mdecl idecl cdecl ->
  closedn_ctx #|ind_params mdecl| cdecl.(cstr_args).
Proof.
  intros h.
  unfold declared_constructor in h.
  destruct c as [i ci]. simpl in h. destruct h as [hidecl hcdecl].
  eapply declared_inductive_closed_constructors in hidecl as h.
  eapply All_nth_error in h. 2: eassumption.
  move/andP: h => [/andP [hargs hindices]] hty.
  apply hargs.
Qed.

Lemma declared_constructor_closed_indices {cf:checker_flags} {gc : GuardChecker}
  {Σ mdecl idecl c cdecl} {wfΣ : wf Σ} :
  declared_constructor Σ c mdecl idecl cdecl ->
  forallb (closedn (#|ind_params mdecl| + #|cstr_args cdecl|)) cdecl.(cstr_indices).
Proof.
  intros h.
  unfold declared_constructor in h.
  destruct c as [i ci]. simpl in h. destruct h as [hidecl hcdecl].
  eapply declared_inductive_closed_constructors in hidecl as h.
  eapply All_nth_error in h. 2: eassumption.
  now move/andP: h => [/andP [hargs hindices]] hty.
Qed.

Lemma closed_cstr_branch_context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ} {ind i mdecl idecl cdecl} :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  closedn_ctx (context_assumptions mdecl.(ind_params)) (cstr_branch_context ind mdecl cdecl).
Proof.
  intros decli.
  eapply closed_cstr_branch_context_gen; tea.
  unshelve eapply declared_minductive_closed; eauto. shelve. eapply decli.
  unshelve eapply declared_constructor_closed; tea. Unshelve. all: eauto.
Qed.

Lemma closed_cstr_branch_context_npars {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ} {ind i mdecl idecl cdecl} :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  closedn_ctx (ind_npars mdecl) (cstr_branch_context ind mdecl cdecl).
Proof.
  intros declc.
  rw (declared_minductive_ind_npars declc).
  now apply (closed_cstr_branch_context declc).
Qed.

Lemma declared_projection_closed_type {cf:checker_flags} {gc : GuardChecker}
  {Σ mdecl idecl p cdecl pdecl} {wfΣ : wf Σ} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  closedn (S (ind_npars mdecl)) pdecl.(proj_type).
Proof.
  intros decl.
  now eapply declared_projection_closed in decl.
Qed.

(** This shows preservation by reduction of closed/noccur_between predicates
  necessary to prove exchange and strengthening lemmas. *)
(** [red1_on_free_vars] and [red_on_free_vars] are DROPPED: this fork has no
    [red1_ind_all] (reduction theory removed) and [red1] is not indexed the same
    way, so the upstream proofs cannot be reconstructed here. *)

Lemma term_closedn_list_ind :
  forall (P : nat -> term -> Type),
    (forall k (n : nat), n < k -> P k (tRel n)) ->
    (forall k (i : ident), P k (tVar i)) ->
    (forall k (n : nat) (l : list term), All (P k) l -> P k (tEvar n l)) ->
    (forall k s, P k (tSort s)) ->
    (* Every annotated node puts exactly one field under its binder, so the
       depth [S k] reaches the codomain of a product, the codomain and the body
       of a lambda, the body and the body's type of a let, and the codomain an
       application records. *)
    (forall k (na : aname) (sA sB : sort) (A : term), P k A ->
        forall B : term, P (S k) B -> P k (tProd na sA sB A B)) ->
    (forall k (na : aname) (sA sB : sort) (A : term), P k A ->
        forall B : term, P (S k) B ->
        forall t : term, P (S k) t -> P k (tLambda na sA sB A B t)) ->
    (forall k (na : aname) (sB : sort) (b : term), P k b ->
        forall B : term, P k B ->
        forall t : term, P (S k) t ->
        forall T : term, P (S k) T -> P k (tLetIn na sB b B t T)) ->
    (forall k (na : aname) (sA sB : sort) (A : term), P k A ->
        forall B : term, P (S k) B ->
        forall t : term, P k t ->
        forall u : term, P k u -> P k (tApp na sA sB A B t u)) ->
    (forall k s (u : Instance.t), P  k (tConst s u)) ->
    (* A saturated node hands out one hypothesis per ARGUMENT, and the arguments
       are plain terms at the node's own depth. *)
    (forall k (i : inductive) (u : Instance.t) (args : list term),
        All (P k) args -> P k (tInd i u args)) ->
    (forall k (i : inductive) (n : nat) (u : Instance.t) (args : list term),
        All (P k) args -> P k (tConstruct i n u args)) ->
    (forall k (ci : case_info) (p : predicate term),
        tCasePredProp_k P k p ->
        forall t0 : term, P k t0 -> forall l : list (branch term),
        tCaseBrsProp_k P p k l -> P k (tCase ci p t0 l)) ->
    (* A projection's parameters are the arguments of the saturated [tInd] the
       scrutinee's type is, so they are plain terms too. *)
    (forall k (s : projection) (u : Instance.t) (pars : list term)
        (sp : sort) (t : term),
        All (P k) pars -> P k t -> P k (tProj s u pars sp t)) ->
    (forall k (m : mfixpoint) (n : nat), tFixProp (P k) (P (#|fix_context m| + k)) m -> P k (tFix m n)) ->
    (forall k (m : mfixpoint) (n : nat), tFixProp (P k) (P (#|fix_context m| + k)) m -> P k (tCoFix m n)) ->
    (forall k p, tPrimProp (P k) p -> P k (tPrim p)) ->
    (forall k s s' (A : term), P k A -> P k (tUp s s' A)) ->
    (forall k T s' (f : term), P k T -> P k f -> P k (tUpA T s' f)) ->
    (forall k ind value, P k (tNat ind value)) ->
    (forall k n p e, P k e -> P k (tStr n p e)) ->
    forall k (t : term), closedn k t -> P k t.
Proof.
  intros until t. revert k t.
  fix auxt 2.
  move auxt at top.
  intros k t.
  destruct t; intros clt;  match goal with
                 H : _ |- _ => apply H
              end; auto; simpl in clt;
            try move/andP: clt => [cl1 cl2];
            try move/andP: cl1 => [cl1 cl1'];
            try solve[apply auxt; auto];
              simpl in *.

  - now apply Nat.ltb_lt in clt.
  - revert l clt.
    fix auxl' 1.
    destruct l; constructor; [|apply auxl'].
    apply auxt. simpl in clt. now move/andP: clt  => [clt cll].
    now move/andP: clt => [clt cll].

  (* A let and an application record four terms each, so the leading conjunct
     that [cl1] is still has to be split once more: these four goals are the
     type of a let's bound term, the type it ascribes, an application's domain
     and its codomain. *)
  - move/andP: cl1 => [c1 c2]; now apply auxt.
  - move/andP: cl1 => [c1 c2]; now apply auxt.
  - move/andP: cl1 => [c1 c2]; now apply auxt.
  - move/andP: cl1 => [c1 c2]; now apply auxt.

  (* The argument list of a saturated inductive, then of a saturated
     constructor: the same walk as for [tEvar], since both are plain lists of
     terms closed at the node's own depth. *)
  - revert args clt.
    fix auxl' 1.
    destruct args; constructor; [|apply auxl'].
    apply auxt. simpl in clt. now move/andP: clt => [clt cll].
    now move/andP: clt => [clt cll].
  - revert args clt.
    fix auxl' 1.
    destruct args; constructor; [|apply auxl'].
    apply auxt. simpl in clt. now move/andP: clt => [clt cll].
    now move/andP: clt => [clt cll].

  - red. move/andP: cl1 => /= [] /andP [] /andP [] clpars clinds clctx clret.
    repeat split.
    * revert clpars. generalize (pparams p).
      fix auxl' 1.
      destruct l; [constructor|]; cbn.
      move=> /= /andP []. simpl. move=> /= clt cll.
      constructor; [|apply auxl'].
      apply auxt => //. now rw cll /=.
    * revert clinds. generalize (pindices p).
      fix auxl' 1.
      destruct l; [constructor|]; cbn.
      move=> /= /andP []. simpl. move=> /= clt cll.
      constructor; [|apply auxl'].
      apply auxt => //. now rw cll /=.
    * revert clctx.
      unfold onctx_k.
      generalize (pcontext p).
      fix auxl' 1.
      destruct l; [constructor|]. simpl.
      move=>  /andP []. simpl. move=> /= clctx /andP [] clt cll.
      destruct c as [na [b|] ty]; simpl in *;
      constructor; simpl.
      split; apply auxt; rw Nat.sub_0_r //. simpl.
      eapply Alli_shift, Alli_impl; eauto. simpl.
      intros n x. now replace (Nat.pred #|l| - n + #|pparams p|) with (#|l| - S n + #|pparams p|) by lia.
      rw Nat.sub_0_r //. split; auto. exact tt.
      eapply Alli_shift, Alli_impl; eauto. simpl.
      intros n x. now replace (Nat.pred #|l| - n + #|pparams p|) with (#|l| - S n + #|pparams p|) by lia.
    * apply auxt => //.
  - unfold tCaseBrsProp_k.
    revert brs cl2. clear cl1 cl1'.
    rw /test_branch_k.
    fix auxl' 1.
    destruct brs; constructor; [|apply auxl'].
    simpl in cl2. move/andP: cl2  => [/andP [clctx clt] cll].
    split.
    move: clctx.
    generalize (bcontext b).
    fix auxl'' 1.
    destruct l; [constructor|]. simpl.
    move=>  /andP []. simpl. move=> /= clctx /andP [] clt' cll'.
    destruct c as [na [bod|] ty]; simpl in *;
    constructor; simpl.
    split; apply auxt; rw Nat.sub_0_r //.
    eapply Alli_shift, Alli_impl; eauto. eapply auxl'' => //. simpl.
    intros n x. now replace (Nat.pred #|l| - n + #|pparams p|) with (#|l| - S n + #|pparams p|) by lia.
    repeat split. rw Nat.sub_0_r. apply auxt => //.
    eapply Alli_shift, Alli_impl; eauto. eapply auxl'' => //. simpl.
    intros n x. now replace (Nat.pred #|l| - n + #|pparams p|) with (#|l| - S n + #|pparams p|) by lia.
    eapply auxt => //.
    simpl in cl2. now move/andP: cl2 => [].

  (* A projection's parameter list, whose closedness is the first conjunct. *)
  - revert params cl1.
    fix auxl' 1.
    destruct params; constructor; [|apply auxl'].
    apply auxt. simpl in cl1. now move/andP: cl1 => [cl1 cll].
    now move/andP: cl1 => [cl1 cll].

  - red.
    rw fix_context_length.
    revert clt.
    generalize (#|mfix|).
    revert mfix.
    fix auxm 1.
    destruct mfix; intros; constructor.
    simpl in clt. move/andP: clt  => [clt cll].
    simpl in clt. move/andP: clt. intuition auto.
    move/andP: clt => [cd cmfix]. apply auxm; auto.

  - red.
    rw fix_context_length.
    revert clt.
    generalize (#|mfix|).
    revert mfix.
    fix auxm 1.
    destruct mfix; intros; constructor.
    simpl in clt. move/andP: clt  => [clt cll].
    simpl in clt. move/andP: clt. intuition auto.
    move/andP: clt => [cd cmfix]. apply auxm; auto.

  - destruct prim as [? []]; cbn in clt |- *; rtoProp; intuition eauto.
    move: H. clear -auxt. generalize (array_value a).
    fix auxl 1. destruct l; intro.
    * constructor.
    * cbn in H; move/andP: H => []; eauto.
Defined.

End AbstractPositivity.

Arguments Nat.ltb : simpl never.

#[global] Hint Extern 4 (closedn #|?Γ| ?A = true) =>
  match goal with
  | [ H : _ ;;; Γ |- A : _ |- _ ] => exact (subject_closed H)
  end : fvs.
#[global] Hint Extern 4 (closedn #|?Γ| ?A = true) =>
  match goal with
  | [ H : _ ;;; Γ |- _ : A |- _ ] => exact (type_closed H)
  end : fvs.
#[global] Hint Extern 10 => progress unfold PCUICTypingDef.typing in * : fvs.
#[global] Hint Extern 4 (closedn #|?Γ| ?A = true) =>
  match goal with
  | [ H : isType _ Γ A |- _ ] => exact (isType_closed H)
  | [ H : isTypeRel _ Γ A _ |- _ ] => exact (isTypeRel_closed H)
  end : fvs.
#[global]
Hint Rewrite is_open_term_closed is_closed_ctx_closed : fvs.
#[global] Hint Extern 4 => progress autorewrite with fvs : fvs.
#[global] Hint Extern 4 (is_open_term ?Γ ?A = true) =>
  match goal with
  | [ H : _ ;;; Γ |- A : _ |- _ ] => exact (subject_is_open_term H)
  end : fvs.
#[global] Hint Extern 4 (is_open_term ?Γ ?A = true) =>
  match goal with
  | [ H : _ ;;; Γ |- _ : A |- _ ] => exact (type_is_open_term H)
  end : fvs.
#[global] Hint Extern 4 (is_open_term ?Γ ?A = true) =>
  match goal with
  | [ H : isType _ Γ A |- _ ] => exact (isType_is_open_term H)
  end : fvs.
#[global] Hint Extern 4 (is_open_term ?Γ ?A = true) =>
  match goal with
  | [ H : isTypeRel _ Γ A _ |- _ ] => exact (isTypeRel_is_open_term H)
  end : fvs.
#[global] Hint Extern 4 (is_closed_context ?Γ = true) =>
  match goal with
  | [ H : _ ;;; Γ |- _ : _ |- _ ] => exact (typing_closed_context H)
  end : fvs.
#[global] Hint Resolve ctx_inst_closed : fvs.
