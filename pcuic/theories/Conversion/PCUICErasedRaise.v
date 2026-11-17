(* Distributed under the terms of the MIT license. *)
(** The raise of the arguments of a movable telescope, read on the erasure. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable PCUICProductChains PCUICIndCommutation PCUICIndMovable.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedBeta PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import Lia.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section ErasedRaise.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

(** ** Along the lifts of a declared type, at an instance and a substitution *)

Lemma along_typed ty : forall Γ s k u S,
  Σ ;;; Γ |- subst s k ty@[u] : tSort S ->
  ∑ S0, Σ ;;; Γ |- subst s k (up_core ty)@[u] : tSort S0.
Proof.
  induction ty; intros Γ0 s0 k0 u0 S0 h; try (exists S0; exact h).
  cbn in h |- *. destruct (inversion_tUp h) as [hA _]. exact (IHty _ _ _ _ _ hA).
Qed.

Lemma along_lower ty : forall Γ s k u S t,
  Σ ;;; Γ |- subst s k ty@[u] : tSort S ->
  Σ ;;; Γ |- t : subst s k ty@[u] -> Σ ;;; Γ |- t : subst s k (up_core ty)@[u].
Proof.
  induction ty; intros Γ0 s0 k0 u0 S0 t0 h ht; try exact ht.
  cbn in h, ht |- *. destruct (inversion_tUp h) as [hA [w l]].
  exact (IHty _ _ _ _ _ _ hA (type_Lower _ _ _ _ _ _ ht hA w l)).
Qed.

Lemma along_raise ty : forall Γ s k u S t,
  Σ ;;; Γ |- subst s k ty@[u] : tSort S ->
  Σ ;;; Γ |- t : subst s k (up_core ty)@[u] -> Σ ;;; Γ |- t : subst s k ty@[u].
Proof.
  induction ty; intros Γ0 s0 k0 u0 S0 t0 h ht; try exact ht.
  cbn in h, ht |- *. destruct (inversion_tUp h) as [hA [w l]].
  exact (type_Raise _ _ _ _ _ _ (IHty _ _ _ _ _ _ hA ht) hA w l).
Qed.

Lemma along_chain_to ty : forall Γ s k u S,
  Σ ;;; Γ |- subst s k ty@[u] : tSort S ->
  Chain Σ Γ (subst s k ty@[u]) (subst s k (up_core ty)@[u]).
Proof.
  induction ty; intros Γ0 s0 k0 u0 S0 h; try apply chain_nil.
  cbn in h |- *. destruct (inversion_tUp h) as [hA [w l]].
  exact (chain_lower hA w l (IHty _ _ _ _ _ hA)).
Qed.

Lemma along_chain_from ty : forall Γ s k u S,
  Σ ;;; Γ |- subst s k ty@[u] : tSort S ->
  Chain Σ Γ (subst s k (up_core ty)@[u]) (subst s k ty@[u]).
Proof.
  intros. apply chain_sym. eapply along_chain_to; eassumption.
Qed.

(** ** The shape of a declared type whose instance is a type *)

Section Shapes.
Context {Γ : context} {s : list term} {k : nat} {u : Instance.t} {S : sort} {ty : term}
        (h : Σ ;;; Γ |- subst s k ty@[u] : tSort S).

Lemma core_not_upA T0 s0 f : up_core ty = tUpA T0 s0 f -> False.
Proof.
  intro e. destruct (along_typed _ _ _ _ _ _ h) as [S0 h0].
  rewrite e in h0. cbn in h0. exact (upA_not_sorted wfΣ hNorm hInj h0).
Qed.

Ltac core_cases E :=
  try solve [exfalso; exact (up_core_not_up _ _ _ _ E)];
  try solve [exfalso; exact (core_not_upA _ _ _ E)].

Lemma shape_sort l : ea ty = tSort l -> up_core ty = tSort l.
Proof.
  intro e. rewrite -ea_up_core in e.
  destruct (up_core ty) eqn:E; cbn in e; try discriminate e; core_cases E. exact e.
Qed.

Lemma shape_rel j : ea ty = tRel j -> up_core ty = tRel j.
Proof.
  intro e. rewrite -ea_up_core in e.
  destruct (up_core ty) eqn:E; cbn in e; try discriminate e; core_cases E. exact e.
Qed.

Lemma shape_prod n a b j l : ea ty = tProd n a b (tRel j) (tSort l) ->
  ∑ na sA sB D C, (up_core ty = tProd na sA sB D C) × (ea D = tRel j) × (ea C = tSort l).
Proof.
  intro e. rewrite -ea_up_core in e.
  destruct (up_core ty) eqn:E; cbn in e; try discriminate e; core_cases E.
  pose proof (f_equal (fun t => match t with tProd _ _ _ D _ => D | _ => t end) e) as eD.
  pose proof (f_equal (fun t => match t with tProd _ _ _ _ C => C | _ => t end) e) as eC.
  cbn in eD, eC. do 5 eexists. split; [reflexivity|split; assumption].
Qed.

Lemma shape_atom : first_order 0 (ea ty) = true ->
  forall s' k' u', subst s' k' (up_core ty)@[u'] = up_core ty.
Proof.
  rewrite -ea_up_core.
  destruct (up_core ty) eqn:E; cbn; try discriminate; core_cases E.
  all: match goal with |- context [map ea ?l] => destruct l end; cbn; try discriminate.
  all: intros hc s' k' u'; f_equal; apply closedu_subst_instance_instance; exact hc.
Qed.

End Shapes.

(** ** The telescope invariant *)

Lemma wf_tel_head Γ d (R : context) :
  wf_local Σ (Γ ,,, List.rev (d :: R)) -> wf_local Σ (Γ ,, d ,,, List.rev R).
Proof.
  cbn [List.rev]. unfold app_context, snoc. rewrite -app_assoc. exact (fun x => x).
Qed.

Lemma wf_tel_sorted Γ na sd T (R : context) :
  wf_local Σ (Γ ,, vass na sd T ,,, List.rev R) -> ∑ S0, Σ ;;; Γ |- T : tSort S0.
Proof.
  intro h. apply All_local_env_app_inv in h as [h _].
  apply All_local_env_tip in h as [_ h].
  destruct h as [_ [s0 [h _]]]. exists s0. exact h.
Qed.

Lemma wf_tel_step Γ na sd T (R : context) y :
  wf_local Σ (Γ ,, vass na sd T ,,, List.rev R) -> Σ ;;; Γ |- y : T ->
  wf_local Σ (Γ ,,, List.rev (subst_telescope [y] 0 R)).
Proof.
  intros h hy. rewrite rev_subst_telescope.
  refine (substitution_wf_local (Γ' := [vass na sd T]) _ h).
  constructor; [constructor|]. rewrite subst_empty. exact hy.
Qed.

(** ** The raise of a telescope of arguments *)

Lemma subst_inst_prod s k u na sA sB D C :
  subst s k (tProd na sA sB D C)@[u] =
  tProd na (subst_instance_sort u sA) (subst_instance_sort u sB) (subst s k D@[u]) (subst s (S k) C@[u]).
Proof. reflexivity. Qed.

Lemma subst_inst_sort s k u l : subst s k (tSort l)@[u] = tSort (subst_instance_sort u l).
Proof. reflexivity. Qed.

Lemma raise_arg_sort u uJ sJ ty a l : up_core ty = tSort l ->
  raise_arg u uJ sJ ty a = tUp (subst_instance_sort u l) (subst_instance_sort uJ l) a.
Proof. unfold raise_arg. now intros ->. Qed.

Lemma raise_arg_rel u uJ sJ ty a j : up_core ty = tRel j -> raise_arg u uJ sJ ty a = a.
Proof. unfold raise_arg. now intros ->. Qed.

Lemma raise_arg_arity u uJ sJ ty a na sA sB D C j l :
  up_core ty = tProd na sA sB D C -> up_core D = tRel j -> up_core C = tSort l ->
  raise_arg u uJ sJ ty a =
  tUpA (tProd na (subst_instance_sort uJ sA) (Sort.super (subst_instance_sort u l))
          (subst0 sJ D@[uJ]) (tSort (subst_instance_sort u l)))
       (subst_instance_sort uJ l) a.
Proof. unfold raise_arg. intros -> -> ->. reflexivity. Qed.

Lemma raise_arg_atom u uJ sJ ty a :
  first_order 0 (ea ty) = true -> raise_arg u uJ sJ ty a = a.
Proof.
  rewrite -ea_up_core. unfold raise_arg.
  destruct (up_core ty); cbn; try discriminate; intros; reflexivity.
Qed.

Section Raise.
Context (u uJ : Instance.t).
Context (hleq : forall l : sort,
  leq_sort (global_ext_constraints Σ) (subst_instance_sort u l) (subst_instance_sort uJ l)).

(** [pre] lists the ERASED declared types of the entries walked so far. *)
Inductive raise_inv (Γ : context) : list term -> list term -> list term -> Type :=
| raise_inv_nil : raise_inv Γ [] [] []
| raise_inv_cons e x y pre s sJ :
    raise_inv Γ pre s sJ ->
    (forall l, e = tSort l ->
       (Σ ;;; Γ |- x : tSort (subst_instance_sort u l)) ×
       wf_sort Σ (subst_instance_sort uJ l) ×
       (y = tUp (subst_instance_sort u l) (subst_instance_sort uJ l) x)) ->
    raise_inv Γ (e :: pre) (x :: s) (y :: sJ).

Lemma raise_inv_nth Γ pre s sJ j lA :
  raise_inv Γ pre s sJ -> nth_error pre j = Some (tSort lA) ->
  ∑ x, (nth_error s j = Some x) ×
       (nth_error sJ j = Some (tUp (subst_instance_sort u lA) (subst_instance_sort uJ lA) x)) ×
       (Σ ;;; Γ |- x : tSort (subst_instance_sort u lA)) ×
       wf_sort Σ (subst_instance_sort uJ lA).
Proof.
  intro h. induction h as [|ty x y pre s sJ h ih p] in j |- *; destruct j; cbn; try discriminate.
  - intro e. injection e as ->. destruct (p _ eq_refl) as [tx [w ->]].
    exists x. repeat split; assumption.
  - apply ih.
Qed.

Lemma movable_ctx_inst Γ (tel : context) :
  forall pre s sJ args,
    movable_tel pre tel = true ->
    wf_local Σ (Γ ,,, List.rev (subst_telescope sJ 0 (subst_instance uJ tel))) ->
    raise_inv Γ pre s sJ ->
    ctx_inst (typing Σ) Γ args (subst_telescope s 0 (subst_instance u tel)) ->
    ctx_inst (typing Σ) Γ (raise_args_from u uJ sJ tel args)
      (subst_telescope sJ 0 (subst_instance uJ tel)).
Proof.
  induction tel as [|d tel0 ih]; intros pre s sJ args hm hwf hs hc.
  - cbn in hc |- *. depelim hc. constructor.
  - cbn [movable_tel] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd, hm; [discriminate|].
    rewrite subst_instance_cons subst_telescope_cons in hc.
    rewrite subst_instance_cons subst_telescope_cons in hwf.
    rewrite subst_instance_cons subst_telescope_cons.
    destruct args as [|i args]; [cbn in hc; depelim hc|].
    cbn in hc |- *. depelim hc.
    match goal with h : _ ;;; _ |- i : _ |- _ =>
      assert (hi : Σ ;;; Γ |- i : subst s 0 ty@[u]) by exact h; clear h end.
    rewrite -(subst_app_telescope [i] s 0) in hc.
    apply wf_tel_head in hwf.
    destruct (wf_tel_sorted Γ _ _ (subst sJ 0 ty@[uJ]) _ hwf) as [SJ hTJ].
    destruct (annotated_typing_boundary hi) as [Su hTu].
    assert (fin : forall y, raise_arg u uJ sJ ty i = y ->
              Σ ;;; Γ |- y : subst sJ 0 ty@[uJ] ->
              raise_inv Γ (ea ty :: pre) (i :: s) (y :: sJ) ->
              ctx_inst (typing Σ) Γ
                (raise_arg u uJ sJ ty i ::
                 raise_args_from u uJ (raise_arg u uJ sJ ty i :: sJ) tel0 args)
                (vass na (subst_instance_sort uJ sd) (subst sJ 0 ty@[uJ]) ::
                 subst_telescope sJ 1 (subst_instance uJ tel0))).
    { intros y ey hy hs'. rewrite ey.
      pose proof (wf_tel_step _ _ _ _ _ y hwf hy) as hwf'.
      rewrite -(subst_app_telescope [y] sJ 0) in hwf'.
      pose proof (ih _ (i :: s) (y :: sJ) _ hm hwf' hs' hc) as hJ.
      constructor; [exact hy|]. now rewrite -(subst_app_telescope [y] sJ 0). }
    destruct (entry_movable_inv _ _ hd)
      as [[[[l e]|[j [lA [e hj]]]]|[n [a [b [j [l [lA [e hj]]]]]]]]|[hfo hns]].
    + (* a sort *)
      pose proof (shape_sort hTu l e) as ec.
      pose proof (along_lower ty _ _ _ _ _ _ hTu hi) as hi0.
      rewrite ec subst_inst_sort in hi0.
      destruct (along_typed ty _ _ _ _ _ hTJ) as [S0 h0].
      rewrite ec subst_inst_sort in h0.
      pose proof (sort_typing_wf_sort _ _ _ h0) as wl.
      apply (fin (tUp (subst_instance_sort u l) (subst_instance_sort uJ l) i)).
      * exact (raise_arg_sort _ _ _ _ _ _ ec).
      * apply (along_raise ty _ _ _ _ _ _ hTJ). rewrite ec subst_inst_sort.
        eapply type_Up; [exact hi0|exact wl|apply hleq].
      * constructor; [exact hs|]. intros l0 e0. rewrite e in e0. injection e0 as <-.
        split; [exact hi0|split; [exact wl|reflexivity]].
    + (* an earlier variable *)
      pose proof (shape_rel hTu j e) as ec.
      destruct (raise_inv_nth _ _ _ _ _ _ hs hj) as [x [hx [hy [tx wA]]]].
      pose proof (along_lower ty _ _ _ _ _ _ hTu hi) as hi0.
      rewrite ec in hi0. change (Σ ;;; Γ |- i : subst0 s (tRel j)) in hi0.
      rewrite (subst0_rel_nth _ _ _ hx) in hi0.
      apply (fin i).
      * exact (raise_arg_rel _ _ _ _ _ _ ec).
      * apply (along_raise ty _ _ _ _ _ _ hTJ). rewrite ec.
        change (Σ ;;; Γ |- i : subst0 sJ (tRel j)).
        rewrite (subst0_rel_nth _ _ _ hy).
        exact (type_Raise _ _ _ _ _ _ hi0 tx wA (hleq lA)).
      * constructor; [exact hs|]. intros l0 e0. rewrite e in e0. discriminate e0.
    + (* an arity over an earlier sort entry *)
      destruct (shape_prod hTu _ _ _ _ _ e) as [na0 [sA [sB [D [C [ec [eD eC]]]]]]].
      destruct (raise_inv_nth _ _ _ _ _ _ hs hj) as [x [hx [hy [tx wA]]]].
      pose proof (along_lower ty _ _ _ _ _ _ hTu hi) as hi0.
      rewrite ec subst_inst_prod in hi0.
      destruct (along_typed ty _ _ _ _ _ hTu) as [Pu hPu].
      rewrite ec subst_inst_prod in hPu.
      destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjDu hCu].
      destruct (along_typed ty _ _ _ _ _ hTJ) as [PJ hPJ].
      rewrite ec subst_inst_prod in hPJ.
      destruct (PCUICAlphaAdmissible.inversion_tProd hPJ) as [hjDJ hCJ].
      pose proof (shape_rel (vass_s_sorted hjDu) j eD) as cD.
      pose proof (shape_sort hCu l eC) as cC.
      set (lu := subst_instance_sort u l) in *.
      set (lJ := subst_instance_sort uJ l) in *.
      pose proof (vass_s_wf hjDu) as wfu.
      pose proof (vass_s_wf hjDJ) as wfJ.
      destruct (along_typed C _ _ _ _ _ hCu) as [Qu hQu].
      rewrite cC subst_inst_sort in hQu.
      pose proof (sort_typing_wf_sort _ _ _ hQu) as wlu.
      destruct (along_typed C _ _ _ _ _ hCJ) as [QJ hQJ].
      rewrite cC subst_inst_sort in hQJ.
      pose proof (sort_typing_wf_sort _ _ _ hQJ) as wlJ.
      pose proof (along_chain_to C _ _ _ _ _ hCu) as chCu.
      rewrite cC subst_inst_sort in chCu.
      pose proof (prod_cod_chain_of wfΣ hNorm hInj hjDu chCu _ _ hCu (type_Sort Σ _ lu wfu wlu)) as ch1.
      assert (c1 : Chain Σ Γ (subst s 0 D@[u]) x).
      { pose proof (along_chain_to D _ _ _ _ _ (vass_s_sorted hjDu)) as c.
        rewrite cD in c. change (subst s 0 (tRel j)@[u]) with (subst0 s (tRel j)) in c.
        rewrite (subst0_rel_nth _ _ _ hx) in c. exact c. }
      assert (c2 : Chain Σ Γ (tUp (subst_instance_sort u lA) (subst_instance_sort uJ lA) x)
                     (subst sJ 0 D@[uJ])).
      { pose proof (along_chain_from D _ _ _ _ _ (vass_s_sorted hjDJ)) as c.
        rewrite cD in c. change (subst sJ 0 (tRel j)@[uJ]) with (subst0 sJ (tRel j)) in c.
        rewrite (subst0_rel_nth _ _ _ hy) in c. exact c. }
      pose proof (chain_trans c1 (chain_raise tx wA (hleq lA) c2)) as chD.
      pose proof (prod_dom_chain_of wfΣ hNorm hInj wlu chD _ _ hjDu (vass_s_sorted hjDJ)) as ch2.
      pose proof (chain_retype wfΣ (chain_trans ch1 ch2) hi0) as hi1.
      pose proof (type_Prod Σ Γ na0 _ _ _ _ hjDJ (type_Sort Σ _ lu wfJ wlu)) as hT1.
      set (y := tUpA (tProd na0 (subst_instance_sort uJ sA) (Sort.super lu)
                        (subst0 sJ D@[uJ]) (tSort lu)) lJ i).
      assert (hy' : Σ ;;; Γ |- y : tProd na0 (subst_instance_sort uJ sA) (Sort.super lJ)
                                     (subst0 sJ D@[uJ]) (tSort lJ)).
      { refine (type_UpA Σ Γ na0 _ (Sort.super lu) _ (tSort lu) lu lJ _ _ i
          hi1 hT1 eq_refl _ wlJ (hleq l) _).
        - cbn. now rewrite is_propositional_super.
        - cbn. exact (type_Prod Σ Γ na0 _ _ _ _ hjDJ (type_Sort Σ _ lJ wfJ wlJ)). }
      pose proof (along_chain_from C _ _ _ _ _ hCJ) as chCJ.
      rewrite cC subst_inst_sort in chCJ.
      pose proof (prod_cod_chain_of wfΣ hNorm hInj hjDJ chCJ _ _ (type_Sort Σ _ lJ wfJ wlJ) hCJ) as ch3.
      apply (fin y).
      * exact (raise_arg_arity _ _ _ _ _ _ _ _ _ _ _ _ ec cD cC).
      * apply (along_raise ty _ _ _ _ _ _ hTJ). rewrite ec subst_inst_prod.
        exact (chain_retype wfΣ ch3 hy').
      * constructor; [exact hs|]. intros l0 e0. rewrite e in e0. discriminate e0.
    + (* an argument free closed node *)
      pose proof (shape_atom hTu hfo) as eat.
      pose proof (along_lower ty _ _ _ _ _ _ hTu hi) as hi0.
      rewrite eat in hi0.
      apply (fin i).
      * exact (raise_arg_atom _ _ _ _ _ hfo).
      * apply (along_raise ty _ _ _ _ _ _ hTJ). rewrite eat. exact hi0.
      * constructor; [exact hs|]. intros l0 e0. destruct (hns _ e0).
Qed.

End Raise.

(** ** The arguments of a node of a movable block, raised to an upper instance *)

Lemma raise_args_ind_to Γ i u uJ args mdecl idecl :
  let tel := List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)) in
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  ind_movable i mdecl idecl = true ->
  (forall l : sort, leq_sort Σ l@[u] l@[uJ]) ->
  consistent_instance_ext Σ mdecl.(ind_universes) uJ ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ (raise_args u uJ tel args) (List.rev (ind_telescope mdecl idecl uJ)).
Proof.
  intros tel wfΓ hd hm hleq huJ ha.
  pose proof (conv_boundary_ind_telescope wfΓ hd huJ).1 as hwf.
  unfold ind_telescope in *.
  rewrite rev_subst_instance in ha. rewrite rev_subst_instance.
  rewrite -(List.rev_involutive (ind_params mdecl ,,, ind_indices idecl)@[uJ]) in hwf.
  rewrite rev_subst_instance in hwf.
  rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ha.
  rewrite -(subst_telescope_empty 0 (subst_instance uJ _)).
  rewrite -(subst_telescope_empty 0 (subst_instance uJ _)) in hwf.
  exact (movable_ctx_inst u uJ hleq Γ tel [] [] [] args (ind_movable_tel _ _ _ hm) hwf
    (raise_inv_nil u uJ Γ) ha).
Qed.

Lemma raise_args_ind Γ i u u' args mdecl idecl :
  let tel := List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)) in
  let uJ := join_instance u u' in
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  ind_movable i mdecl idecl = true ->
  #|u| = #|u'| ->
  consistent_instance_ext Σ mdecl.(ind_universes) uJ ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ (raise_args u uJ tel args) (List.rev (ind_telescope mdecl idecl uJ)).
Proof.
  intros tel uJ wfΓ hd hm hlen huJ ha.
  exact (raise_args_ind_to Γ i u uJ args mdecl idecl wfΓ hd hm
    (fun l => leq_sort_join_l _ l u u' hlen) huJ ha).
Qed.

(** Two nodes of a cumulative block with a movable telescope, whose arguments
    raised to the join of their instances are convertible there, are equal
    under a lift to any sort above both (TO_REVIEW notes 124 and 126).  This
    is the soundness of the comparison of their normal forms. *)
Lemma conv_Ind_irr_upper Γ i u u' args args' mdecl idecl v U :
  let tel := List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)) in
  let uJ := join_instance u u' in
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  mdecl.(ind_variance) = Some v ->
  ind_movable i mdecl idecl = true ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ
    (raise_args u uJ tel args) (raise_args u' uJ tel args')
    (List.rev (ind_telescope mdecl idecl uJ)) ->
  wf_sort Σ U ->
  leq_sort Σ idecl.(ind_sort)@[u] U ->
  leq_sort Σ idecl.(ind_sort)@[u'] U ->
  convSpec0 typing Σ Γ (tUp idecl.(ind_sort)@[u] U (tInd i u args))
      (tUp idecl.(ind_sort)@[u'] U (tInd i u' args')) (tSort U).
Proof.
  intros tel uJ wfΓ hd hv hm hu hu' hc ha ha' hconv wU lU lU'.
  pose proof (cmp_variance_length _ _ _ _ hc) as hlen.
  assert (huJ : consistent_instance_ext Σ mdecl.(ind_universes) uJ)
    by now apply consistent_instance_ext_join.
  pose proof (raise_args_ind_to Γ i u uJ args mdecl idecl wfΓ hd hm
    (fun l => leq_sort_join_l _ l u u' hlen) huJ ha) as haJ.
  pose proof (raise_args_ind_to Γ i u' uJ args' mdecl idecl wfΓ hd hm
    (fun l => leq_sort_join_r _ l u u' hlen) huJ ha') as haJ'.
  fold tel in haJ, haJ'.
  pose proof (conv_boundary_ind_telescope wfΓ hd huJ).2 as wJ.
  pose proof (conv_boundary_ind_telescope wfΓ hd hu).2 as wu.
  pose proof (conv_boundary_ind_telescope wfΓ hd hu').2 as wu'.
  set (sJ := idecl.(ind_sort)@[uJ]) in *.
  assert (lJ : leq_sort Σ sJ U)
    by exact (leq_sort_join_lub _ _ u u' U hlen lU lU').
  assert (hty : Σ ;;; Γ |- tInd i u args : tSort idecl.(ind_sort)@[u])
    by (eapply type_Ind; [exact wfΓ|..]; tea).
  assert (hty' : Σ ;;; Γ |- tInd i u' args' : tSort idecl.(ind_sort)@[u'])
    by (eapply type_Ind; [exact wfΓ|..]; tea).
  assert (htyJ : Σ ;;; Γ |- tInd i uJ (raise_args u uJ tel args) : tSort sJ)
    by (eapply type_Ind; [exact wfΓ|..]; tea).
  pose proof (typing_closed_context htyJ) as hcl.
  assert (hlenA : #|args| = #|tel|).
  { rewrite (ctx_inst_length_args _ _ _ ha) context_assumptions_rev.
    unfold ind_telescope. rewrite context_assumptions_subst_instance.
    rewrite -(context_assumptions_rev (ind_params mdecl ,,, ind_indices idecl)).
    exact (movable_tel_assumptions _ _ (ind_movable_tel _ _ _ hm)). }
  assert (hlenA' : #|args'| = #|tel|).
  { rewrite (ctx_inst_length_args _ _ _ ha') context_assumptions_rev.
    unfold ind_telescope. rewrite context_assumptions_subst_instance.
    rewrite -(context_assumptions_rev (ind_params mdecl ,,, ind_indices idecl)).
    exact (movable_tel_assumptions _ _ (ind_movable_tel _ _ _ hm)). }
  assert (c1 : convSpec0 typing Σ Γ (tUp idecl.(ind_sort)@[u] sJ (tInd i u args))
      (tInd i uJ (raise_args u uJ tel args)) (tSort sJ)).
  { exact (conv_up_Ind _ _ _ _ _ _ _ _ _ _ _ _ wfΓ hd hv hm hu huJ
             (cmp_variance_join_l _ _ _ _ hc) ha haJ
             (raise_args_up_shape u uJ tel args hlenA) wJ
             (leq_sort_join_l _ _ _ _ hlen) ltac:(reflexivity)). }
  assert (c3 : convSpec0 typing Σ Γ (tUp idecl.(ind_sort)@[u'] sJ (tInd i u' args'))
      (tInd i uJ (raise_args u' uJ tel args')) (tSort sJ)).
  { exact (conv_up_Ind _ _ _ _ _ _ _ _ _ _ _ _ wfΓ hd hv hm hu' huJ
             (cmp_variance_join_r _ _ _ _ hc) ha' haJ'
             (raise_args_up_shape u' uJ tel args' hlenA') wJ
             (leq_sort_join_r _ _ _ _ hlen) ltac:(reflexivity)). }
  assert (c2 : convSpec0 typing Σ Γ (tInd i uJ (raise_args u uJ tel args))
      (tInd i uJ (raise_args u' uJ tel args')) (tSort sJ)).
  { eapply conv_Ind; tea. reflexivity. }
  assert (c : convSpec0 typing Σ Γ (tUp idecl.(ind_sort)@[u] sJ (tInd i u args))
      (tUp idecl.(ind_sort)@[u'] sJ (tInd i u' args')) (tSort sJ)).
  { eapply conv_Trans; [exact hcl|exact c1|].
    eapply conv_Trans; [exact hcl|exact c2|]. apply conv_Sym. exact c3. }
  eapply conv_Trans; [exact hcl| |].
  - apply conv_Sym.
    exact (conv_up_up _ _ _ _ _ _ _ hty wJ wU (leq_sort_join_l _ _ _ _ hlen) lJ).
  - eapply conv_Trans; [exact hcl| |].
    + exact (conv_Up typing Σ Γ _ _ sJ U sJ U wJ wU wJ wU ltac:(reflexivity)
        ltac:(reflexivity) lJ lJ c).
    + exact (conv_up_up _ _ _ _ _ _ _ hty' wJ wU (leq_sort_join_r _ _ _ _ hlen) lJ).
Qed.

End ErasedRaise.
End AbstractPositivity.
