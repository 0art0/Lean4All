(* Distributed under the terms of the MIT license. *)
(** Retyping the fields of a constructor of a cumulative block.

    Two nodes of a movable cumulative block have arguments related entry by
    entry ([args_chain], TO_REVIEW note 128): a parameter that is a type is
    related by a [Chain] only.  A constructor built at one node is read at
    the other one ([conv_Construct_irr], TO_REVIEW note 129), which asks for
    the walk of its fields along the telescope of the other node.  That walk
    is proved here for the field types of a grammar ([field_ok]): a
    parameter that is a type, the block's own type at its parameters, and
    a type that mentions neither a parameter nor a universe of the block. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosed PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICIndCommutation PCUICIndMovable
  PCUICChainCollapse PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICContextSubst PCUICCtxInst PCUICCaseInstantiation PCUICSigmaCalculus.
From Stdlib Require Import ssreflect ssrbool.

Import TypingCertificates.

Set Default Goal Selector "!".

Lemma firstn_S_nth {A} (l : list A) n x :
  nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof.
  induction l as [|a l ih] in n |- *; destruct n; cbn; try discriminate.
  - intros [= ->]. reflexivity.
  - intro h. now rewrite (ih _ h).
Qed.

Lemma is_rels_subst k n : forall args fs ps,
  is_rels k n args = true -> #|fs| = k -> n <= #|ps| ->
  map (subst0 (fs ++ ps)) args = List.rev (firstn n ps).
Proof.
  induction n as [|n ih]; intros [|a args] fs ps h hk hn; cbn in h; try discriminate.
  - reflexivity.
  - destruct a; try discriminate.
  - destruct a; try discriminate.
    apply andb_true_iff in h as [hj h]. apply Nat.eqb_eq in hj. subst n0.
    destruct (nth_error ps n) as [x|] eqn:ex;
      [|apply nth_error_None in ex; lia].
    cbn [map]. rewrite (ih _ fs ps h hk ltac:(lia)).
    rewrite (subst0_rel_nth (fs ++ ps) (k + n) x).
    { rewrite nth_error_app_ge; [lia|].
      replace (k + n - #|fs|) with n by lia. exact ex. }
    rewrite (firstn_S_nth _ _ _ ex) rev_app_distr. reflexivity.
Qed.

Lemma is_rels_instance u k n : forall args,
  is_rels k n args = true -> map (subst_instance u) args = args.
Proof.
  induction n as [|n ih]; intros [|a args] h; cbn in h; try discriminate.
  - reflexivity.
  - destruct a; discriminate.
  - destruct a; try discriminate.
    apply andb_true_iff in h as [_ h]. cbn [map]. now rewrite (ih _ h).
Qed.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section FieldRetyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** The chain of a parameter that is a type, read off the agreement of the
    arguments. *)
Lemma args_chain_sort_nth {Γ u u'} : forall tel s s' args args' m d l,
  args_chain Σ Γ u u' s s' tel args args' ->
  nth_error tel m = Some d -> d.(decl_type) = tSort l ->
  Chain Σ Γ (nth m args (tRel 0)) (nth m args' (tRel 0)).
Proof.
  intros tel s s' args args' m d l h. induction h in m |- *; intros hm hd.
  - destruct m; discriminate hm.
  - destruct m as [|m]; cbn in hm.
    + noconf hm. rewrite hd in e. exact e.
    + cbn [nth]. exact (IHh m hm hd).
Qed.

(** The chain of a parameter that is an arity, applied to an argument, read
    off the agreement of the arguments. *)
Lemma args_chain_arity_nth {Γ u u'} : forall tel s s' args args' m d na sA sB j l,
  args_chain Σ Γ u u' s s' tel args args' ->
  nth_error tel m = Some d -> d.(decl_type) = tProd na sA sB (tRel j) (tSort l) ->
  forall x, typing Σ Γ x (nth j (List.rev (firstn m args) ++ s) (tRel 0)) ->
  Chain Σ Γ
    (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
       (nth j (List.rev (firstn m args) ++ s) (tRel 0))
       (tSort (subst_instance_sort u l)) (nth m args (tRel 0)) x)
    (tApp na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
       (nth j (List.rev (firstn m args') ++ s') (tRel 0))
       (tSort (subst_instance_sort u' l)) (nth m args' (tRel 0)) x).
Proof.
  intros tel s s' args args' m d na sA sB j l h. induction h in m |- *; intros hm hd x tx.
  - destruct m; discriminate hm.
  - destruct m as [|m]; cbn in hm.
    + noconf hm. rewrite hd in e. cbn in tx |- *. exact (e x tx).
    + cbn [firstn nth List.rev] in tx |- *. rewrite -!app_assoc in tx |- *.
      exact (IHh m hm hd x tx).
Qed.

Lemma rev_firstn_nth (pars idx : list term) n m j : #|pars| = n -> m + 1 + j < n ->
  nth j (List.rev (firstn (n - S m) (pars ++ idx)) ++ []) (tRel 0)
  = nth (m + 1 + j) (List.rev pars) (tRel 0).
Proof.
  intros hl hlt. rewrite app_nil_r firstn_app.
  replace (n - S m - #|pars|) with 0 by lia. rewrite firstn_O app_nil_r.
  rewrite -{2}(firstn_skipn (n - S m) pars) rev_app_distr.
  rewrite app_nth2; rewrite List.length_rev length_skipn; [lia|].
  f_equal. lia.
Qed.

(** The walk of the fields, moved from the parameters [ps] at [u] to the
    parameters [ps'] at [u'], both given the most recent first. *)
Lemma fields_retype {Γ own i mdecl u u'} {ps ps' : list term} :
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| ->
  (forall m d l, nth_error mdecl.(ind_params) m = Some d -> d.(decl_type) = tSort l ->
     Chain Σ Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  (forall m d na sA sB j l, nth_error mdecl.(ind_params) m = Some d ->
     d.(decl_type) = tProd na sA sB (tRel j) (tSort l) -> m + 1 + j < #|mdecl.(ind_params)| ->
     forall x, typing Σ Γ x (nth (m + 1 + j) ps (tRel 0)) ->
     Chain Σ Γ
       (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
          (nth (m + 1 + j) ps (tRel 0))
          (tSort (subst_instance_sort u l)) (nth m ps (tRel 0)) x)
       (tApp na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
          (nth (m + 1 + j) ps' (tRel 0))
          (tSort (subst_instance_sort u' l)) (nth m ps' (tRel 0)) x)) ->
  (own = true -> Chain Σ Γ (tInd i u (List.rev ps)) (tInd i u' (List.rev ps'))) ->
  forall ftel fs fields,
  fields_ok own i mdecl #|fs| ftel = true ->
  ctx_inst (typing Σ) Γ fields (subst_telescope (fs ++ ps) 0 (subst_instance u ftel)) ->
  ctx_inst (typing Σ) Γ fields (subst_telescope (fs ++ ps') 0 (subst_instance u' ftel)).
Proof.
  intros cu cu' hl hl' hsort harity hown.
  induction ftel as [|d ftel ih]; intros fs fields hok hc.
  - cbn in hc. depelim hc. constructor.
  - destruct d as [na [b|] ty sd]; cbn in hok; [discriminate|].
    apply andb_true_iff in hok as [hd hok].
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hc. cbn in hc.
    depelim hc.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons. cbn.
    rewrite -(subst_app_telescope [_] (fs ++ ps) 0) in hc.
    constructor.
    2:{ rewrite -(subst_app_telescope [_] (fs ++ ps') 0).
        exact (ih (i0 :: fs) inst hok hc). }
    match goal with H : typing _ _ i0 _ |- _ => rename H into ht end.
    change (typing Σ Γ i0 (subst0 (fs ++ ps) ty@[u])) in ht.
    change (typing Σ Γ i0 (subst0 (fs ++ ps') ty@[u'])).
    unfold field_ok in hd.
    destruct (closedn #|fs| ty && closedu 0 ty) eqn:hcl; cbn [orb] in hd.
    + apply andb_true_iff in hcl as [hcn hcu].
      rewrite (closedu_subst_instance _ _ hcu).
      rewrite (closedu_subst_instance _ _ hcu) in ht.
      rewrite (subst_app_simpl fs ps' 0 ty) (subst_closedn ps' _ ty hcn).
      rewrite (subst_app_simpl fs ps 0 ty) (subst_closedn ps _ ty hcn) in ht.
      exact ht.
    + destruct (arity_field_ok mdecl #|fs| ty) eqn:har; cbn [orb] in hd.
      { clear hd hcl. unfold arity_field_ok in har.
        destruct ty; try discriminate har.
        repeat match type of har with context [match ?t with _ => _ end] =>
          is_var t; destruct t; try discriminate har end.
        match type of har with context [closedn _ ?X] => rename X into x0 end.
        match type of har with context [Nat.leb _ ?J] => rename J into jP end.
        apply andb_true_iff in har as [har hpd]. apply andb_true_iff in har as [hx hle].
        apply andb_true_iff in hx as [hcn hcu]. apply Nat.leb_le in hle.
        destruct (nth_error (ind_params mdecl) (jP - #|fs|)) as [dP|] eqn:ed; [|discriminate].
        destruct (decl_type dP) eqn:edt; try discriminate hpd.
        repeat match type of hpd with context [match ?t with _ => _ end] =>
          is_var t; destruct t; try discriminate hpd end.
        apply andb_true_iff in hpd as [hpd hlt]. apply Nat.ltb_lt in hlt.
        match type of hlt with _ + 1 + ?J < _ => rename J into j end.
        apply andb_true_iff in hpd as [hpd hjA]. apply Nat.eqb_eq in hjA.
        apply andb_true_iff in hpd as [hpd el]. apply andb_true_iff in hpd as [hpd esB].
        apply andb_true_iff in hpd as [ena esA].
        apply eqb_eq in ena. apply eqb_eq in esA. apply eqb_eq in esB. apply eqb_eq in el.
        subst.
        pose proof (nth_error_Some_length ed) as hltP.
        change (typing Σ Γ i0 (tApp na1 (subst_instance_sort u' sA0)
          (subst_instance_sort u' sB0) (subst0 (fs ++ ps') (tRel (#|fs| + (jP - #|fs| + 1 + j))))
          (tSort (subst_instance_sort u' u1)) (subst0 (fs ++ ps') (tRel jP))
          (subst0 (fs ++ ps') (subst_instance u' x0)))).
        change (typing Σ Γ i0 (tApp na1 (subst_instance_sort u sA0)
          (subst_instance_sort u sB0) (subst0 (fs ++ ps) (tRel (#|fs| + (jP - #|fs| + 1 + j))))
          (tSort (subst_instance_sort u u1)) (subst0 (fs ++ ps) (tRel jP))
          (subst0 (fs ++ ps) (subst_instance u x0)))) in ht.
        rewrite (closedu_subst_instance _ _ hcu).
        rewrite (closedu_subst_instance _ _ hcu) in ht.
        rewrite (subst_app_simpl fs ps' 0 x0) (subst_closedn ps' _ x0 hcn).
        rewrite (subst_app_simpl fs ps 0 x0) (subst_closedn ps _ x0 hcn) in ht.
        rewrite (subst0_rel_nth (fs ++ ps') jP (nth (jP - #|fs|) ps' (tRel 0))).
        { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
        rewrite (subst0_rel_nth (fs ++ ps) jP (nth (jP - #|fs|) ps (tRel 0))) in ht.
        { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
        set (jA := #|fs| + (jP - #|fs| + 1 + j)) in *.
        rewrite (subst0_rel_nth (fs ++ ps') jA (nth (jP - #|fs| + 1 + j) ps' (tRel 0))).
        { rewrite nth_error_app_ge; [subst jA; lia|].
          replace (jA - #|fs|) with (jP - #|fs| + 1 + j) by (subst jA; lia).
          apply nth_error_nth'. lia. }
        rewrite (subst0_rel_nth (fs ++ ps) jA (nth (jP - #|fs| + 1 + j) ps (tRel 0))) in ht.
        { rewrite nth_error_app_ge; [subst jA; lia|].
          replace (jA - #|fs|) with (jP - #|fs| + 1 + j) by (subst jA; lia).
          apply nth_error_nth'. lia. }
        destruct (annotated_typing_boundary ht) as [s0 hT].
        destruct (inversion_App_parts hT) as [_ [_ [_ tx]]].
        exact (chain_retype wfΣ (harity _ _ _ _ _ _ _ ed edt hlt _ tx) ht). }
      destruct ty; try (apply andb_true_iff in hd as [ho hd]; cbn in hd; discriminate hd).
      * apply andb_true_iff in hd as [hle hd]. apply Nat.leb_le in hle.
        destruct (nth_error (ind_params mdecl) (n - #|fs|)) as [d|] eqn:ed; [|discriminate].
        destruct (decl_type d) eqn:edt; try discriminate.
        pose proof (hsort _ _ _ ed edt) as ch.
        pose proof (nth_error_Some_length ed) as hlt.
        change ((tRel n)@[u']) with (tRel n).
        change ((tRel n)@[u]) with (tRel n) in ht.
        rewrite (subst0_rel_nth (fs ++ ps') n (nth (n - #|fs|) ps' (tRel 0))).
        { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
        rewrite (subst0_rel_nth (fs ++ ps) n (nth (n - #|fs|) ps (tRel 0))) in ht.
        { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
        exact (chain_retype wfΣ ch ht).
      * apply andb_true_iff in hd as [ho hd]. cbn in hd.
        apply andb_true_iff in hd as [hd hr]. apply andb_true_iff in hd as [hj hu].
        apply eqb_eq in hj. apply eqb_eq in hu. subst ind ui.
        set (X := Instance.of_level_instance (abstract_instance (ind_universes mdecl))) in *.
        change (typing Σ Γ i0 (tInd i (subst_instance u' X)
          (map (subst0 (fs ++ ps')) (map (subst_instance u') args)))).
        change (typing Σ Γ i0 (tInd i (subst_instance u X)
          (map (subst0 (fs ++ ps)) (map (subst_instance u) args)))) in ht.
        rewrite (is_rels_instance u' _ _ _ hr).
        rewrite (is_rels_instance u _ _ _ hr) in ht.
        rewrite (is_rels_subst _ _ _ fs ps' hr eq_refl ltac:(lia)).
        rewrite (is_rels_subst _ _ _ fs ps hr eq_refl ltac:(lia)) in ht.
        rewrite -hl' firstn_all. rewrite -hl firstn_all in ht.
        unfold X. rewrite (subst_instance_id_mdecl Σ u' mdecl cu').
        unfold X in ht. rewrite (subst_instance_id_mdecl Σ u mdecl cu) in ht.
        exact (chain_retype wfΣ (hown ho) ht).
Qed.

(** The substitution a walk over a telescope with no let produces. *)
Lemma make_context_subst_no_let : forall (Δ : context) args s0 s,
  context_assumptions Δ = #|Δ| ->
  make_context_subst Δ args s0 = Some s -> s = List.rev args ++ s0.
Proof.
  induction Δ as [|[na [b|] ty sd] Δ ih]; intros args s0 s hl; cbn.
  - destruct args; [|discriminate]. intro h. injection h as <-. reflexivity.
  - cbn in hl. pose proof (context_assumptions_length_bound Δ). lia.
  - cbn in hl. destruct args as [|a args]; [discriminate|]. intro h.
    rewrite (ih _ _ _ ltac:(lia) h). cbn. rewrite -app_assoc. reflexivity.
Qed.

(** The walk over the parameters and fields of a constructor, read at
    another node of the block. *)
Lemma ctor_walk_retype {Γ own i mdecl cdecl u u'} {pars pars' fields : list term} :
  context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)| ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|pars| = #|mdecl.(ind_params)| -> #|pars'| = #|mdecl.(ind_params)| ->
  (forall m d l, nth_error mdecl.(ind_params) m = Some d -> d.(decl_type) = tSort l ->
     Chain Σ Γ (nth m (List.rev pars) (tRel 0)) (nth m (List.rev pars') (tRel 0))) ->
  (forall m d na sA sB j l, nth_error mdecl.(ind_params) m = Some d ->
     d.(decl_type) = tProd na sA sB (tRel j) (tSort l) -> m + 1 + j < #|mdecl.(ind_params)| ->
     forall x, typing Σ Γ x (nth (m + 1 + j) (List.rev pars) (tRel 0)) ->
     Chain Σ Γ
       (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
          (nth (m + 1 + j) (List.rev pars) (tRel 0))
          (tSort (subst_instance_sort u l)) (nth m (List.rev pars) (tRel 0)) x)
       (tApp na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
          (nth (m + 1 + j) (List.rev pars') (tRel 0))
          (tSort (subst_instance_sort u' l)) (nth m (List.rev pars') (tRel 0)) x)) ->
  (own = true -> Chain Σ Γ (tInd i u pars) (tInd i u' pars')) ->
  fields_ok own i mdecl 0 (List.rev cdecl.(cstr_args)) = true ->
  ctx_inst (typing Σ) Γ pars' (List.rev (subst_instance u' mdecl.(ind_params))) ->
  ctx_inst (typing Σ) Γ (pars ++ fields) (List.rev (cstr_telescope i mdecl cdecl u)) ->
  ctx_inst (typing Σ) Γ (pars' ++ fields) (List.rev (cstr_telescope i mdecl cdecl u')).
Proof.
  intros hnl cu cu' hl hl' hsort harity hown hok hp hc.
  unfold cstr_telescope, app_context in hc |- *.
  rewrite rev_app_distr in hc. rewrite rev_app_distr.
  assert (ha : context_assumptions (List.rev (subst_instance u mdecl.(ind_params))) = #|pars|).
  { rewrite context_assumptions_rev context_assumptions_subst_instance hnl hl. reflexivity. }
  destruct (ctx_inst_app_split ha hc) as [s [hs hf]].
  apply make_context_subst_no_let in hs.
  2:{ rewrite context_assumptions_rev context_assumptions_subst_instance hnl. now len. }
  rewrite app_nil_r in hs. subst s.
  rewrite rev_subst_instance in hf.
  pose proof (fields_retype (own := own) (i := i) (ps := List.rev pars)
    (ps' := List.rev pars') cu cu'
    ltac:(len; exact hl) ltac:(len; exact hl') hsort harity
    ltac:(rewrite !rev_involutive; exact hown)
    (List.rev cdecl.(cstr_args)) [] fields hok hf) as hf'.
  eapply (ctx_inst_app hp).
  pose proof (ctx_inst_sub_spec hp) as hs.
  apply make_context_subst_no_let in hs.
  2:{ rewrite context_assumptions_rev context_assumptions_subst_instance hnl. now len. }
  rewrite app_nil_r in hs. rewrite hs. rewrite rev_subst_instance. exact hf'.
Qed.

(** A conversion read at any type of its left side. *)
Definition rconv Γ (t t' : term) : Type :=
  forall A, typing Σ Γ t A -> convSpec0 typing Σ Γ t t' A.

Lemma rconv_sym {Γ t t' T} : rconv Γ t t' -> typing Σ Γ t T -> rconv Γ t' t.
Proof.
  intros h ht A hA.
  exact (conversion_retype wfΣ (conv_Sym typing Σ Γ _ _ _ (h T ht)) hA).
Qed.

Lemma rconv_trans {Γ t t' t''} : rconv Γ t t' -> rconv Γ t' t'' -> rconv Γ t t''.
Proof.
  intros h h' A hA. pose proof (h A hA) as c.
  exact (conv_trans wfΣ c (h' A (conv_typing wfΣ _ _ _ _ c).2)).
Qed.

Lemma entry_chain_other {Γ u u' s s' ty a a'} :
  other_entry ty = true -> entry_chain Σ Γ u u' s s' ty a a' -> rconv Γ a a'.
Proof.
  intros ho h. destruct ty; cbn in ho; try discriminate; try exact h.
  destruct ty1; try exact h. destruct ty2; try exact h. discriminate.
Qed.

Lemma args_chain_other_nth {Γ u u'} : forall tel s s' args args' m d,
  args_chain Σ Γ u u' s s' tel args args' ->
  nth_error tel m = Some d -> other_entry d.(decl_type) = true ->
  rconv Γ (nth m args (tRel 0)) (nth m args' (tRel 0)).
Proof.
  intros tel s s' args args' m d h. induction h in m |- *; intros hm hd.
  - destruct m; discriminate hm.
  - destruct m as [|m]; cbn in hm.
    + noconf hm. exact (entry_chain_other hd e).
    + cbn [nth]. exact (IHh m hm hd).
Qed.

Lemma args_chain_other_All2 {Γ u u'} : forall tel s s' args args',
  args_chain Σ Γ u u' s s' tel args args' ->
  forallb (fun d => other_entry d.(decl_type)) tel = true ->
  All2 (rconv Γ) args args'.
Proof.
  intros tel s s' args args' h. induction h; intro ho.
  - constructor.
  - cbn in ho. apply andb_true_iff in ho as [hd ho].
    constructor; [exact (entry_chain_other hd e)|exact (IHh ho)].
Qed.

Lemma args_chain_skip {Γ u u'} : forall tel1 tel2 s s' args args',
  args_chain Σ Γ u u' s s' (tel1 ++ tel2) args args' ->
  ∑ s1 s1', args_chain Σ Γ u u' s1 s1' tel2 (skipn #|tel1| args) (skipn #|tel1| args').
Proof.
  induction tel1 as [|d tel1 ih]; intros tel2 s s' args args' h.
  - exists s, s'. exact h.
  - cbn in h. depelim h. cbn [length skipn]. exact (ih _ _ _ _ _ h).
Qed.

Lemma args_chain_length {Γ u u'} : forall tel s s' args args',
  args_chain Σ Γ u u' s s' tel args args' -> (#|args| = #|tel|) × (#|args'| = #|tel|).
Proof.
  intros tel s s' args args' h.
  induction h as [|s s' d tel a a' args args' he h [ih ih']]; split; cbn; congruence.
Qed.

Lemma no_let_assumption_context (Δ : context) :
  context_assumptions Δ = #|Δ| -> assumption_context Δ.
Proof.
  induction Δ as [|[na [b|] ty sd] Δ ih]; cbn; intro h.
  - constructor.
  - pose proof (context_assumptions_length_bound Δ). lia.
  - constructor. apply ih. lia.
Qed.

Lemma fields_ok_assumptions own i mdecl : forall tel k,
  fields_ok own i mdecl k tel = true -> context_assumptions tel = #|tel|.
Proof.
  induction tel as [|[na [b|] ty sd] tel ih]; intros k; cbn; auto.
  - discriminate.
  - intro h. apply andb_true_iff in h as [_ h]. now rewrite (ih _ h).
Qed.

(** The entries of a node of a block, read by position in the declared
    parameters. *)
Section NodeEntries.
Context {Γ : context} {mdecl : mutual_inductive_body} {idecl : one_inductive_body}
  {u u' : Instance.t} {pars pars' idx idx' : list term}.
Context (hl : #|pars| = #|mdecl.(ind_params)|) (hl' : #|pars'| = #|mdecl.(ind_params)|)
  (hch : ind_args_chain Σ Γ mdecl idecl u u' (pars ++ idx) (pars' ++ idx')).

Lemma node_entry_position m d :
  nth_error mdecl.(ind_params) m = Some d ->
  let m' := #|mdecl.(ind_params)| - S m in
  (nth_error (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))) m' = Some d) ×
  (nth m' (pars ++ idx) (tRel 0) = nth m (List.rev pars) (tRel 0)) ×
  (nth m' (pars' ++ idx') (tRel 0) = nth m (List.rev pars') (tRel 0)).
Proof using hl hl'.
  intros hm m'. pose proof (nth_error_Some_length hm) as hlt.
  subst m'.
  repeat split.
  - unfold app_context. rewrite rev_app_distr.
    rewrite (nth_error_rev _ _ hlt) in hm.
    rewrite (nth_error_app1 _ _ (nth_error_Some_length hm)). exact hm.
  - rewrite (app_nth1 pars idx (tRel 0) (n := #|ind_params mdecl| - S m) ltac:(lia)).
    rewrite (rev_nth pars (tRel 0) (n := m) ltac:(lia)) hl. reflexivity.
  - rewrite (app_nth1 pars' idx' (tRel 0) (n := #|ind_params mdecl| - S m) ltac:(lia)).
    rewrite (rev_nth pars' (tRel 0) (n := m) ltac:(lia)) hl'. reflexivity.
Qed.

Lemma node_sort_chain m d l :
  nth_error mdecl.(ind_params) m = Some d -> d.(decl_type) = tSort l ->
  Chain Σ Γ (nth m (List.rev pars) (tRel 0)) (nth m (List.rev pars') (tRel 0)).
Proof using hl hl' hch.
  intros hm hd. destruct (node_entry_position m d hm) as [hn [e e']].
  rewrite -e -e'. exact (args_chain_sort_nth _ _ _ _ _ _ _ _ hch hn hd).
Qed.

Lemma node_arity_chain m d na sA sB j l :
  nth_error mdecl.(ind_params) m = Some d ->
  d.(decl_type) = tProd na sA sB (tRel j) (tSort l) -> m + 1 + j < #|mdecl.(ind_params)| ->
  forall x, typing Σ Γ x (nth (m + 1 + j) (List.rev pars) (tRel 0)) ->
  Chain Σ Γ
    (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
       (nth (m + 1 + j) (List.rev pars) (tRel 0))
       (tSort (subst_instance_sort u l)) (nth m (List.rev pars) (tRel 0)) x)
    (tApp na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
       (nth (m + 1 + j) (List.rev pars') (tRel 0))
       (tSort (subst_instance_sort u' l)) (nth m (List.rev pars') (tRel 0)) x).
Proof using hl hl' hch.
  intros hm hd hlt x tx. destruct (node_entry_position m d hm) as [hn [e e']].
  rewrite -e -e'.
  rewrite -(rev_firstn_nth pars idx _ m j hl hlt).
  rewrite -(rev_firstn_nth pars' idx' _ m j hl' hlt).
  rewrite -(rev_firstn_nth pars idx _ m j hl hlt) in tx.
  exact (args_chain_arity_nth _ _ _ _ _ _ _ _ _ _ _ _ hch hn hd x tx).
Qed.

Lemma node_other_conv m d :
  nth_error mdecl.(ind_params) m = Some d -> other_entry d.(decl_type) = true ->
  rconv Γ (nth m (List.rev pars) (tRel 0)) (nth m (List.rev pars') (tRel 0)).
Proof using hl hl' hch.
  intros hm hd. destruct (node_entry_position m d hm) as [hn [e e']].
  rewrite -e -e'. exact (args_chain_other_nth _ _ _ _ _ _ _ hch hn hd).
Qed.

Lemma node_indices_conv :
  forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices) = true ->
  All2 (rconv Γ) idx idx'.
Proof using hl hl' hch.
  intro ho. pose proof hch as h0. unfold ind_args_chain, app_context in h0.
  rewrite rev_app_distr in h0.
  destruct (args_chain_skip _ _ _ _ _ _ h0) as [s1 [s1' h]].
  rewrite List.length_rev in h.
  rewrite -hl in h. rewrite skipn_all_app in h.
  rewrite hl -hl' skipn_all_app in h.
  eapply args_chain_other_All2; [exact h|]. rewrite forallb_rev. exact ho.
Qed.

Lemma node_no_index : idecl.(ind_indices) = [] -> (idx = []) × (idx' = []).
Proof using hl hl' hch.
  intro e. destruct (args_chain_length _ _ _ _ _ hch) as [h h'].
  unfold app_context in h, h'. rewrite e /= List.length_rev length_app in h.
  rewrite e /= List.length_rev length_app in h'.
  split; [destruct idx|destruct idx']; try reflexivity; cbn in *; lia.
Qed.

End NodeEntries.

(** One index of the constructor's conclusion, read at the two nodes. *)
Lemma index_agree {Γ mdecl u u'} {ps ps' fs : list term} {t q T} :
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| ->
  (forall m d, nth_error mdecl.(ind_params) m = Some d ->
     other_entry d.(decl_type) = true ->
     rconv Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  index_ok mdecl #|fs| t = true ->
  rconv Γ (subst0 (fs ++ ps) t@[u]) q ->
  typing Σ Γ (subst0 (fs ++ ps) t@[u]) T ->
  rconv Γ q (subst0 (fs ++ ps') t@[u']).
Proof.
  intros hl hl' hpar hok hq hT. unfold index_ok in hok.
  destruct (closedn #|fs| t && closedu 0 t) eqn:hcl; cbn [orb] in hok.
  - apply andb_true_iff in hcl as [hcn hcu].
    rewrite (closedu_subst_instance _ _ hcu).
    rewrite (closedu_subst_instance _ _ hcu) in hq, hT.
    rewrite (subst_app_simpl fs ps' 0 t) (subst_closedn ps' _ t hcn).
    rewrite (subst_app_simpl fs ps 0 t) (subst_closedn ps _ t hcn) in hq, hT.
    exact (rconv_sym hq hT).
  - destruct t; try discriminate.
    apply andb_true_iff in hok as [hle hd]. apply Nat.leb_le in hle.
    destruct (nth_error (ind_params mdecl) (n - #|fs|)) as [d|] eqn:ed; [|discriminate].
    pose proof (hpar _ _ ed hd) as c.
    pose proof (nth_error_Some_length ed) as hlt.
    change ((tRel n)@[u']) with (tRel n).
    change ((tRel n)@[u]) with (tRel n) in hq, hT.
    rewrite (subst0_rel_nth (fs ++ ps') n (nth (n - #|fs|) ps' (tRel 0))).
    { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
    rewrite (subst0_rel_nth (fs ++ ps) n (nth (n - #|fs|) ps (tRel 0))) in hq, hT.
    { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
    exact (rconv_trans (rconv_sym hq hT) c).
Qed.

Lemma indices_agree {Γ mdecl u u'} {ps ps' fs : list term} :
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| ->
  (forall m d, nth_error mdecl.(ind_params) m = Some d ->
     other_entry d.(decl_type) = true ->
     rconv Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  forall cidx pidx,
  forallb (index_ok mdecl #|fs|) cidx = true ->
  All2 (rconv Γ) (map (fun t => subst0 (fs ++ ps) t@[u]) cidx) pidx ->
  All (fun a => ∑ T, typing Σ Γ a T) (map (fun t => subst0 (fs ++ ps) t@[u]) cidx) ->
  All2 (rconv Γ) pidx (map (fun t => subst0 (fs ++ ps') t@[u']) cidx).
Proof.
  intros hl hl' hpar.
  induction cidx as [|t cidx ih]; intros pidx hok h2 hty; cbn in *.
  - depelim h2. constructor.
  - apply andb_true_iff in hok as [ht hok]. depelim h2. depelim hty.
    destruct s as [T hT].
    constructor; [exact (index_agree hl hl' hpar ht r hT)|exact (ih _ hok h2 hty)].
Qed.

(** The indices of a constructor's conclusion, with the telescope's lets
    expanded: no let in a movable telescope, so they are the declared indices
    under the substitution the arguments make. *)
Lemma cstr_node_indices_no_let i mdecl cdecl u (pars fields : list term) :
  context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)| ->
  context_assumptions cdecl.(cstr_args) = #|cdecl.(cstr_args)| ->
  cstr_node_indices i mdecl cdecl u (pars ++ fields)
  = map (fun t => subst0 (List.rev fields ++ List.rev pars) t@[u]) cdecl.(cstr_indices).
Proof.
  intros hp ha. unfold cstr_node_indices.
  change (subst_instance u cdecl.(cstr_indices))
    with (map (subst_instance u) cdecl.(cstr_indices)).
  rewrite map_map rev_app_distr. apply map_ext. intro t.
  rewrite expand_lets_assumption_context; [|reflexivity].
  apply no_let_assumption_context. unfold cstr_telescope.
  rewrite context_assumptions_app !context_assumptions_subst_instance hp ha. now len.
Qed.

(** ** The constructor at the other node

    A constructor of a cumulative block, built at one node and seen at another
    one that agrees with it: the same fields under the other node's parameters
    are arguments of the constructor there, and the indices of that
    conclusion are those of the other node. *)
Lemma ctor_align_parts {Γ i k mdecl idecl cdecl v u u'} {pars pars' fields idx' : list term} :
  wf_local Σ Γ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  ind_var i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|pars| = #|mdecl.(ind_params)| -> #|pars'| = #|mdecl.(ind_params)| ->
  let cidx := cstr_node_indices i mdecl cdecl u (pars ++ fields) in
  let nidx := cstr_node_indices i mdecl cdecl u' (pars' ++ fields) in
  ind_args_chain Σ Γ mdecl idecl u u' (pars ++ cidx) (pars' ++ idx') ->
  Chain Σ Γ (tInd i u (pars ++ cidx)) (tInd i u' (pars' ++ idx')) ->
  ctx_inst (typing Σ) Γ pars' (List.rev (subst_instance u' mdecl.(ind_params))) ->
  ctx_inst (typing Σ) Γ (pars ++ fields) (List.rev (cstr_telescope i mdecl cdecl u)) ->
  All (fun a => ∑ T, typing Σ Γ a T) cidx ->
  ctx_inst (typing Σ) Γ (pars' ++ fields) (List.rev (cstr_telescope i mdecl cdecl u'))
  × typing Σ Γ (tConstruct i k u' (pars' ++ fields)) (tInd i u' (pars' ++ nidx))
  × All2 (rconv Γ) idx' nidx.
Proof.
  intros wfΓ hdc hv cu cu' hl hl' cidx nidx hch chn hp hcw hty.
  destruct (ind_var_movable _ _ _ _ hv) as [hm _].
  pose proof (movable_tel_assumptions _ _ (ind_movable_tel _ _ _ hm)) as hnl.
  rewrite context_assumptions_rev context_assumptions_app List.length_rev length_app in hnl.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  assert (hnp : context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|) by lia.
  unfold ind_movable in hm. destruct (eta_record idecl); [discriminate hm|].
  destruct (isCoFinite _); [discriminate hm|].
  destruct (ind_projs idecl); [|discriminate hm].
  apply andb_prop in hm as [hm hctors]. apply andb_prop in hm as [_ hoth].
  pose proof (forallb_nth_error _ _ k hctors) as hcm.
  destruct hdc as [hdi hnth]. cbn in hnth. rewrite hnth in hcm. cbn in hcm.
  pose proof (conj hdi hnth : declared_constructor Σ (i, k) mdecl idecl cdecl) as hdc.
  apply andb_prop in hcm as [hfo hio].
  pose proof (fields_ok_assumptions _ _ _ _ _ hfo) as hna.
  rewrite context_assumptions_rev List.length_rev in hna.
  assert (hfl : #|fields| = #|cdecl.(cstr_args)|).
  { pose proof (ctx_inst_length hcw) as e.
    rewrite context_assumptions_rev in e. unfold cstr_telescope in e.
    rewrite context_assumptions_app !context_assumptions_subst_instance length_app in e.
    lia. }
  assert (hwalk : ctx_inst (typing Σ) Γ (pars' ++ fields)
                    (List.rev (cstr_telescope i mdecl cdecl u'))).
  { refine (ctor_walk_retype hnp cu cu' hl hl' _ _ _ hfo hp hcw).
    - intros m d l. exact (node_sort_chain hl hl' hch m d l).
    - intros m d na sA sB j l. exact (node_arity_chain hl hl' hch m d na sA sB j l).
    - intro ho. destruct idecl.(ind_indices) eqn:ei; [|discriminate ho].
      destruct (node_no_index hl hl' hch ei) as [e e'].
      rewrite e e' !app_nil_r in chn. exact chn. }
  split; [exact hwalk|]. split.
  - pose proof (type_Construct _ _ _ _ _ _ _ _ _ wfΓ hdc cu' hwalk) as h.
    unfold cstr_node_type in h. rewrite hnp -hl' firstn_app_left in h; [reflexivity|].
    exact h.
  - subst cidx nidx. rewrite (cstr_node_indices_no_let _ _ _ _ _ _ hnp hna).
    rewrite (cstr_node_indices_no_let _ _ _ _ _ _ hnp hna) in hch, hty.
    refine (indices_agree (ps := List.rev pars) (ps' := List.rev pars')
              (fs := List.rev fields) _ _ _ _ _ _ _ hty).
    + now len.
    + now len.
    + intros m d. exact (node_other_conv hl hl' hch m d).
    + rewrite List.length_rev hfl. exact hio.
    + exact (node_indices_conv hl hl' hch hoth).
Qed.

(** What the sites read off the movability of a cumulative block. *)
Lemma ind_var_no_let i mdecl idecl v :
  ind_var i mdecl idecl = Some v ->
  context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|.
Proof using wfΣ.
  intro hv. destruct (ind_var_movable _ _ _ _ hv) as [hm _].
  pose proof (movable_tel_assumptions _ _ (ind_movable_tel _ _ _ hm)) as hnl.
  rewrite context_assumptions_rev context_assumptions_app List.length_rev length_app in hnl.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  lia.
Qed.

Lemma ind_var_other_indices i mdecl idecl v :
  ind_var i mdecl idecl = Some v ->
  forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices) = true.
Proof using wfΣ.
  intro hv. destruct (ind_var_movable _ _ _ _ hv) as [hm _].
  unfold ind_movable in hm. destruct (eta_record idecl); [discriminate hm|].
  destruct (isCoFinite _); [discriminate hm|].
  destruct (ind_projs idecl); [|discriminate hm].
  apply andb_prop in hm as [hm _]. apply andb_prop in hm as [_ hoth]. exact hoth.
Qed.

End FieldRetyping.
End AbstractPositivity.

