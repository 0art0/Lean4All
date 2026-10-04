(* Distributed under the terms of the MIT license. *)
(** Cofix-case subject reduction without conversion endpoint typing.
    Cases exclude coinductive declarations. For a relevant scrutinee, a
    supplied normal form preserves the cofix declaration's result family,
    contradicting that restriction. For an irrelevant scrutinee, proof
    irrelevance compares it with its independently typed unfolding.
    Substitution through the predicate then transports the case result type.
    Only the final assembly uses unary normalization existence. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICOpenStatementsCore PCUICFixTyping
  PCUICIotaTyping PCUICValidityFull PCUICCasePredicate PCUICValidityCase
  PCUICWfUniverses PCUICNormalComplete PCUICSigmaCalculus PCUICGlobalEnv
  PCUICInduction PCUICCongrRight PCUICNormal PCUICNormalSound PCUICNormalDet
  PCUICNormalReduction
  PCUICAlgoConvCompleteness PCUICChainProdInj PCUICTypeShape.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Implicit Types (cf : checker_flags).

(** Keep the mutual block at the end of the declared telescope. Products,
    let expansion, substitution, and normalization of its spine preserve it. *)
Inductive cofix_family (mind : kername) : term -> Type :=
| cff_prod na A B : cofix_family mind B -> cofix_family mind (tProd na A B)
| cff_let na b A B : cofix_family mind B -> cofix_family mind (tLetIn na b A B)
| cff_ind i u args : inductive_mind i = mind -> cofix_family mind (mkApps (tInd i u) args).
Derive Signature for cofix_family.

Lemma cofix_family_subst mind s k T :
  cofix_family mind T -> cofix_family mind (subst s k T).
Proof.
  induction 1 in k |- *; cbn; try (constructor; auto).
  rw subst_mkApps /=. constructor. assumption.
Qed.
Lemma cofix_family_prod mind na A B :
  cofix_family mind (tProd na A B) -> cofix_family mind B.
Proof. intro h. depelim h; [assumption|bad_mkApps]. Qed.
Lemma cofix_family_let mind na b A B :
  cofix_family mind (tLetIn na b A B) -> cofix_family mind B.
Proof. intro h. depelim h; [assumption|bad_mkApps]. Qed.
Lemma cofix_family_head mind i u args :
  cofix_family mind (mkApps (tInd i u) args) -> inductive_mind i = mind.
Proof.
  intro h. remember (mkApps (tInd i u) args) as T eqn:et in h.
  destruct h; try solve [exfalso; bad_mkApps].
  apply (f_equal head) in et. rw !head_mkApps in et. cbn in et. noconf et. assumption.
Qed.
Lemma cofix_family_step {cf} {Σ : global_env_ext} {Γ T U mind} :
  cofix_family mind T -> whred1 Σ Γ T U -> cofix_family mind U.
Proof.
  intros hf hr. destruct hf.
  - exfalso. exact (deep_whred1_tProd hr).
  - unfold whred1 in hr. depelim hr. now apply cofix_family_subst.
  - exfalso. exact (deep_whred1_tInd hr).
Qed.
Lemma cofix_family_red {cf} {Σ : global_env_ext} {Γ T U mind} :
  whred Σ Γ T U -> cofix_family mind T -> cofix_family mind U.
Proof.
  intros hr. unfold whred in hr. depind hr; intro hf.
  - exact hf.
  - apply IHhr2. exact (cofix_family_step hf hr1).
Qed.
Lemma cofix_family_spine {cf} {Σ : global_env_ext} {Γ T args ns U mind} :
  normal_derivation Σ (nj_spine Γ T args ns U) ->
  cofix_family mind T -> cofix_family mind U.
Proof.
  intro h. depind h; intro hf.
  - exact hf.
  - apply IHh3. apply cofix_family_subst. now apply cofix_family_prod in hf.
  - apply IHh. apply cofix_family_subst. now apply cofix_family_let in hf.
  - apply IHh2. exact (cofix_family_step hf h1).
Qed.
Lemma cofix_family_whne {cf} {Σ : global_env_ext} {Γ T mind} :
  cofix_family mind T -> whne Σ Γ T -> False.
Proof.
  intros hf hn. destruct hf.
  - pose proof (deep_whne_not_whnf_former hn) as hshape. discriminate hshape.
  - unfold whne in hn. depelim hn; solve_discr.
  - pose proof (deep_whne_not_whnf_former hn) as hshape.
    rw head_mkApps in hshape. discriminate hshape.
Qed.
Lemma cofix_family_type_whnf {cf} {Σ : global_env_ext} {Γ T i nu ns s mind} :
  normal_derivation Σ (nj_type_whnf Γ T (nfInd i nu ns) s) ->
  cofix_family mind T -> inductive_mind i = mind.
Proof.
  intro h. depelim h; try discriminate; intro hf.
  - injection H as <- _ _. exact (cofix_family_head _ _ _ _ hf).
  - exfalso. exact (cofix_family_whne hf h1).
Qed.
Lemma cofix_family_type {cf} {Σ : global_env_ext} {Γ T i nu ns s mind} :
  deep_type Σ Γ T (nfInd i nu ns) s ->
  cofix_family mind T -> inductive_mind i = mind.
Proof.
  intro h. unfold deep_type in h. depelim h. depelim h1. intro hf.
  exact (cofix_family_type_whnf h2 (cofix_family_red h1_1 hf)).
Qed.

Lemma cofix_family_decompose T Γ mind :
  (∑ i u args, ((decompose_prod_assum Γ T).2 = mkApps (tInd i u) args) *
    (inductive_mind i = mind)) -> cofix_family mind T.
Proof.
  induction T in Γ |- * using term_forall_list_ind; intros (ihd & uiH & argsH & he & hm).
  all: try solve [cbn [decompose_prod_assum] in he; constructor; eauto 8].
  all: cbn -[decompose_app] in he; rw he; constructor; assumption.
Qed.
Lemma check_one_cofix_family d mind :
  check_one_cofix d = Some mind -> cofix_family mind d.(dtype).
Proof.
  destruct d as [na T b r]. unfold check_one_cofix; cbn.
  destruct (decompose_prod_assum [] T) as [Γ U] eqn:e.
  destruct (decompose_app U) as [hd args] eqn:ed.
  destruct hd; try discriminate.
  intros he.
  assert (hm : inductive_mind ind = mind) by (destruct ind; cbn in he |- *; congruence).
  apply (cofix_family_decompose T []).
  exists ind, ui, args. rw e /=. split; [exact (decompose_app_inv ed)|exact hm].
Qed.

Lemma map_option_out_same {A B} (f : A -> option B) l l' (b : B) :
  map_option_out (map f l) = Some l' ->
  All (fun x => x = b) l' -> All (fun x => f x = Some b) l.
Proof.
  induction l as [|a l IH] in l' |- *; cbn.
  - intros _ _. constructor.
  - destruct (f a) as [x|] eqn:ex; [|discriminate].
    destruct (map_option_out (map f l)) as [xs|] eqn:es; [|discriminate].
    intro e. noconf e. intro ha. depelim ha. constructor; [now subst x|].
    exact (IH _ eq_refl ha).
Qed.
Lemma wf_cofixpoint_family Σ mfix idx d :
  wf_cofixpoint Σ mfix -> nth_error mfix idx = Some d ->
  ∑ mind, cofix_family mind d.(dtype) *
    (check_recursivity_kind (lookup_env Σ) mind CoFinite = true).
Proof.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  destruct (map_option_out (map check_one_cofix mfix)) as [[|mind minds]|] eqn:em;
    try discriminate.
  move/andP=> [hall hk] hd.
  assert (heq : All (fun x => x = mind) (mind :: minds)).
  { constructor; [reflexivity|]. apply forallb_All in hall.
    eapply All_impl; [exact hall|]. intros x hx. apply eqb_eq in hx. now symmetry. }
  pose proof (hs := map_option_out_same _ _ _ mind em heq).
  exists mind. split; [apply check_one_cofix_family; exact (nth_error_all hd hs)|exact hk].
Qed.

Section NormalCofix.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma family_whnf_red_refl {Γ t v} :
  whnf Σ Γ t -> whred Σ Γ t v -> v = t.
Proof.
  intros w h. unfold whred in h. depelim h; [reflexivity|].
  exfalso. exact (deep_whnf_nostep_det w h1).
Qed.
Lemma family_normal_to_whnf {Γ t n T nT s} :
  deep_normal Σ Γ t n T nT s -> whnf Σ Γ T -> whnf Σ Γ t ->
  Sort.is_sprop s = false -> deep_normal_whnf Σ Γ t n T nT s.
Proof.
  intros h wT wt hs. unfold deep_normal in h. depelim h; [discriminate|].
  depelim h1. depelim h2.
  pose proof (eA := family_whnf_red_refl wT h1_1).
  pose proof (et := family_whnf_red_refl wt h2_1).
  subst A' t'. exact h3.
Qed.
Lemma family_type_ind_nf {Γ i u args n s} :
  deep_type_whnf Σ Γ (mkApps (tInd i u) args) n s ->
  ∑ ns, n = nfInd i (normal_instance u) ns.
Proof.
  intro h. unfold deep_type_whnf in h. inversion h; subst.
  all: try solve [exfalso; solve_discr].
  - match goal with e : mkApps (tInd _ _) _ = mkApps (tInd i u) args |- _ =>
      apply (f_equal head) in e; rw !head_mkApps in e; cbn in e; injection e as -> -> end.
    now eexists.
  - exfalso. pose proof (deep_whne_not_whnf_former X0) as ee.
    rw head_mkApps in ee. discriminate ee.
Qed.

Lemma typing_cofix_wellformed {Γ mfix idx T} :
  typing Σ Γ (tCoFix mfix idx) T -> wf_cofixpoint Σ mfix.
Proof.
  clear wfΣ. intro h. remember (tCoFix mfix idx) as t eqn:et. revert mfix idx et.
  induction h; intros mf k et; try discriminate et.
  - noconf et. assumption.
  - exact (IHh1 _ _ et).
Qed.

(** This inspects an existing derivation, without assuming normalization
    existence, injectivity, or conversion endpoint typing. *)
Lemma relevant_cofix_family {Γ mfix idx args i u params n nI s md id} :
  declared_inductive Σ i md id -> id.(ind_projs) = [] ->
  deep_normal_whnf Σ Γ (mkApps (tCoFix mfix idx) args) n
    (mkApps (tInd i u) params) nI s ->
  isCoFinite md.(ind_finite) = true.
Proof.
  intros hd hp h. unfold deep_normal_whnf in h. depelim h.
  all: try solve [exfalso; bad_mkApps].
  all: try solve [exfalso; solve_discr].
  all: try match goal with hn : normal_derivation _ (nj_neutral _ (mkApps (tCoFix _ _) _) _ _ _) |- _ =>
      exfalso; exact (deep_whne_tCoFix_False (normal_derivation_neutral_whne hn)) end.
  - apply (f_equal head) in H. rw !head_mkApps in H. cbn in H.
    injection H as ei eu. subst i.
    destruct (declared_inductive_uniq hd (proj1 (proj1 d))) as [<- <-].
    destruct d as [_ [hn _]]. rw hp in hn. destruct (proj_arg p); discriminate hn.
  - apply (f_equal head) in H0. rw !head_mkApps in H0. cbn in H0.
    injection H0 as ei eu. subst i.
    destruct (declared_inductive_uniq hd d) as [<- <-].
    destruct (typing_spine_inv t) as [S [hcf _]].
    pose proof (hcofix := typing_cofix_wellformed hcf).
    destruct (wf_cofixpoint_family _ _ _ _ hcofix e) as [mind [hfamily hkind]].
    pose proof (hTf := cofix_family_spine h3 hfamily).
    destruct (family_type_ind_nf h1) as [nsI enI]. subst nI.
    destruct nT; cbn in e1; try discriminate e1.
    move/andP: e1 => [/andP [ei _] _]. apply eqb_eq in ei. subst name.
    pose proof (emind := cofix_family_type h4 hTf).
    rw -emind in hkind.
    unshelve epose proof (hdg := declared_inductive_to_gen hd); eauto.
    destruct hdg as [hl _].
    rw /check_recursivity_kind hl in hkind.
    move/andP: hkind => [hkind _]. apply eqb_eq in hkind.
    rw hkind. reflexivity.
Qed.
End NormalCofix.

Section CaseTransport.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hIndLF : PCUICTypeJoin.ind_telescope_let_free Σ).

(** A fixed predicate respects scrutinee conversion. The entire index
    block is unchanged, so its spine uses reflexivity at the native types. *)
Lemma case_result_scrutinee_conv {Γ ci p c c' indices ps md id} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) md id ->
  typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices predctx ->
  typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  cumulSpec0 typing Σ Γ Conv c c'
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  typing Σ Γ (mkApps ptm (indices ++ [c])) (tSort ps) *
  cumulSpec0 typing Σ Γ Conv (mkApps ptm (indices ++ [c]))
    (mkApps ptm (indices ++ [c'])) (tSort ps).
Proof.
  intros predctx ptm hd hret hside hc cc.
  pose proof (wfΓ := typing_wf_local hc).
  destruct (pred_spine_typed wfΓ hd hside hc hret) as (hptm & htyped & sP & spP).
  split; [exact htyped|].
  destruct (case_predicate_spine_subst_split wfΓ hd hside hc)
    as (na & ty & Δidx & sind & epred & hcsidx & hsubidx & hidxalpha & hty).
  destruct (assumption_context_app _ _ (hIndLF _ _ _ hd)) as [hassi hassp].
  rw (expand_lets_ctx_assumption_context _ _ hassp) in hidxalpha.
  assert (hassP : assumption_context
    (inst_case_context p.(pparams) p.(puinst) (ind_indices id))).
  { exact (assumption_context_subst_ctx _ _ _
      (assumption_context_subst_instance _ _ hassi)). }
  assert (hassidx : assumption_context Δidx).
  { exact (assumption_context_alpha (eq_context_upto_names_sym hidxalpha) hassP). }
  pose proof (hlenidx := PCUICContextSubst.context_subst_assumptions_length hcsidx).
  pose proof (esind := context_subst_assumption_rev hassidx hcsidx).
  rw esind in hty.
  pose proof (spfull := arity_spine_it_mkProd_or_LetIn_sort (typing_wf_sort wfΣ hret) spP).
  rw epred in spfull.
  destruct (arity_spine_split Δidx (tProd na ty (tSort ps)) indices [c]
    (tSort ps) hassidx ltac:(lia) spfull) as [sp1 sp2].
  cbn in sp1, sp2. rw hty in sp1, sp2.
  depelim sp2.
  assert (hcas2 : conv_arity_spine (Σ := Σ) Γ
      (tProd na (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) (tSort ps))
      [c] [c'] (tSort ps)).
  { econstructor; [exact t|exact cc|]. cbn. constructor. }
  pose proof (hcas := conv_arity_spine_app (conv_arity_spine_refl sp1) hcas2).
  assert (hptm' : typing Σ Γ ptm (it_mkProd_or_LetIn (Δidx ,, vass na ty) (tSort ps))).
  { rw -epred. exact hptm. }
  exact (cumul_mkApps_conv_arity_spine hcas ptm ptm
    (cumul_Refl typing Σ Γ Conv ptm _ hptm')).
Qed.
End CaseTransport.

Section CofixCase.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.
Context (hIndLF : PCUICTypeJoin.ind_telescope_let_free Σ).

Lemma unfold_cofix_noncofinite_conv {Γ mfix idx args i u params md id narg fn} :
  declared_inductive Σ i md id -> id.(ind_projs) = [] ->
  isCoFinite md.(ind_finite) = false ->
  typing Σ Γ (mkApps (tCoFix mfix idx) args) (mkApps (tInd i u) params) ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tCoFix mfix idx) args)
    (mkApps fn args) (mkApps (tInd i u) params).
Proof using wfΣ norm.
  intros hd hp hfinite hc hu.
  pose proof (hc' := unfold_cofix_apps_typing hc hu).
  destruct (validity_sort_full hc) as [s hs].
  destruct (Sort.is_sprop s) eqn:ep.
  - apply cumul_PI; [exact hc|exact hc'|].
    exists s. split; [exact hs|]. destruct s; cbn in ep |- *; try discriminate ep; reflexivity.
  - destruct (deep_normalization_in _ _ _ _ hc hs) as [nI [n hn]].
    pose proof (hw := family_normal_to_whnf hn (dn_whnf_ind Σ Γ i u params)
      (dn_whnf_cofix Σ Γ mfix idx args) ep).
    pose proof (hcf := relevant_cofix_family hd hp hw). congruence.
Qed.

Theorem cofix_case_rhs_typing : CoFixCaseRhsStatement Σ.
Proof using wfΣ norm hIndLF.
  intros Γ ci p mfix idx args narg fn brs T ht hu.
  destruct (inversion_Case ht)
    as (indices & ps & md & id & hd & hret & hc & hside & hbrs & hcum).
  apply hcum.
  pose proof (hc' := unfold_cofix_apps_typing hc hu).
  pose proof hside as hside0. destruct hside0.
  pose proof (cc := unfold_cofix_noncofinite_conv hd no_projs not_cofinite hc hu).
  destruct (case_result_scrutinee_conv hIndLF hd hret hside hc cc) as [hs cty].
  eapply type_Cumul; [|exact hs|exact (cumul_Sym typing Σ Γ Conv _ _ _ cty)].
  eapply type_Case; eassumption.
Qed.
End CofixCase.
