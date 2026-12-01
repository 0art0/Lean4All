(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICSigmaCalculus PCUICClosed PCUICNamelessDef.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICFixShapeSubst.
Import FixShape.

(** * Recursor-shaped fixpoints under name erasure

    [nl] is a homomorphism that commutes with lifting, substitution,
    instantiation and universe instantiation, and the recursor-shaped guard
    commutes with it: the obligations of the nameless block, at the nameless
    declarations, are the nameless obligations. *)

Set Default Goal Selector "!".

(** ** [nl] and the operations on terms *)

Lemma nl_mkApps t l : nl (mkApps t l) = mkApps (nl t) (map (map_annot_anon nl) l).
Proof. induction l in t |- *; cbn; [reflexivity|]. rw IHl //. Qed.

Lemma nl_lift n k t : nl (lift n k t) = lift n k (nl t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate_k /=; f_equal; solve_all; try rw length_map; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch_k /= ?length_map. f_equal. solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
Qed.

Lemma nl_subst s k t : nl (subst s k t) = subst (map nl s) k (nl t).
Proof.
  induction t in s, k |- * using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - destruct (_ <=? _); [|reflexivity].
    rw nth_error_map. destruct nth_error; cbn; [apply nl_lift|]. rw length_map //.
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate_k /=; f_equal; solve_all; try rw length_map; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch_k /= ?length_map. f_equal. solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
Qed.

Lemma nl_subst_instance u t : nl t@[u] = (nl t)@[u].
Proof.
  unfold subst_instance; cbn.
  induction t using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate /=; f_equal; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch /=. f_equal. solve_all.
  - f_equal. rw !map_map. solve_all.
    rw /map_def_anon /map_def_su /=. f_equal; solve_all.
  - f_equal. rw !map_map. solve_all.
    rw /map_def_anon /map_def_su /=. f_equal; solve_all.
Qed.

Lemma nl_rename f t : nl (rename f t) = rename f (nl t).
Proof.
  induction t in f |- * using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate_shift /=; f_equal; solve_all; try rw length_map; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch_shift /= ?length_map. f_equal. solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
Qed.

Lemma nl_up k σ τ : (forall i, nl (σ i) = τ i) -> forall i, nl (up k σ i) = up k τ i.
Proof.
  intros h i. rw /up. destruct (k <=? i); [|reflexivity]. rw nl_rename h //.
Qed.

Lemma nl_inst_gen σ τ t : (forall i, nl (σ i) = τ i) -> nl (inst σ t) = inst τ (nl t).
Proof.
  induction t in σ, τ |- * using term_forall_list_ind; intros h; cbn; try congruence.
  all: try solve [f_equal; solve_all; eauto using nl_up].
  - f_equal; eauto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate_shift /=; f_equal; solve_all; try rw length_map;
        solve_all; eauto using nl_up.
    + rw !map_map. solve_all. rw /nl_branch /map_branch_shift /= ?length_map. f_equal.
      solve_all; eauto using nl_up.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all; eauto using nl_up.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all; eauto using nl_up.
Qed.

Lemma nl_inst σ t : nl (inst σ t) = inst (fun i => nl (σ i)) (nl t).
Proof. now apply nl_inst_gen. Qed.

Lemma test_context_k_nl (f : nat -> term -> bool) n Γ :
  onctx (fun t => forall k, f k (nl t) = f k t) Γ ->
  test_context_k f n (map (map_decl_anon nl) Γ) = test_context_k f n Γ.
Proof.
  induction 1 as [|d Γ [hb ht] _ IH]; cbn; [reflexivity|].
  rw length_map IH /test_decl /map_decl_anon /=. f_equal. f_equal; [|apply ht].
  destruct (decl_body d); cbn in *; [apply hb|reflexivity].
Qed.

Lemma forallb_map_All {A B} (f : B -> bool) (g : A -> B) (h : A -> bool) l :
  All (fun x => f (g x) = h x) l -> forallb f (map g l) = forallb h l.
Proof. induction 1; cbn; congruence. Qed.

Lemma closedn_nl k t : closedn k (nl t) = closedn k t.
Proof.
  induction t in k |- * using term_forall_list_ind; cbn; try congruence.
  all: try solve [rw ?forallb_map; solve_all; f_equal; solve_all].
  - destruct X as (Xpar & Xind & Xctx & Xret).
    rw /test_predicate_k /nl_predicate /= !length_map.
    rw (test_context_k_nl _ _ _ Xctx) Xret IHt.
    rw (forallb_map_All _ _ (closedn k) (pparams p)); [solve_all|].
    rw (forallb_map_All _ _ (closedn k) (pindices p)); [solve_all|].
    f_equal. apply forallb_map_All. solve_all.
    rw /test_branch_k /nl_branch /= length_map (test_context_k_nl _ _ _ a) b //.
    rw length_map //.
  - rw length_map. apply forallb_map_All. solve_all.
    rw /test_def /map_def_anon /=. f_equal; auto.
  - rw length_map. apply forallb_map_All. solve_all.
    rw /test_def /map_def_anon /=. f_equal; auto.
Qed.

(** ** [nl] on contexts *)

Lemma nlctx_length Γ : #|nlctx Γ| = #|Γ|.
Proof. apply length_map. Qed.
#[global] Hint Rewrite nlctx_length : len.

Lemma nlctx_app Γ Δ : nlctx (Γ ++ Δ) = nlctx Γ ++ nlctx Δ.
Proof. apply map_app. Qed.

Lemma context_assumptions_nlctx Γ : context_assumptions (nlctx Γ) = context_assumptions Γ.
Proof. induction Γ as [|[? [] ? ?] ?]; unfold nlctx in *; cbn; congruence. Qed.
#[global] Hint Rewrite context_assumptions_nlctx : len.

Lemma nlctx_fold_context_k g g' Γ :
  (forall i x, nl (g i x) = g' i (nl x)) ->
  nlctx (fold_context_k g Γ) = fold_context_k g' (nlctx Γ).
Proof.
  intros hg. rw /nlctx !fold_context_k_alt map_mapi mapi_map.
  apply mapi_ext => i d. rw /map_decl /map_decl_anon /= length_map.
  f_equal; [|apply hg]. destruct (decl_body d); cbn; [f_equal; apply hg|reflexivity].
Qed.

Lemma nlctx_lift_context n k Γ : nlctx (lift_context n k Γ) = lift_context n k (nlctx Γ).
Proof. apply nlctx_fold_context_k => i x. apply nl_lift. Qed.

Lemma nlctx_subst_context s k Γ :
  nlctx (subst_context s k Γ) = subst_context (map nl s) k (nlctx Γ).
Proof. apply nlctx_fold_context_k => i x. apply nl_subst. Qed.

Lemma nlctx_subst_instance u Γ : nlctx Γ@[u] = (nlctx Γ)@[u].
Proof.
  rw /nlctx /subst_instance /= /subst_instance_context /map_context_su !map_map.
  apply map_ext => d. rw /map_decl_anon /map_decl_su /=. f_equal.
  - destruct (decl_body d); cbn; [f_equal; apply nl_subst_instance|reflexivity].
  - apply nl_subst_instance.
Qed.

Lemma nl_extended_subst Γ k : map nl (extended_subst Γ k) = extended_subst (nlctx Γ) k.
Proof.
  induction Γ as [|[? [] ? ?] Γ IHΓ] in k |- *; cbn; f_equal; auto.
  change (map (map_decl_anon nl) Γ) with (nlctx Γ).
  rw nl_subst nl_lift IHΓ context_assumptions_nlctx !extended_subst_length nlctx_length //.
Qed.

Lemma nl_expand_lets_k Γ k t : nl (expand_lets_k Γ k t) = expand_lets_k (nlctx Γ) k (nl t).
Proof. rw /expand_lets_k nl_subst nl_extended_subst nl_lift context_assumptions_nlctx nlctx_length //. Qed.

Lemma nlctx_expand_lets_ctx Γ Δ : nlctx (expand_lets_ctx Γ Δ) = expand_lets_ctx (nlctx Γ) (nlctx Δ).
Proof.
  rw /expand_lets_ctx /expand_lets_k_ctx nlctx_subst_context nl_extended_subst nlctx_lift_context.
  rw context_assumptions_nlctx nlctx_length //.
Qed.

Lemma nlctx_inst_case_context pars u Γ :
  nlctx (inst_case_context pars u Γ) = inst_case_context (map nl pars) u (nlctx Γ).
Proof. rw /inst_case_context nlctx_subst_context nlctx_subst_instance map_rev //. Qed.

Lemma reln_nlctx l k Γ : reln l k (nlctx Γ) = reln l k Γ.
Proof. induction Γ as [|[? [] ? ?] ?] in l, k |- *; unfold nlctx in *; cbn; auto. Qed.

Lemma to_extended_list_k_nlctx Γ k : to_extended_list_k (nlctx Γ) k = to_extended_list_k Γ k.
Proof. apply reln_nlctx. Qed.

Lemma to_extended_list_nlctx Γ : to_extended_list (nlctx Γ) = to_extended_list Γ.
Proof. apply reln_nlctx. Qed.

Lemma map_nl_to_extended_list_k Γ k : map nl (to_extended_list_k Γ k) = to_extended_list_k Γ k.
Proof.
  have := to_extended_list_k_spec Γ k. intros h. solve_all. now destruct H as [n [-> _]].
Qed.

Lemma closedn_ctx_nlctx k Γ : closedn_ctx k (nlctx Γ) = closedn_ctx k Γ.
Proof.
  apply test_context_k_nl. induction Γ as [|d Γ IH]; constructor; [|exact IH].
  split; [destruct (decl_body d); cbn; [intros; apply closedn_nl|exact tt]|intros; apply closedn_nl].
Qed.

Lemma it_sort_of_prod_nlctx Γ s : it_sort_of_prod (nlctx Γ) s = it_sort_of_prod Γ s.
Proof. induction Γ as [|[? [] ? ?] ?] in s |- *; unfold nlctx in *; cbn; auto. Qed.

Lemma nl_it_mkProd_or_LetIn Γ s t :
  nl (it_mkProd_or_LetIn Γ s t) = it_mkProd_or_LetIn (nlctx Γ) s (nl t).
Proof.
  induction Γ as [|[na [b|] ty ds] Γ IH] in s, t |- *; [reflexivity| |];
    rw it_mkProd_or_LetIn_cons IH; reflexivity.
Qed.

Lemma nl_it_mkLambda_or_LetIn Γ T s t :
  nl (it_mkLambda_or_LetIn Γ T s t) = it_mkLambda_or_LetIn (nlctx Γ) (nl T) s (nl t).
Proof.
  induction Γ as [|[na [b|] ty ds] Γ IH] in T, s, t |- *; [reflexivity| |];
    rw it_mkLambda_or_LetIn_cons IH; cbn; [|reflexivity].
  rw it_mkLambda_or_LetIn_cons /= nl_subst //.
Qed.

Lemma nlctx_rev Γ : nlctx (List.rev Γ) = List.rev (nlctx Γ).
Proof. apply map_rev. Qed.

Lemma nl_app_spine_tel Δt s T σ args :
  map (map_annot_anon nl) (app_spine_tel Δt s T σ args) =
  app_spine_tel (nlctx Δt) s (nl T) (map nl σ) (map nl args).
Proof.
  induction Δt as [|[na [b|] ty ds] Δt IH] in σ, args |- *; cbn; [reflexivity| |].
  - rw IH /= nl_subst //.
  - destruct args as [|a args]; cbn; [reflexivity|].
    change (map (map_decl_anon nl) Δt) with (nlctx Δt).
    rw (IH (a :: σ)) /=. f_equal.
    rw /map_annot_anon /= -nlctx_rev it_sort_of_prod_nlctx !nl_subst nl_it_mkProd_or_LetIn //.
Qed.

Lemma nl_app_spine Δ s T args :
  map (map_annot_anon nl) (app_spine Δ s T args) =
  app_spine (nlctx Δ) s (nl T) (map nl args).
Proof. rw /app_spine nl_app_spine_tel nlctx_rev //. Qed.

Lemma nl_decompose_app_rec t l :
  decompose_app_rec (nl t) (map (map_annot_anon nl) l) =
  let '(u, vs) := decompose_app_rec t l in (nl u, map (map_annot_anon nl) vs).
Proof.
  induction t in l |- *; try reflexivity.
  cbn. exact (IHt3 (mk_app_annot na sA sB t1 t2 t4 :: l)).
Qed.

Lemma nl_decompose_app t :
  decompose_app (nl t) = let '(u, vs) := decompose_app t in (nl u, map (map_annot_anon nl) vs).
Proof. exact (nl_decompose_app_rec t []). Qed.

Lemma nlctx_smash_context Γ Δ : smash_context (nlctx Γ) (nlctx Δ) = nlctx (smash_context Γ Δ).
Proof.
  induction Δ as [|[na [b|] ty ds] Δ IH] in Γ |- *; cbn; [reflexivity| |].
  - change (map (map_decl_anon nl) Δ) with (nlctx Δ).
    change [nl b] with (map nl [b]). rw -nlctx_subst_context IH //.
  - change (map (map_decl_anon nl) Δ) with (nlctx Δ).
    etransitivity; [|exact (IH _)]. rw nlctx_app //.
Qed.

Lemma nlctx_map2_set_binder_name L Γ :
  nlctx (map2 set_binder_name L Γ) = map2 set_binder_name (map anonymize L) (nlctx Γ).
Proof. induction L in Γ |- *; destruct Γ; cbn; auto. f_equal. apply IHL. Qed.

Lemma forget_types_nlctx Γ : forget_types (nlctx Γ) = map anonymize (forget_types Γ).
Proof. rw /forget_types /nlctx !map_map //. Qed.

Lemma eqb_binder_annot_anonymize (a : aname) b : eqb_binder_annot (anonymize a) b = eqb_binder_annot a b.
Proof. reflexivity. Qed.

Lemma forallb2_anon_nlctx (L : list aname) Γ :
  forallb2 (fun na decl => eqb_binder_annot na decl.(decl_name)) (map anonymize L) (nlctx Γ) =
  forallb2 (fun na decl => eqb_binder_annot na decl.(decl_name)) L Γ.
Proof. induction L in Γ |- *; destruct Γ; cbn; auto. rw IHL //. Qed.

(** ** The shape of a definition *)

Lemma strip_up_nl t : strip_up (nl t) = nl (strip_up t).
Proof. induction t; cbn; auto. Qed.

Lemma strip_up_s_nl t s :
  strip_up_s (nl t) s = let '(T, s') := strip_up_s t s in (nl T, s').
Proof. induction t in s |- *; cbn; auto. Qed.

Lemma map_strip_up_nl l : map strip_up (map nl l) = map nl (map strip_up l).
Proof. rw !map_map. apply map_ext => x. apply strip_up_nl. Qed.

Lemma strip_lifts_nl t : strip_lifts (nl t) = nl (strip_lifts t).
Proof. induction t; cbn; auto. Qed.

Lemma map_strip_lifts_nl l : map strip_lifts (map nl l) = map nl (map strip_lifts l).
Proof. rw !map_map. apply map_ext => x. apply strip_lifts_nl. Qed.

Lemma strip_prods_nl n t Δ T :
  strip_prods n t = Some (Δ, T) -> strip_prods n (nl t) = Some (nlctx Δ, nl T).
Proof.
  induction n in t, Δ, T |- *; cbn; [now intros [= <- <-]|].
  rw strip_up_nl. destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | native_ind native_value | ]; try discriminate. cbn.
  destruct (strip_prods n B) as [[Δ' T']|] eqn:e; cbn; [|discriminate].
  intros [= <- <-]. rw (IHn _ _ _ e) /= nlctx_app //.
Qed.

Lemma strip_prods_s_nl n t z Δ T z' :
  strip_prods_s n t z = Some (Δ, T, z') -> strip_prods_s n (nl t) z = Some (nlctx Δ, nl T, z').
Proof.
  induction n in t, z, Δ, T, z' |- *; cbn; [now intros [= <- <- <-]|].
  rw strip_up_nl. destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | native_ind native_value | ]; try discriminate. cbn.
  destruct (strip_prods_s n B sB) as [[[Δ' T'] z'']|] eqn:e; cbn; [|discriminate].
  intros [= <- <- <-]. rw (IHn _ _ _ _ _ e) /= nlctx_app //.
Qed.

Lemma strip_lambdas_nl n t b : strip_lambdas n t = Some b -> strip_lambdas n (nl t) = Some (nl b).
Proof.
  induction n in t, b |- *; cbn; [now intros [= <-]|].
  destruct t; try discriminate. cbn. apply IHn.
Qed.

Lemma peel_lambdas_nl t : peel_lambdas (nl t) = let '(n, c) := peel_lambdas t in (n, nl c).
Proof.
  induction t; try reflexivity. cbn. rw IHt3. destruct (peel_lambdas t3); reflexivity.
Qed.

Lemma decompose_prods_nl t s :
  decompose_prods (nl t) s = let '(Δ, T, s') := decompose_prods t s in (nlctx Δ, nl T, s').
Proof.
  induction t in s |- *; try reflexivity; cbn.
  - apply IHt.
  - rw IHt2. destruct (decompose_prods t2 sB) as [[Δ T] s']. rw nlctx_app //.
  - apply IHt2.
Qed.

Lemma proprods_nl m t : proprods m (nl t) = proprods m t.
Proof.
  induction m in t |- *; [reflexivity|]. cbn. rw strip_up_nl.
  destruct (strip_up t); try reflexivity. cbn. f_equal. apply IHm.
Qed.

Lemma relprods_nl m t : relprods m (nl t) = relprods m t.
Proof.
  induction m in t |- *; [reflexivity|]. cbn. rw strip_up_nl.
  destruct (strip_up t); try reflexivity. cbn. f_equal. apply IHm.
Qed.

Lemma sorted_prods_nl b m t : sorted_prods b m (nl t) = sorted_prods b m t.
Proof. rw /sorted_prods proprods_nl relprods_nl //. Qed.

Lemma map_nl_repeat_rel n : map nl (repeat (tRel 0) n) = repeat (tRel 0) n.
Proof. induction n; cbn; congruence. Qed.

Lemma lower_list_nl n l : lower_list n (map nl l) = map nl (lower_list n l).
Proof.
  rw /lower_list !map_map. apply map_ext => t. rw nl_subst map_nl_repeat_rel //.
Qed.

Lemma eqb_map_nl (l l' : list term) : (l == l') -> (map nl l == map nl l').
Proof. intros h. rw (eqb_eq _ _ h). apply eqb_refl. Qed.

Lemma eqb_nl (t t' : term) : (t == t') -> (nl t == nl t').
Proof. intros h. rw (eqb_eq _ _ h). apply eqb_refl. Qed.

(** A term whose nameless form is a variable is that variable. *)
Lemma nl_eq_rel t n : nl t = tRel n -> t = tRel n.
Proof. destruct t; cbn; congruence. Qed.

Lemma map_nl_rels_eq (l l' : list term) : Forall (fun x => exists n, x = tRel n) l' -> map nl l = l' -> l = l'.
Proof.
  induction l in l' |- *; destruct l'; cbn; try discriminate; auto.
  intros hf [= e e']. depelim hf. destruct H as [n ->]. f_equal; [now apply nl_eq_rel|]. now apply IHl.
Qed.

Lemma eqb_map_nl_rels (l l' : list term) : Forall (fun x => exists n, x = tRel n) l' ->
  (map nl l == l') = (l == l').
Proof.
  intros hf. destruct (l == l') eqn:e.
  - have el := eqb_eq _ _ e. subst l'.
    rw (_ : map nl l = l); [|apply eqb_refl].
    clear -hf; induction l; cbn; auto. depelim hf. destruct H as [n ->]. cbn. f_equal; auto.
  - destruct (map nl l == l') eqn:e'; [|reflexivity].
    have e'' := eqb_eq _ _ e'. rw (map_nl_rels_eq _ _ hf e'') eqb_refl in e. discriminate.
Qed.

Lemma Forall_firstn_rels P k Γ : Forall (fun x => exists n, x = tRel n) (firstn P (to_extended_list_k Γ k)).
Proof.
  apply Forall_firstn. have h := to_extended_list_k_spec Γ k. solve_all.
  destruct H as [m [-> _]]. now exists m.
Qed.

Lemma recarg_prefix_ok_nl P kn m c q :
  recarg_prefix_ok P kn (nl_mutual_inductive_body m) (nl_constructor_body c) q =
  recarg_prefix_ok P kn m c q.
Proof.
  rw /recarg_prefix_ok /= /nlctx nth_error_map.
  destruct (nth_error (cstr_args c) q) as [dd|]; cbn; [|reflexivity].
  destruct (decl_body dd); cbn; [reflexivity|].
  rw decompose_prods_nl. destruct (decompose_prods (decl_type dd) sProp) as [[Δd T] s'].
  destruct T; try reflexivity. cbn.
  destruct (kn == _); [|reflexivity].
  rw firstn_map !length_map. change (map (map_decl_anon nl) (ind_params m)) with (nlctx (ind_params m)).
  rw to_extended_list_k_nlctx map_map
    (map_ext (fun x => strip_lifts (nl x)) (fun x => nl (strip_lifts x)) _ strip_lifts_nl) -(map_map strip_lifts nl).
  apply eqb_map_nl_rels, Forall_firstn_rels.
Qed.

Lemma recargs_prefix_ok_nl P kn m :
  recargs_prefix_ok P kn (nl_mutual_inductive_body m) = recargs_prefix_ok P kn m.
Proof.
  rw /recargs_prefix_ok /= forallb_map. apply forallb_ext => idecl.
  rw /= forallb_map. apply forallb_ext => cdecl.
  rw /= /nlctx length_map. apply forallb_ext => q. apply recarg_prefix_ok_nl.
Qed.

Lemma uniform_prefix_nl kn m :
  uniform_prefix kn (nl_mutual_inductive_body m) = uniform_prefix kn m.
Proof.
  rw /uniform_prefix /=. generalize (ind_npars m). intros P.
  induction P; cbn [uniform_prefix_from]; [reflexivity|]. rw recargs_prefix_ok_nl IHP //.
Qed.

Lemma nu_tele_nl m i P :
  nu_tele (nl_mutual_inductive_body m) (nl_one_inductive_body i) P = nlctx (nu_tele m i P).
Proof. rw /nu_tele /nonuniform_params /= /nlctx firstn_map map_app //. Qed.

Lemma uniform_params_nl m P :
  uniform_params (nl_mutual_inductive_body m) P = nlctx (uniform_params m P).
Proof. rw /uniform_params /= /nlctx map_skipn //. Qed.

Lemma decl_types_nlctx Γ : map decl_type (nlctx Γ) = map nl (map decl_type Γ).
Proof. rw /nlctx !map_map //. Qed.

Lemma indices_ok_nl mdecl ind u fp P D :
  indices_ok mdecl ind u fp P D ->
  indices_ok (nl_mutual_inductive_body mdecl) ind u (map nl fp) P (nlctx D).
Proof.
  rw /indices_ok.
  rw (_ : ind_bodies (nl_mutual_inductive_body mdecl) = map nl_one_inductive_body (ind_bodies mdecl)) //.
  rw nth_error_map.
  destruct nth_error as [idecl|]; cbn [option_map]; [|discriminate].
  move/andP => [/andP [hb hc] he]. rw nu_tele_nl uniform_params_nl.
  rw -nlctx_expand_lets_ctx closedn_ctx_nlctx length_map hc.
  rw (_ : forallb _ (nlctx _) = forallb (fun d => match decl_body d with None => true | Some _ => false end) (nu_tele mdecl idecl P)).
  { rw /nlctx forallb_map. apply forallb_ext => d. destruct d as [? [] ? ?]; reflexivity. }
  rw hb /= -nlctx_inst_case_context !decl_types_nlctx. now apply eqb_map_nl.
Qed.

Definition nl_shape (sh : fix_def_shape) : fix_def_shape :=
  {| fs_ind := sh.(fs_ind); fs_nfixed := sh.(fs_nfixed); fs_nidx := sh.(fs_nidx);
     fs_nup := sh.(fs_nup); fs_nidxT := sh.(fs_nidxT);
     fs_fixed := nlctx sh.(fs_fixed);
     fs_tele := nlctx sh.(fs_tele);
     fs_rest := nlctx sh.(fs_rest);
     fs_B := nl sh.(fs_B); fs_sB := sh.(fs_sB);
     fs_pars := map nl sh.(fs_pars);
     fs_fpars := map nl sh.(fs_fpars); fs_u := sh.(fs_u);
     fs_core := nl sh.(fs_core); fs_score := sh.(fs_score);
     fs_ci := sh.(fs_ci);
     fs_p := nl_predicate nl sh.(fs_p);
     fs_brs := map (nl_branch nl) sh.(fs_brs) |}.

Definition nl_lookup (lk : kername -> option mutual_inductive_body) (kn : kername) :=
  option_map nl_mutual_inductive_body (lk kn).

Lemma def_shape_lk_nl lk d sh :
  def_shape_lk lk d = Some sh ->
  def_shape_lk (nl_lookup lk) (map_def_anon nl nl d) = Some (nl_shape sh).
Proof.
  rw /def_shape_lk /map_def_anon. cbn [dtype dbody rarg].
  destruct (strip_prods (rarg d) (dtype d)) as [[Δ T]|] eqn:e; cbn [obind]; [|discriminate].
  rw (strip_prods_nl _ _ _ _ e). cbn [obind].
  rw strip_up_nl. destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | native_ind native_value | ]; try discriminate.
  cbn [nl]. rw strip_up_s_nl. destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
  destruct X' as [| | | | | | | | | | ind u args| | | | | | | | native_ind native_value | ]; try discriminate. cbn [nl].
  rw /nl_lookup.
  destruct (lk (inductive_mind ind)) as [mdecl|]; cbn [obind option_map]; try discriminate.
  rw length_map uniform_prefix_nl.
  set (P := uniform_prefix (inductive_mind ind) mdecl).
  destruct ((ind_npars mdecl <=? #|args|) && _ && _) eqn:ec; [|discriminate].
  have -> : (map strip_lifts (skipn P (map nl args)) == List.rev (map tRel (seq 0 (#|args| - P)))) = true.
  { have ec' := ec. move/andP: ec' => [_ hidx]. have {}hidx := eqb_eq _ _ hidx.
    rw -map_skipn map_strip_lifts_nl hidx map_rev map_map. apply eqb_refl. }
  move/andP: ec => [/andP [-> ->] _]. cbn [andb nl_mutual_inductive_body ind_npars].
  destruct (strip_lambdas (S (rarg d)) (dbody d)) as [body|] eqn:eb; cbn [obind];
    [|intros; discriminate].
  rw (strip_lambdas_nl _ _ _ eb). cbn [obind].
  rw peel_lambdas_nl.
  destruct (peel_lambdas body) as [nrest core] eqn:ep.
  destruct (strip_prods_s nrest B sB) as [[[Δr B'] sB']|] eqn:er; cbn [obind]; [|intros; discriminate].
  rw (strip_prods_s_nl _ _ _ _ _ _ er). cbn [obind].
  destruct core as [| | | | | | | | | | | | ci p c brs | | | | | | native_ind native_value | ]; try (intros; discriminate).
  destruct c as [i| | | | | | | | | | | | | | | | | | native_ind native_value | ]; try (intros; discriminate).
  cbn [nl].
  destruct ((i =? nrest) && (ci_ind ci == ind)) eqn:eci; [|intros; discriminate].
  destruct (_ && sorted_prods _ _ (dtype d) && indices_ok _ _ _ _ _ _) eqn:ech;
    [|intros; discriminate].
  move/andP: (ech) => [/andP [hp0 hsp] hix]. have hp := eqb_eq _ _ hp0.
  rw (firstn_map P) lower_list_nl.
  rw (_ : map (lift0 (#|args| - P)) (map nl (lower_list (#|args| - P) (firstn P args))) =
          map nl (firstn P args)).
  { rw -{2}hp !map_map. apply map_ext => x. rw nl_lift //. }
  rw eqb_refl sorted_prods_nl hsp.
  rw (_ : firstn (#|args| - P) (nlctx Δ) = nlctx (firstn (#|args| - P) Δ)); [rw /nlctx firstn_map //|].
  rw (indices_ok_nl _ _ _ _ _ _ hix) /=.
  intros [= <-]. f_equal. rw /nl_shape /=. f_equal.
  - rw /nlctx map_skipn //.
  - rw firstn_map !map_map. apply map_ext => x. rw nl_lift //.
Qed.

(** ** Replacing recursive calls *)

Section AbstractNL.
  Context (nloc nfix nih : nat)
    (call call' : nat -> nat -> list app_annot -> option term).

  Hypothesis Hcall : forall k k' stk t, call k k' stk = Some t ->
    call' k k' (map (map_annot_anon nl) stk) = Some (nl t).

  Lemma map_option_out_map_All2_nl {A B C D} (f : B -> option D) (h : A -> B) (g : C -> D) l l' :
    All2 (fun x y => f (h x) = Some (g y)) l l' -> map_option_out (map f (map h l)) = Some (map g l').
  Proof. intros a. rw map_map. now apply map_option_out_map_All2. Qed.

  Ltac list_nl IH ha :=
    apply map_option_out_map_Some in ha;
    eapply All2_impl; [eapply All2_All_mix_left; [exact IH|exact ha]|];
    cbn; intros ?? [ih hx]; exact (ih _ [] _ hx).

  Lemma abstract_nl t : forall k stk t',
    abstract nloc nfix nih call k stk t = Some t' ->
    abstract nloc nfix nih call' k (map (map_annot_anon nl) stk) (nl t) = Some (nl t').
  Proof.
    induction t using term_forall_list_ind; intros k stk t' h.
    all: cbn [abstract] in h; cbn [abstract nl].
    - destruct ((k + nloc <=? n) && (n <? k + nloc + nfix)); [now apply Hcall|].
      injection h as <-. rw nl_mkApps. f_equal. f_equal. rw /abstract_var. repeat destruct (_ <? _); reflexivity.
    - injection h as <-. rw nl_mkApps //.
    - obind_inv. rw nl_mkApps. cbn.
      rw (map_option_out_map_All2_nl _ _ nl _ a); [list_nl X ha|]. reflexivity.
    - injection h as <-. rw nl_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= nl_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= (IHt3 _ [] _ ha1) /= nl_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= (IHt3 _ [] _ ha1) /=
        (IHt4 _ [] _ ha2) /= nl_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= (IHt4 _ [] _ ha1) /=.
      exact (IHt3 _ _ _ h).
    - injection h as <-. rw nl_mkApps //.
    - obind_inv. rw nl_mkApps. cbn.
      rw (map_option_out_map_All2_nl _ _ nl _ a); [list_nl X ha|]. reflexivity.
    - obind_inv. rw nl_mkApps. cbn.
      rw (map_option_out_map_All2_nl _ _ nl _ a); [list_nl X ha|]. reflexivity.
    - (* tCase *)
      obind_inv. destruct X as [hpars [hinds [_ hret]]].
      cbn [nl_predicate pparams pindices preturn pcontext psort puinst].
      rw (map_option_out_map_All2_nl _ _ nl _ a); [list_nl hpars ha|].
      cbn [obind].
      rw (map_option_out_map_All2_nl _ _ nl _ a0); [list_nl hinds ha0|].
      cbn [obind]. rw length_map (hret _ [] _ ha1) /= (IHt _ [] _ ha2) /=.
      apply map_option_out_map_Some in ha3.
      rw (map_option_out_map_All2_nl _ _ (nl_branch nl) _ a3).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X0|exact ha3]|].
        cbn. intros br br' [[_ ihb] hb]. obind_inv. rw length_map (ihb _ [] _ ha4) //. }
      cbn [obind]. rw nl_mkApps //.
    - (* tProj *)
      obind_inv.
      rw (map_option_out_map_All2_nl _ _ nl _ a); [list_nl X ha|].
      cbn [obind]. rw (IHt _ [] _ ha0) /= nl_mkApps //.
    - (* tFix *)
      obind_inv. apply map_option_out_map_Some in ha.
      rw length_map.
      rw (map_option_out_map_All2_nl _ _ (map_def_anon nl nl) _ a).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
        cbn. intros d d' [[iht ihb] hd]. obind_inv.
        rw (iht _ [] _ ha0) /= (ihb _ [] _ ha1) //. }
      cbn. rw nl_mkApps //.
    - (* tCoFix *)
      obind_inv. apply map_option_out_map_Some in ha.
      rw length_map.
      rw (map_option_out_map_All2_nl _ _ (map_def_anon nl nl) _ a).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
        cbn. intros d d' [[iht ihb] hd]. obind_inv.
        rw (iht _ [] _ ha0) /= (ihb _ [] _ ha1) //. }
      cbn. rw nl_mkApps //.
    - (* tPrim *)
      destruct p as [? []]; cbn in h |- *; obind_inv; try (rw nl_mkApps; reflexivity).
      destruct X as [hty [hdef hval]].
      rw (hty _ [] _ ha0) /= (hdef _ [] _ ha1) /=.
      rw (map_option_out_map_All2_nl _ _ nl _ a3); [list_nl hval ha2|].
      cbn. rw nl_mkApps //.
    - (* tUp *)
      obind_inv. rw (IHt _ [] _ ha) /= nl_mkApps //.
    - (* tUpA *)
      obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= nl_mkApps //.
    - injection h as <-. rw nl_mkApps //.
    - (* tStr *)
      obind_inv. rw (IHt _ [] _ ha) /= nl_mkApps //.
  Qed.
End AbstractNL.

Lemma abstract_nl_list nloc nfix l l' :
  map_option_out (map (abstract nloc nfix 0 no_call 0 []) l) = Some l' ->
  map_option_out (map (abstract nloc nfix 0 no_call 0 []) (map nl l)) = Some (map nl l').
Proof.
  intros h. apply map_option_out_map_Some in h.
  rw map_map. apply map_option_out_map_All2. eapply All2_impl; [exact h|].
  cbn. intros x y hx.
  exact (abstract_nl nloc nfix 0 no_call no_call
    (fun _ _ _ _ (h : no_call _ _ _ = Some _) => match h with eq_refl => I end) x 0 [] y hx).
Qed.

(** ** Induction hypotheses *)

Definition nl_ih (e : ih_entry) : ih_entry :=
  {| ih_pos := e.(ih_pos); ih_def := e.(ih_def);
     ih_tele := nlctx e.(ih_tele); ih_sort := e.(ih_sort);
     ih_body := nl e.(ih_body);
     ih_idx := map nl e.(ih_idx); ih_ysort := e.(ih_ysort) |}.

Lemma ih_entry_for_nl npars nidx nB m q Δ sI iT args' k' sh :
  ih_entry_for npars nidx nB m q (nlctx Δ) sI (nl iT) (map nl args')
    k' (nl_shape sh) =
  nl_ih (ih_entry_for npars nidx nB m q Δ sI iT args' k' sh).
Proof.
  rw /ih_entry_for /nl_ih /nl_shape /= !nlctx_length. f_equal.
  - rw nlctx_lift_context //.
  - rw nl_subst nl_lift. f_equal. cbn [map]. f_equal.
    + rw nl_mkApps nl_app_spine nlctx_lift_context /= /to_extended_list map_nl_to_extended_list_k.
      rw -(nlctx_lift_context (m + 1 + q)) to_extended_list_k_nlctx.
      rw ?nl_lift. f_equal.
    + rw map_rev -map_skipn !map_map. f_equal. apply map_ext => x. rw nl_lift //.
  - rw -map_skipn !map_map. apply map_ext => x. rw nl_lift //.
Qed.

Lemma ih_entries_for_nl npars nidx nB m ind' Δ sI iT args' l k' q :
  ih_entries_for npars nidx nB m ind' (nlctx Δ) sI (nl iT) (map nl args')
    k' (map nl_shape l) q =
  map nl_ih (ih_entries_for npars nidx nB m ind' Δ sI iT args' k' l q).
Proof.
  induction l in k', q |- *; [reflexivity|]. cbn [map ih_entries_for].
  cbn [nl_shape fs_ind]. destruct (fs_ind a == ind'); [|apply IHl].
  cbn [map]. rw IHl ih_entry_for_nl //.
Qed.

Lemma ih_entries_at_nl kn npars nidx nB m q dd decl shapes l :
  ih_entries_at kn npars shapes nidx nB m q dd decl = Some l ->
  ih_entries_at kn npars (map nl_shape shapes) nidx nB m q (map_decl_anon nl dd)
    (map_decl_anon nl decl) = Some (map nl_ih l).
Proof.
  rw /ih_entries_at. cbn [map_decl_anon decl_body decl_type].
  destruct (decl_body dd); [intros [= <-]; reflexivity|]. cbn [option_map].
  rw decompose_prods_nl.
  destruct (decompose_prods (decl_type dd) sProp) as [[Δd Td] sd].
  destruct Td; try (intros [= <-]; reflexivity); cbn [nl]; try (intros [= <-]; reflexivity).
  destruct (kn == _); [|intros [= <-]; reflexivity].
  destruct (strip_prods_s #|Δd| (decl_type decl) sProp) as [[[Δ T0] sI0]|] eqn:es; [|discriminate].
  rw nlctx_length (strip_prods_s_nl _ _ _ _ _ _ es) strip_up_s_nl.
  destruct (strip_up_s T0 sI0) as [T1 sI].
  destruct T1; try discriminate. cbn [nl].
  destruct forallb eqn:hf; [|discriminate]. intros [= <-].
  rw forallb_map length_map. cbn [nl_shape fs_ind fs_nidx]. rw hf.
  f_equal. apply ih_entries_for_nl.
Qed.

Lemma ih_entries_from_nl kn npars nidx nB brctx shapes dctx :
  forall m q l, #|brctx| = m + #|dctx| ->
  ih_entries_from kn npars shapes nidx nB brctx m dctx q = Some l ->
  ih_entries_from kn npars (map nl_shape shapes) nidx nB (nlctx brctx) m (nlctx dctx) q =
  Some (map nl_ih l).
Proof.
  induction dctx as [|dd dctx IH]; intros m q l hm; cbn.
  - intros [= <-]. reflexivity.
  - intros h. apply obind_Some in h as [outer [ho h]].
    apply obind_Some in h as [here [hh [= <-]]].
    change (map (map_decl_anon nl) dctx) with (nlctx dctx).
    rw (IH (S m) q outer) //; [cbn in hm; lia|]. cbn [obind].
    rw /nlctx nth_error_map.
    destruct (nth_error brctx m) as [d|] eqn:hd; cbn [option_map]; cycle 1.
    { apply nth_error_None in hd. cbn in hm. lia. }
    rw length_map.
    rw (ih_entries_at_nl _ _ _ _ _ _ _ d _ _ hh) /=. rw map_app //.
Qed.

Lemma forallb_scod_nl (l : list app_annot) (s : sort) :
  forallb (fun a => Sort.is_propositional (aa_scod a) == Sort.is_propositional s)
    (map (map_annot_anon nl) l) =
  forallb (fun a => Sort.is_propositional (aa_scod a) == Sort.is_propositional s) l.
Proof. rw forallb_map //. Qed.

Lemma map_aa_arg_nl (l : list app_annot) : map aa_arg (map (map_annot_anon nl) l) = map nl (map aa_arg l).
Proof. rw !map_map //. Qed.

Lemma find_ih_nl k nih m k' spine idx bargs rest l q t :
  find_ih k nih m k' spine idx bargs rest l q = Some t ->
  find_ih k nih m k' (map (map_annot_anon nl) spine) (map nl idx)
    (map (map_annot_anon nl) bargs) (map (map_annot_anon nl) rest)
    (map nl_ih l) q = Some (nl t).
Proof.
  induction l in q |- *; cbn [find_ih map]; [discriminate|].
  cbn [nl_ih ih_pos ih_def ih_tele ih_idx ih_sort ih_ysort].
  destruct ((ih_pos a =? m) && (ih_def a =? k')); [|apply IHl].
  destruct ((#|bargs| =? #|ih_tele a|) && _ && _ && _) eqn:hc; [|discriminate].
  move/andP: hc => [/andP [/andP [hn hidx] hsp] hba].
  rw length_map nlctx_length hn !forallb_scod_nl hsp hba.
  rw (_ : (map nl idx == _) = true); [|cbn [andb]].
  { rw (eqb_eq _ _ hidx) !map_map. apply/eqb_spec. apply map_ext => x.
    rw nl_subst nl_lift map_rev map_map //. }
  intros [= <-]. f_equal. rw nl_mkApps. f_equal.
  rw map_app nl_app_spine nlctx_lift_context nl_lift map_aa_arg_nl //.
Qed.

Lemma branch_call_nl nB nF nR nI nIs ihs k k' stk t :
  branch_call nB nF nR nI nIs ihs k k' stk = Some t ->
  branch_call nB nF nR nI nIs (map nl_ih ihs) k k' (map (map_annot_anon nl) stk) =
  Some (nl t).
Proof.
  rw /branch_call !length_map.
  set (nI' := nth k' nIs 0).
  destruct (#|stk| <=? nF + nI'); [discriminate|].
  set (fo := forallb _ (seq 0 nF)). destruct fo eqn:hfo; cbn [negb]; [|discriminate].
  rw (_ : forallb _ (seq 0 nF) = true).
  { apply forallb_forall. intros m hm.
    have := proj1 (forallb_forall _ _) hfo m hm.
    rw nth_error_map. destruct (nth_error stk m) as [a|]; cbn; [|discriminate].
    intros ea. exact (eqb_nl _ _ ea). }
  cbn [negb]. rw nth_error_map.
  destruct (nth_error stk (nF + nI')) as [r|]; cbn [option_map]; [|discriminate].
  destruct (decompose_app (aa_arg r)) as [hd bargs] eqn:hdec.
  destruct hd; try discriminate.
  have hra := decompose_app_inv hdec.
  destruct (_ && _) eqn:hrange; [|discriminate].
  intros h.
  change (aa_arg (map_annot_anon nl r)) with (nl (aa_arg r)).
  rw hra nl_mkApps. cbn [nl].
  rw decompose_app_mkApps // hrange -map_skipn !firstn_map !map_map.
  have h' := find_ih_nl _ _ _ _ _ _ _ _ _ _ _ h. rw !map_map map_skipn in h'. exact h'.
Qed.

Lemma ih_context_nl brctx ihs :
  ih_context (nlctx brctx) (map nl_ih ihs) = nlctx (ih_context brctx ihs).
Proof.
  rw /ih_context /nlctx map_rev !map_map.
  f_equal. apply map_ext => e.
  rw nth_error_map. cbn [nl_ih ih_pos].
  rw /ih_decl /ih_type /vass /map_decl_anon /=.
  rw it_sort_of_prod_nlctx nl_it_mkProd_or_LetIn.
  destruct (nth_error brctx (ih_pos e)); reflexivity.
Qed.

(** ** Case contexts and branch types *)

Lemma case_predicate_context_gen_nl ind m i ps u L :
  case_predicate_context_gen ind (nl_mutual_inductive_body m) (nl_one_inductive_body i)
    (map nl ps) u (map anonymize L) =
  nlctx (case_predicate_context_gen ind m i ps u L).
Proof.
  rw /case_predicate_context_gen nlctx_map2_set_binder_name.
  destruct L as [|a L]; [reflexivity|].
  rw /pre_case_predicate_context_gen /inst_case_context /ind_predicate_context.
  cbn [ind_params ind_indices nl_mutual_inductive_body nl_one_inductive_body ind_universes].
  rw !subst_instance_context_cons !subst_context_snoc /=. f_equal.
  - rw /set_binder_name /subst_decl /map_decl /map_decl_anon /=. f_equal.
    f_equal.
    rw (_ : forall s k l, map nl (map (subst s k) (map (subst_instance_constr u) l)) =
                          map (subst (map nl s) k) (map (subst_instance_constr u) (map nl l))).
    { intros s k l. rw !map_map. apply map_ext => x. rw nl_subst nl_subst_instance //. }
    rw /to_extended_list map_nl_to_extended_list_k map_rev.
    rw -nlctx_expand_lets_ctx (_ : @nil context_decl = nlctx []) // nlctx_smash_context /app_context -nlctx_app.
    rw to_extended_list_k_nlctx. f_equal. f_equal. len; reflexivity.
  - rw nlctx_subst_context nlctx_subst_instance nlctx_expand_lets_ctx map_rev //.
Qed.

Lemma case_predicate_context_nl ind m i p :
  case_predicate_context ind (nl_mutual_inductive_body m) (nl_one_inductive_body i) (nl_predicate nl p) =
  nlctx (case_predicate_context ind m i p).
Proof.
  rw /case_predicate_context -case_predicate_context_gen_nl /=. f_equal.
  rw /forget_types !map_map //.
Qed.

Lemma case_branch_context_gen_nl ind m cdecl ps u L :
  case_branch_context_gen ind (nl_mutual_inductive_body m) (map nl ps) u (map anonymize L)
    (nl_constructor_body cdecl) =
  nlctx (case_branch_context_gen ind m ps u L cdecl).
Proof.
  rw /case_branch_context_gen nlctx_map2_set_binder_name. f_equal.
  rw /pre_case_branch_context_gen nlctx_inst_case_context /cstr_branch_context nlctx_expand_lets_ctx //.
Qed.

Lemma case_branch_type_gen_nl ind m idecl ps u ps' pctx bctx ptm c cdecl :
  case_branch_type_gen ind (nl_mutual_inductive_body m) (nl_one_inductive_body idecl)
    (map nl ps) u ps' (map anonymize pctx) (map anonymize bctx) (nl ptm) c
    (nl_constructor_body cdecl) =
  (nlctx (case_branch_type_gen ind m idecl ps u ps' pctx bctx ptm c cdecl).1,
   nl (case_branch_type_gen ind m idecl ps u ps' pctx bctx ptm c cdecl).2).
Proof.
  rw /case_branch_type_gen /=. f_equal.
  - apply case_branch_context_gen_nl.
  - rw nl_mkApps nl_lift nl_app_spine nlctx_lift_context case_predicate_context_gen_nl /= !length_map.
    f_equal. f_equal. rw map_app /=. f_equal.
    + rw !map_map. apply map_ext => x.
      rw nl_subst nl_expand_lets_k nl_subst_instance map_rev nlctx_subst_instance //.
    + f_equal. f_equal. rw map_app !map_map. f_equal.
      * apply map_ext => x. rw nl_lift //.
      * rw /to_extended_list map_nl_to_extended_list_k to_extended_list_k_nlctx //.
Qed.

Lemma case_branch_type_nl ind m idecl p br ptm c cdecl :
  case_branch_type ind (nl_mutual_inductive_body m) (nl_one_inductive_body idecl)
    (nl_predicate nl p) (nl_branch nl br) (nl ptm) c (nl_constructor_body cdecl) =
  (nlctx (case_branch_type ind m idecl p br ptm c cdecl).1,
   nl (case_branch_type ind m idecl p br ptm c cdecl).2).
Proof.
  rw /case_branch_type -case_branch_type_gen_nl /= !forget_types_nlctx //.
Qed.

Lemma nl_motive predctx p :
  nl (motive predctx p) = motive (nlctx predctx) (nl_predicate nl p).
Proof. rw /motive nl_it_mkLambda_or_LetIn //. Qed.

(** ** Obligations *)

Definition nl_ob (ob : fix_obligation) : fix_obligation :=
  {| ob_ctx := nlctx ob.(ob_ctx); ob_term := nl ob.(ob_term);
     ob_type := nl ob.(ob_type); ob_sort := ob.(ob_sort) |}.

Lemma branch_obligation_nl kn mdecl idecl nfix shapes sh p' c cdecl br ob :
  branch_obligation kn mdecl idecl nfix shapes sh p' c cdecl br = Some ob ->
  branch_obligation kn (nl_mutual_inductive_body mdecl) (nl_one_inductive_body idecl) nfix
    (map nl_shape shapes) (nl_shape sh) (nl_predicate nl p') c (nl_constructor_body cdecl)
    (nl_branch nl br) = Some (nl_ob ob).
Proof.
  rw /branch_obligation. cbn [nl_shape fs_ind fs_tele fs_rest fs_nidx fs_nfixed fs_nup].
  rw case_predicate_context_nl -nl_motive case_branch_type_nl.
  set (ind := fs_ind sh).
  destruct (case_branch_type ind mdecl idecl p' br _ c cdecl) as [brctx bty] eqn:ecbt.
  cbn [fst snd].
  rw (_ : bcontext (nl_branch nl br) = nlctx (bcontext br)) //.
  rw (_ : cstr_args (nl_constructor_body cdecl) = nlctx (cstr_args cdecl)) //.
  rw !nlctx_length.
  destruct (#|bcontext br| =? #|cstr_args cdecl|) eqn:hlen; [|discriminate].
  have hnB : #|bcontext br| = #|cstr_args cdecl| by now apply Nat.eqb_eq.
  have hbr : #|brctx| = #|cstr_args cdecl|.
  { have e := f_equal fst ecbt. rw case_branch_type_fst in e. cbn in e.
    rw -e /case_branch_context /case_branch_context_gen map2_length.
    - rw /forget_types length_map /pre_case_branch_context_gen. len. exact hnB.
    - rw /forget_types length_map /pre_case_branch_context_gen. len. exact hnB. }
  intros h. apply obind_Some in h as [ihs [hihs h]].
  apply obind_Some in h as [t [ht [= <-]]].
  rw (_ : map fs_nidx (map nl_shape shapes) = map fs_nidx shapes); [rw map_map //|].
  rw /ih_entries (ih_entries_from_nl _ _ _ _ _ _ _ 0 0 ihs) //.
  cbn [obind]. rw length_map.
  have ht' := abstract_nl (#|cstr_args cdecl| + (#|fs_rest sh| + #|fs_tele sh|)) nfix #|ihs|
    (branch_call #|cstr_args cdecl| (fs_nfixed sh) #|fs_rest sh| (fs_nidx sh) (map fs_nidx shapes) ihs)
    (branch_call #|cstr_args cdecl| (fs_nfixed sh) #|fs_rest sh| (fs_nidx sh) (map fs_nidx shapes)
       (map nl_ih ihs))
    (fun k k' stk t h => branch_call_nl _ _ _ _ _ _ k k' stk t h) _ 0 [] t ht.
  cbn [map] in ht'. rw ht'. cbn [obind]. rw /nl_ob /=. f_equal. f_equal.
  - rw ih_context_nl !nlctx_app //.
  - rw nl_lift //.
Qed.

Lemma combine_map_nl {A B C D} (f : A -> C) (g : B -> D) (l : list A) (l' : list B) :
  combine (map f l) (map g l') = map (fun '(a, b) => (f a, g b)) (combine l l').
Proof. induction l in l' |- *; destruct l'; cbn; auto. rw IHl //. Qed.

Lemma map_option_out_mapi_nl {A B C D} (f : nat -> A -> option B) (g : nat -> C -> option D)
    (h : A -> C) (k : B -> D) (l : list A) n out :
  (forall i x y, f (n + i) x = Some y -> g (n + i) (h x) = Some (k y)) ->
  map_option_out (mapi_rec f l n) = Some out ->
  map_option_out (mapi_rec g (map h l) n) = Some (map k out).
Proof.
  induction l in n, out |- *; cbn; intros hfg.
  - intros [= <-]. reflexivity.
  - destruct (f n a) eqn:e; [|discriminate].
    destruct (map_option_out (mapi_rec f l (S n))) eqn:e'; [|discriminate].
    intros [= <-].
    have hg := hfg 0 a b. rw Nat.add_0_r in hg. rw (hg e).
    rw (IHl (S n) l0) //.
    intros i x y hf. have hh := hfg (S i) x y. rw -Nat.add_succ_comm in hh. now apply hh.
Qed.

Lemma nl_motive_return nidx nrest t :
  nl (motive_return nidx nrest t) = motive_return nidx nrest (nl t).
Proof.
  rw /motive_return nl_subst nl_lift. f_equal.
  rw map_app !map_map //.
Qed.

Lemma wf_predicateb_nl mdecl idecl p :
  wf_predicateb (nl_mutual_inductive_body mdecl) (nl_one_inductive_body idecl) (nl_predicate nl p) =
  wf_predicateb mdecl idecl p.
Proof.
  rw /wf_predicateb.
  rw (_ : pparams (nl_predicate nl p) = map nl (pparams p)) // length_map.
  rw (_ : pcontext (nl_predicate nl p) = nlctx (pcontext p)) // forget_types_nlctx.
  f_equal.
  destruct (forget_types (pcontext p)) as [|a L]; [reflexivity|].
  cbn [map forallb2]. f_equal.
  apply (forallb2_anon_nlctx L (ind_indices idecl)).
Qed.

Lemma wf_branchesb_nl idecl brs :
  wf_branchesb (nl_one_inductive_body idecl) (map (nl_branch nl) brs) = wf_branchesb idecl brs.
Proof.
  rw /wf_branchesb /=. generalize (ind_ctors idecl).
  induction brs; intros []; cbn; auto. rw IHbrs. f_equal.
  rw /wf_branchb.
  rw map_map (_ : map _ (bcontext a) = map anonymize (forget_types (bcontext a))); [rw /forget_types map_map //|].
  apply forallb2_anon_nlctx.
Qed.

Lemma def_obligations_nl kn mdecl nfix shapes sh obs :
  def_obligations kn mdecl nfix shapes sh = Some obs ->
  def_obligations kn (nl_mutual_inductive_body mdecl) nfix (map nl_shape shapes) (nl_shape sh) =
  Some (map nl_ob obs).
Proof.
  rw /def_obligations. cbn [nl_shape fs_ind fs_p fs_brs fs_tele fs_rest].
  rw (_ : ind_bodies (nl_mutual_inductive_body mdecl) = map nl_one_inductive_body (ind_bodies mdecl)) //.
  rw nth_error_map.
  destruct (nth_error (ind_bodies mdecl) _) as [idecl|]; cbn [obind option_map]; [|discriminate].
  destruct (match ind_kelim idecl with Some _ => true | None => false end &&
            wf_predicateb mdecl idecl (fs_p sh) && wf_branchesb idecl (fs_brs sh)) eqn:hc;
    [|discriminate].
  rw wf_predicateb_nl wf_branchesb_nl.
  rw (_ : ind_kelim (nl_one_inductive_body idecl) = ind_kelim idecl) // hc !nlctx_length.
  intros h. apply obind_Some in h as [pars [hpars h]].
  apply obind_Some in h as [inds [hinds h]].
  cbn [nl_predicate pparams pindices preturn pcontext psort puinst].
  rw (abstract_nl_list _ _ _ _ hpars) /= (abstract_nl_list _ _ _ _ hinds) /=.
  destruct ((pars == fs_pars sh) && _ && _ && _) eqn:hk in h; [|discriminate].
  move/andP: hk => [/andP [/andP [hp hu] hn] hs].
  rw (eqb_map_nl _ _ hp) hu hn hs /=.
  rw -nl_motive_return.
  rw combine_map_nl.
  eapply (map_option_out_mapi_nl _ _ (fun '(a, b) => (nl_constructor_body a, nl_branch nl b)) _ _ 0 obs);
    [|exact h].
  intros i [cdecl br] ob hb. cbn [Nat.add].
  exact (branch_obligation_nl _ _ _ _ _ _ _ _ _ _ _ hb).
Qed.

Lemma uniform_block_nl sh rest :
  uniform_block sh rest -> uniform_block (nl_shape sh) (map nl_shape rest).
Proof.
  intros hu. rw /uniform_block forallb_map.
  eapply All_forallb, All_impl; [eapply forallb_All; exact hu|].
  cbn. intros x h. move/andP: h => [/andP [h1 h2] h3].
  rw /nl_shape /= h1 h2 (eqb_map_nl _ _ h3) //.
Qed.

Theorem fix_obligations_lk_nl lk mfix obs :
  fix_obligations_lk lk mfix = Some obs ->
  fix_obligations_lk (nl_lookup lk) (map (map_def_anon nl nl) mfix) = Some (map nl_ob obs).
Proof.
  rw /fix_obligations_lk. intros h.
  apply obind_Some in h as [shapes [hs h]].
  have hall := map_option_out_map_Some _ _ _ hs.
  rw map_map (map_option_out_map_All2 _ nl_shape mfix shapes).
  { eapply All2_impl; [exact hall|]. cbn. intros d sh hd. now apply def_shape_lk_nl. }
  cbn [obind]. destruct shapes as [|sh rest]; [discriminate|]. cbn [map].
  destruct forallb eqn:hf; [|discriminate].
  rw forallb_map. cbn [nl_shape fs_ind fs_fixed].
  rw (_ : forallb _ rest = true).
  { eapply All_forallb, All_impl; [eapply forallb_All; exact hf|]. cbn. intros sh'.
    intros hx. move/andP: hx => [h1 h2]. rw h1 /=. rw (eqb_eq _ _ h2) eqb_refl //. }
  destruct uniform_block eqn:hu in h; [|discriminate].
  rw (uniform_block_nl _ _ hu) /nl_lookup.
  destruct (lk _) as [mdecl|] eqn:hl; try discriminate. cbn [option_map].
  destruct recargs_prefix_ok eqn:hra in h; [|discriminate].
  change (fs_nup (nl_shape sh)) with (fs_nup sh). rw recargs_prefix_ok_nl hra.
  apply obind_Some in h as [obss [hobss [= <-]]].
  rw length_map -!map_cons map_map (map_option_out_map_All2 _ (map nl_ob) _ obss).
  2:{ cbn [obind]. now rw concat_map. }
  apply map_option_out_map_Some in hobss.
  eapply All2_impl; [exact hobss|]. cbn. intros sh' ob' ho. rw -map_cons.
  now apply def_obligations_nl.
Qed.
