(* Distributed under the terms of the MIT license. *)
(** * Positivity reduction ignores annotations

    [annotation_skeleton] keeps the computational structure of a term, its
    binders and the names that bind them, and replaces every cache by a closed
    placeholder. This covers reconstruction that changes only hidden caches;
    eta expansion requires a separate computational simulation.

    Positivity reduction reads no cache, which is what makes it act alike on
    two terms with the same skeleton: [skeleton_step_simulation] matches each
    step of one by a step of the other, to reducts that again share a
    skeleton. A step also never creates a free variable
    ([positivity_step_closed]), because the declarations it reads are asked
    to be closed. Together these transport positivity across reconstructed
    annotations, reduction included. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICClosed PCUICCases PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition erased_context (Γ : context) : context :=
  map (fun d => vass d.(decl_name) Sort.type0 (tSort Sort.type0)) Γ.

(** Keep computational nodes and their binding structure, replacing caches
    with closed placeholders. Inductive applications retain their saturation. *)
Fixpoint annotation_skeleton (t : term) : term :=
  match t with
  | tRel n => tRel n
  | tVar n => tVar n
  | tEvar n args => tEvar n (map annotation_skeleton args)
  | tSort s => tSort s
  | tProd na _ _ A B => tProd na Sort.type0 Sort.type0 (annotation_skeleton A) (annotation_skeleton B)
  | tLambda na _ _ A _ b => tLambda na Sort.type0 Sort.type0 (annotation_skeleton A) (tSort Sort.type0) (annotation_skeleton b)
  | tLetIn na _ b A t _ => tLetIn na Sort.type0 (annotation_skeleton b) (annotation_skeleton A) (annotation_skeleton t) (tSort Sort.type0)
  | tApp _ _ _ _ _ f a => tApp {| binder_name := nAnon; binder_relevance := Relevant |} Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (annotation_skeleton f) (annotation_skeleton a)
  | tConst c u => tConst c u
  | tInd ind u args => tInd ind u (map annotation_skeleton args)
  | tConstruct ind k u args => tConstruct ind k u (map annotation_skeleton args)
  | tCase ci p c brs => tCase ci
      {| puinst := p.(puinst); psort := Sort.type0;
         pparams := map annotation_skeleton p.(pparams); pindices := [];
         pcontext := erased_context p.(pcontext); preturn := annotation_skeleton p.(preturn) |}
      (annotation_skeleton c)
      (map (fun b => {| bcontext := erased_context b.(bcontext); bbody := annotation_skeleton b.(bbody) |}) brs)
  | tProj p _ _ _ c => tProj p Instance.empty [] Sort.type0 (annotation_skeleton c)
  | tFix ds i => tFix (map (map_def_su (fun _ => Sort.type0) annotation_skeleton annotation_skeleton) ds) i
  | tCoFix ds i => tCoFix (map (map_def_su (fun _ => Sort.type0) annotation_skeleton annotation_skeleton) ds) i
  | tPrim p => tPrim (map_prim annotation_skeleton p)
  end.

Lemma annotation_skeleton_occurrence kn t :
  no_ind_occ kn (annotation_skeleton t) = no_ind_occ kn t.
Proof.
  induction t using term_forall_list_ind; cbn in *; autorewrite with map;
    unfold test_def, map_def_su in *; cbn in *; solve_all; try easy;
    repeat progress (f_equal; solve_all).
Qed.

Lemma annotation_skeleton_lift t n k :
  annotation_skeleton (lift n k t) = lift n k (annotation_skeleton t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Lemma annotation_skeleton_subst t σ k :
  annotation_skeleton (subst σ k t) = subst (map annotation_skeleton σ) k (annotation_skeleton t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; try (repeat progress (f_equal; solve_all)).
  destruct (Nat.leb k n); cbn; [|reflexivity].
  rw nth_error_map. destruct (nth_error σ (n - k)); cbn; [now rw annotation_skeleton_lift|reflexivity].
Qed.

Definition same_computational_annotations t t' := annotation_skeleton t = annotation_skeleton t'.

Lemma same_annotations_occurrence kn t t' (same : same_computational_annotations t t') :
  no_ind_occ kn t = no_ind_occ kn t'.
Proof. rw -(annotation_skeleton_occurrence kn t) -(annotation_skeleton_occurrence kn t'). exact (f_equal (no_ind_occ kn) same). Qed.

Lemma same_annotations_subst σ τ k t t'
    (values : map annotation_skeleton σ = map annotation_skeleton τ)
    (same : same_computational_annotations t t') :
  same_computational_annotations (subst σ k t) (subst τ k t').
Proof. unfold same_computational_annotations in *. now rw !annotation_skeleton_subst values same. Qed.

Lemma same_annotations_arguments kn Γ Γ' args args'
    (same : map annotation_skeleton args = map annotation_skeleton args')
    (closed : forallb (closedn #|Γ'|) args')
    (absent : All (no_block_occ kn Γ) args) :
  All (no_block_occ kn Γ') args'.
Proof.
  induction absent in args', same, closed |- *; destruct args'; cbn in same; try discriminate.
  - constructor.
  - injection same as head tail. cbn in closed. move/andP: closed=> [hc ht].
    constructor; [|now apply IHabsent].
    unfold no_block_occ in *. move/andP: p=> [_ ha]. apply/andP. split; [exact hc|].
    now rw -(same_annotations_occurrence kn _ _ head).
Qed.

Lemma same_annotations_block_absence kn Γ Γ' t t'
    (same : same_computational_annotations t t')
    (closed : closedn #|Γ'| t') (absent : no_block_occ kn Γ t) :
  no_block_occ kn Γ' t'.
Proof.
  unfold no_block_occ in *. move/andP: absent=> [_ occurrence].
  apply/andP; split; [exact closed|].
  now rw -(same_annotations_occurrence kn t t' same).
Qed.

(** ** Skeletons of spines, recursive blocks and iota reducts *)

Definition skeleton_annot (a : app_annot) : app_annot :=
  mk_app_annot {| binder_name := nAnon; binder_relevance := Relevant |} Sort.type0 Sort.type0
    (tSort Sort.type0) (tSort Sort.type0) (annotation_skeleton a.(aa_arg)).

Definition skeleton_def : def sort term -> def sort term :=
  map_def_su (fun _ : sort => Sort.type0) annotation_skeleton annotation_skeleton.

Lemma skeleton_mkApps f args :
  annotation_skeleton (mkApps f args) = mkApps (annotation_skeleton f) (map skeleton_annot args).
Proof. induction args in f |- *; [reflexivity|]. cbn. rw IHargs. reflexivity. Qed.

Lemma skeleton_isApp t : isApp (annotation_skeleton t) = isApp t.
Proof. destruct t; reflexivity. Qed.

Lemma skeleton_annot_arg a : aa_arg (skeleton_annot a) = annotation_skeleton (aa_arg a).
Proof. reflexivity. Qed.

(** A term whose skeleton is a spine is a spine with the same skeletons. *)
Lemma skeleton_spine t' h sargs :
  annotation_skeleton t' = mkApps h sargs -> isApp h = false ->
  ∑ f args, (t' = mkApps f args) × (annotation_skeleton f = h) × (map skeleton_annot args = sargs).
Proof.
  revert t'. induction sargs as [|x sargs IH] using rev_ind; intros t' same nonapp.
  - exists t', []. repeat split. exact same.
  - rw mkApps_app in same. cbn in same.
    destruct t'; cbn in same; try discriminate.
    injection same as ename esdom escod edom ecod ef earg.
    destruct (IH t'3 ef nonapp) as [f [args [shape [head spine]]]].
    exists f, (args ++ [mk_app_annot na sA sB t'1 t'2 t'4]). repeat split.
    + rw mkApps_app shape. reflexivity.
    + exact head.
    + rw map_app spine. cbn. f_equal. f_equal. destruct x; cbn in *. subst. reflexivity.
Qed.

Lemma skeleton_def_rarg d : rarg (skeleton_def d) = rarg d.
Proof. reflexivity. Qed.

Lemma skeleton_fix_subst m1 m2 :
  map skeleton_def m1 = map skeleton_def m2 ->
  map annotation_skeleton (fix_subst m1) = map annotation_skeleton (fix_subst m2).
Proof.
  intros same. unfold fix_subst.
  assert (count : #|m1| = #|m2|) by (rw -(length_map skeleton_def m1) same length_map; reflexivity).
  rw count. generalize #|m2| as n. induction n; [reflexivity|].
  cbn. rw IHn. f_equal. cbn. fold skeleton_def. now rw same.
Qed.

Lemma skeleton_cofix_subst m1 m2 :
  map skeleton_def m1 = map skeleton_def m2 ->
  map annotation_skeleton (cofix_subst m1) = map annotation_skeleton (cofix_subst m2).
Proof.
  intros same. unfold cofix_subst.
  assert (count : #|m1| = #|m2|) by (rw -(length_map skeleton_def m1) same length_map; reflexivity).
  rw count. generalize #|m2| as n. induction n; [reflexivity|].
  cbn. rw IHn. f_equal. cbn. fold skeleton_def. now rw same.
Qed.

Lemma skeleton_nth_def m1 m2 idx d :
  map skeleton_def m1 = map skeleton_def m2 -> nth_error m1 idx = Some d ->
  ∑ d', (nth_error m2 idx = Some d') × (skeleton_def d = skeleton_def d').
Proof.
  intros same found.
  assert (mapped : nth_error (map skeleton_def m2) idx = Some (skeleton_def d))
    by (rw -same nth_error_map found; reflexivity).
  rw nth_error_map in mapped.
  destruct (nth_error m2 idx) as [d'|]; cbn in mapped; [|discriminate].
  exists d'. split; [reflexivity|congruence].
Qed.

Lemma skeleton_unfold_fix m1 m2 idx narg fn :
  map skeleton_def m1 = map skeleton_def m2 -> unfold_fix m1 idx = Some (narg, fn) ->
  ∑ fn', (unfold_fix m2 idx = Some (narg, fn')) × (annotation_skeleton fn = annotation_skeleton fn').
Proof.
  intros same. unfold unfold_fix.
  destruct (nth_error m1 idx) as [d|] eqn:found; [|discriminate]. intros e. injection e as <- <-.
  destruct (skeleton_nth_def m1 m2 idx d same found) as [d' [found' sd]].
  rw found'. eexists. split.
  - f_equal. f_equal. symmetry. exact (f_equal rarg sd).
  - rw !annotation_skeleton_subst (skeleton_fix_subst m1 m2 same).
    f_equal. exact (f_equal dbody sd).
Qed.

Lemma skeleton_telescope_binder k t :
  telescope_binder k (annotation_skeleton t) = telescope_binder k t.
Proof.
  induction t in k |- *; cbn; try reflexivity.
  - destruct k; [reflexivity|apply IHt2].
  - apply IHt3.
Qed.

(** The skeleton keeps the binders of a fixpoint's declared type, so the
    relevance of its recursive argument. *)
Lemma skeleton_fix_argument_relevance m1 m2 idx :
  map skeleton_def m1 = map skeleton_def m2 ->
  fix_recursive_relevance m1 idx = fix_recursive_relevance m2 idx.
Proof.
  intros same. unfold fix_recursive_relevance.
  pose proof (f_equal (fun l => nth_error l idx) same) as mapped. cbn in mapped.
  rw !nth_error_map in mapped.
  destruct (nth_error m1 idx) as [d|], (nth_error m2 idx) as [d'|];
    cbn in mapped; try discriminate; [|reflexivity].
  injection mapped as _ et _ er.
  rw -(skeleton_telescope_binder _ d.(dtype)) -(skeleton_telescope_binder _ d'.(dtype)) er et.
  reflexivity.
Qed.

Lemma skeleton_unfold_cofix m1 m2 idx narg fn :
  map skeleton_def m1 = map skeleton_def m2 -> unfold_cofix m1 idx = Some (narg, fn) ->
  ∑ fn', (unfold_cofix m2 idx = Some (narg, fn')) × (annotation_skeleton fn = annotation_skeleton fn').
Proof.
  intros same. unfold unfold_cofix.
  destruct (nth_error m1 idx) as [d|] eqn:found; [|discriminate]. intros e. injection e as <- <-.
  destruct (skeleton_nth_def m1 m2 idx d same found) as [d' [found' sd]].
  rw found'. eexists. split.
  - f_equal. f_equal. symmetry. exact (f_equal rarg sd).
  - rw !annotation_skeleton_subst (skeleton_cofix_subst m1 m2 same).
    f_equal. exact (f_equal dbody sd).
Qed.

Lemma skeleton_isConstruct_app t : isConstruct_app (annotation_skeleton t) = isConstruct_app t.
Proof. destruct t; reflexivity. Qed.

Lemma skeleton_is_constructor n args args' :
  map annotation_skeleton args = map annotation_skeleton args' ->
  is_constructor n args = is_constructor n args'.
Proof.
  intros same. unfold is_constructor.
  pose proof (f_equal (fun l => nth_error l n) same) as e. cbn in e. rw !nth_error_map in e.
  destruct (nth_error args n) as [a|], (nth_error args' n) as [a'|]; cbn in e; try discriminate;
    [|reflexivity].
  injection e as e. now rw -skeleton_isConstruct_app e skeleton_isConstruct_app.
Qed.

Lemma skeleton_decompose_app t :
  decompose_app (annotation_skeleton t) =
  (annotation_skeleton (fst (decompose_app t)), map skeleton_annot (snd (decompose_app t))).
Proof.
  destruct (decompose_app t) as [h args] eqn:e. cbn.
  pose proof (decompose_app_notApp _ _ _ e) as nonapp.
  apply decompose_app_inv in e. subst t. rw skeleton_mkApps.
  apply decompose_app_mkApps. now rw skeleton_isApp nonapp.
Qed.

Lemma skeleton_fix_spine t : fix_spine (annotation_skeleton t) = fix_spine t.
Proof.
  unfold fix_spine. rw skeleton_decompose_app. cbn.
  destruct (fst (decompose_app t)); reflexivity.
Qed.

Definition skeleton_context (Γ : context) : context := map_context annotation_skeleton Γ.

Lemma skeleton_extended_subst Γ k :
  map annotation_skeleton (extended_subst Γ k) = extended_subst (skeleton_context Γ) k.
Proof.
  induction Γ as [|[na [b|] ty] Γ IH] in k |- *; [reflexivity| |].
  - cbn. rw IH annotation_skeleton_subst annotation_skeleton_lift.
    unfold skeleton_context. rw context_assumptions_map !extended_subst_length map_context_length.
    rw IH. reflexivity.
  - cbn. rw IH. reflexivity.
Qed.

Lemma skeleton_expand_lets Γ t :
  annotation_skeleton (expand_lets Γ t) =
  expand_lets (skeleton_context Γ) (annotation_skeleton t).
Proof.
  unfold expand_lets, expand_lets_k.
  rw annotation_skeleton_subst annotation_skeleton_lift skeleton_extended_subst.
  unfold skeleton_context. now rw context_assumptions_map map_context_length.
Qed.

Lemma skeleton_subst_context σ k Γ :
  skeleton_context (subst_context σ k Γ) =
  subst_context (map annotation_skeleton σ) k (skeleton_context Γ).
Proof.
  unfold skeleton_context, subst_context, map_context.
  rw map_fold_context_k -/(map_context _ _) fold_context_k_map.
  apply fold_context_k_ext. intros i t. cbn. apply annotation_skeleton_subst.
Qed.

(** The skeleton of an iota reduct is determined by the skeletons of the
    parameters, the arguments and the branch's body. *)
Lemma skeleton_iota ind mdecl cdecl npar (p : predicate term) args br :
  annotation_skeleton (positivity_iota_red ind mdecl cdecl npar p args br) =
  subst (List.rev (List.skipn npar (map annotation_skeleton args))) 0
    (expand_lets
      (subst_context (List.rev (map annotation_skeleton p.(pparams))) 0
        (skeleton_context (subst_instance p.(puinst) (cstr_branch_context ind mdecl cdecl))))
      (annotation_skeleton br.(bbody))).
Proof.
  unfold positivity_iota_red, pre_case_branch_context_gen, inst_case_context.
  rw annotation_skeleton_subst skeleton_expand_lets skeleton_subst_context.
  now rw !map_rev map_skipn.
Qed.

(** ** Inversion of skeleton equalities *)

Definition skeleton_predicate (p : predicate term) : predicate term :=
  {| puinst := p.(puinst); psort := Sort.type0;
     pparams := map annotation_skeleton p.(pparams); pindices := [];
     pcontext := erased_context p.(pcontext); preturn := annotation_skeleton p.(preturn) |}.

Definition skeleton_branch (b : branch term) : branch term :=
  {| bcontext := erased_context b.(bcontext); bbody := annotation_skeleton b.(bbody) |}.

Lemma skeleton_app_inv na sA sB A B f a t' :
  annotation_skeleton (tApp na sA sB A B f a) = annotation_skeleton t' ->
  ∑ na' sA' sB' A' B' f' a', (t' = tApp na' sA' sB' A' B' f' a') ×
    (annotation_skeleton f = annotation_skeleton f') × (annotation_skeleton a = annotation_skeleton a').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as ef ea.
  do 7 eexists. repeat split; eassumption.
Qed.

Lemma skeleton_lambda_inv na sA sB A B b t' :
  annotation_skeleton (tLambda na sA sB A B b) = annotation_skeleton t' ->
  ∑ na' sA' sB' A' B' b', (t' = tLambda na' sA' sB' A' B' b') ×
    (annotation_skeleton b = annotation_skeleton b').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as en eA eb.
  do 6 eexists. repeat split; eassumption.
Qed.

Lemma skeleton_letin_inv na s b B t T t' :
  annotation_skeleton (tLetIn na s b B t T) = annotation_skeleton t' ->
  ∑ na' s' b' B' t'' T', (t' = tLetIn na' s' b' B' t'' T') ×
    (annotation_skeleton b = annotation_skeleton b') × (annotation_skeleton t = annotation_skeleton t'').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as en eb eB et.
  do 6 eexists. repeat split; eassumption.
Qed.

Lemma skeleton_const_inv c u t' :
  annotation_skeleton (tConst c u) = annotation_skeleton t' -> t' = tConst c u.
Proof. intros e. destruct t'; cbn in e; try discriminate. now injection e as -> ->. Qed.

Lemma skeleton_construct_inv ind k u args t' :
  annotation_skeleton (tConstruct ind k u args) = annotation_skeleton t' ->
  ∑ args', (t' = tConstruct ind k u args') ×
    (map annotation_skeleton args = map annotation_skeleton args').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as -> -> -> eargs.
  eexists. split; [reflexivity|exact eargs].
Qed.

Lemma skeleton_case_inv ci p c brs t' :
  annotation_skeleton (tCase ci p c brs) = annotation_skeleton t' ->
  ∑ p' c' brs', (t' = tCase ci p' c' brs') ×
    (skeleton_predicate p = skeleton_predicate p') ×
    (annotation_skeleton c = annotation_skeleton c') ×
    (map skeleton_branch brs = map skeleton_branch brs').
Proof.
  intros e. destruct t' as [| | | | | | | | | | |ci2 p2 c2 brs2| | | |]; cbn in e; try discriminate.
  change (tCase ci (skeleton_predicate p) (annotation_skeleton c) (map skeleton_branch brs) =
    tCase ci2 (skeleton_predicate p2) (annotation_skeleton c2) (map skeleton_branch brs2)) in e.
  assert (eci : ci = ci2) by congruence. subst ci2.
  do 3 eexists. split; [reflexivity|]. repeat split; congruence.
Qed.

Lemma skeleton_proj_inv p u pars s c t' :
  annotation_skeleton (tProj p u pars s c) = annotation_skeleton t' ->
  ∑ u' pars' s' c', (t' = tProj p u' pars' s' c') ×
    (annotation_skeleton c = annotation_skeleton c').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as -> ec.
  do 4 eexists. repeat split; eassumption.
Qed.

Lemma skeleton_fix_inv mfix idx t' :
  annotation_skeleton (tFix mfix idx) = annotation_skeleton t' ->
  ∑ mfix', (t' = tFix mfix' idx) × (map skeleton_def mfix = map skeleton_def mfix').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as em ->.
  eexists. split; [reflexivity|exact em].
Qed.

Lemma skeleton_cofix_inv mfix idx t' :
  annotation_skeleton (tCoFix mfix idx) = annotation_skeleton t' ->
  ∑ mfix', (t' = tCoFix mfix' idx) × (map skeleton_def mfix = map skeleton_def mfix').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as em ->.
  eexists. split; [reflexivity|exact em].
Qed.

Lemma skeleton_spine_inv f args t' :
  isApp f = false ->
  annotation_skeleton (mkApps f args) = annotation_skeleton t' ->
  ∑ f' args', (t' = mkApps f' args') ×
    (annotation_skeleton f = annotation_skeleton f') ×
    (map skeleton_annot args = map skeleton_annot args').
Proof.
  intros nonapp e. rw skeleton_mkApps in e.
  destruct (skeleton_spine t' (annotation_skeleton f) (map skeleton_annot args) (eq_sym e))
    as [f' [args' [shape [head spine]]]]; [now rw skeleton_isApp|].
  exists f', args'. repeat split; [exact shape|symmetry; exact head|symmetry; exact spine].
Qed.

Lemma skeleton_annot_args args args' :
  map skeleton_annot args = map skeleton_annot args' ->
  map annotation_skeleton (map aa_arg args) = map annotation_skeleton (map aa_arg args').
Proof.
  intros e. pose proof (f_equal (map aa_arg) e) as e'. rw !map_map in e'. rw !map_map. exact e'.
Qed.

Lemma map_split_cons {A B} (f : A -> B) pre a suffix l :
  map f (pre ++ a :: suffix) = map f l ->
  ∑ pre' a' suffix', (l = pre' ++ a' :: suffix') × (map f pre = map f pre') ×
    (f a = f a') × (map f suffix = map f suffix').
Proof.
  induction pre in l |- *; destruct l as [|x l]; cbn; intros e; try discriminate;
    injection e as e1 e2.
  - exists [], x, l. repeat split; assumption.
  - destruct (IHpre l e2) as [pre' [a' [suffix' [-> [ep [ea es]]]]]].
    exists (x :: pre'), a', suffix'. repeat split; first [reflexivity|assumption|cbn; congruence].
Qed.

(** ** Simulation *)

Section Simulation.
Context {cf : checker_flags} (Σ : global_env_ext).

Theorem skeleton_step_simulation Γ Γ' t u :
  positivity_step Σ Γ t u ->
  forall t', annotation_skeleton t = annotation_skeleton t' ->
  ∑ u', positivity_step Σ Γ' t' u' × (annotation_skeleton u = annotation_skeleton u').
Proof.
  induction 1 as [na sA sB A B na' sA' sB' A' B' b a
    |na sB b B t T
    |c decl body u lookup has_body bodyclosed
    |ci k u args p brs br mdecl idecl cdecl lookup relevant ctor branch count params closed binders
    |p u pars s mfix idx args narg fn unfold
    |p u pars s args u' arg found
    |mfix idx args narg fn fixrel unfold constructor
    |mfix idx pre a suffix a' narg fn fixrel unfold count step IH
    |na sA sB A B f f' a notfix step IH
    |ci p c c' brs mdecl idecl lookup relevant step IH
    |p u pars s c c' step IH]; intros t' same.
  - destruct (skeleton_app_inv _ _ _ _ _ _ _ _ same) as [n [s1 [s2 [D [C [f2 [a2 [-> [ef ea]]]]]]]]].
    destruct (skeleton_lambda_inv _ _ _ _ _ _ _ ef) as [m [r1 [r2 [D' [C' [b2 [-> eb]]]]]]].
    exists (b2 {0 := a2}). split; [apply pos_beta|].
    unfold subst1. rw !annotation_skeleton_subst. cbn. now rw ea eb.
  - destruct (skeleton_letin_inv _ _ _ _ _ _ _ same) as [n [s1 [b2 [B2 [t2 [T2 [-> [eb et]]]]]]]].
    exists (t2 {0 := b2}). split; [apply pos_zeta|].
    unfold subst1. rw !annotation_skeleton_subst. cbn. now rw eb et.
  - rw (skeleton_const_inv _ _ _ same). exists body@[u]. split; [|reflexivity].
    eapply pos_delta; eassumption.
  - destruct (skeleton_case_inv _ _ _ _ _ same) as [p2 [c2 [brs2 [-> [ep [ec ebrs]]]]]].
    destruct (skeleton_construct_inv _ _ _ _ _ ec) as [args2 [-> eargs]].
    assert (found2 : ∑ br2, (nth_error brs2 k = Some br2) × (skeleton_branch br = skeleton_branch br2)).
    { assert (mapped : nth_error (map skeleton_branch brs2) k = Some (skeleton_branch br))
        by (rw -ebrs nth_error_map branch; reflexivity).
      rw nth_error_map in mapped.
      destruct (nth_error brs2 k) as [br2|]; cbn in mapped; [|discriminate].
      exists br2. split; [reflexivity|congruence]. }
    destruct found2 as [br2 [branch2 ebr]].
    assert (eparams : map annotation_skeleton p.(pparams) = map annotation_skeleton p2.(pparams))
      by exact (f_equal pparams ep).
    assert (einst : p.(puinst) = p2.(puinst)) by exact (f_equal puinst ep).
    exists (positivity_iota_red ci.(ci_ind) mdecl cdecl ci.(ci_npar) p2 args2 br2). split.
    + eapply pos_iota; try eassumption.
      * rw -count. rw -(length_map annotation_skeleton args) eargs length_map. reflexivity.
      * rw -params. rw -(length_map annotation_skeleton p.(pparams)) eparams length_map.
        reflexivity.
      * rw -binders. pose proof (f_equal (fun b => #|b.(bcontext)|) ebr) as e.
        cbn in e. unfold erased_context in e. rw !length_map in e. symmetry. exact e.
    + rw !skeleton_iota einst eparams eargs. f_equal. f_equal.
      exact (f_equal bbody ebr).
  - destruct (skeleton_proj_inv _ _ _ _ _ _ same) as [u2 [pars2 [s2 [c2 [-> ec]]]]].
    destruct (skeleton_spine_inv (tCoFix mfix idx) _ _ eq_refl ec) as [f2 [args2 [-> [ef eargs]]]].
    destruct (skeleton_cofix_inv _ _ _ ef) as [mfix2 [-> emfix]].
    destruct (skeleton_unfold_cofix _ _ _ _ _ emfix unfold) as [fn2 [unfold2 efn]].
    exists (tProj p u2 pars2 s2 (mkApps fn2 args2)). split; [eapply pos_cofix_proj; exact unfold2|].
    cbn. rw !skeleton_mkApps efn eargs. reflexivity.
  - destruct (skeleton_proj_inv _ _ _ _ _ _ same) as [u2 [pars2 [s2 [c2 [-> ec]]]]].
    destruct (skeleton_construct_inv _ _ _ _ _ ec) as [args2 [-> eargs]].
    assert (mapped : nth_error (map annotation_skeleton args2) (p.(proj_npars) + p.(proj_arg)) =
      Some (annotation_skeleton arg)) by (rw -eargs nth_error_map found; reflexivity).
    rw nth_error_map in mapped.
    destruct (nth_error args2 (p.(proj_npars) + p.(proj_arg))) as [arg2|] eqn:found2;
      cbn in mapped; [|discriminate].
    exists arg2. split; [eapply pos_proj; exact found2|congruence].
  - destruct (skeleton_spine_inv (tFix mfix idx) _ _ eq_refl same) as [f2 [args2 [-> [ef eargs]]]].
    destruct (skeleton_fix_inv _ _ _ ef) as [mfix2 [-> emfix]].
    destruct (skeleton_unfold_fix _ _ _ _ _ emfix unfold) as [fn2 [unfold2 efn]].
    exists (mkApps fn2 args2). split.
    + eapply pos_fix; [rw -(skeleton_fix_argument_relevance _ _ _ emfix); exact fixrel|exact unfold2|].
      rw -(skeleton_is_constructor _ _ _ (skeleton_annot_args _ _ eargs)). exact constructor.
    + rw !skeleton_mkApps efn eargs. reflexivity.
  - destruct (skeleton_spine_inv (tFix mfix idx) _ _ eq_refl same) as [f2 [args2 [-> [ef eargs]]]].
    destruct (skeleton_fix_inv _ _ _ ef) as [mfix2 [-> emfix]].
    destruct (skeleton_unfold_fix _ _ _ _ _ emfix unfold) as [fn2 [unfold2 efn]].
    destruct (map_split_cons _ _ _ _ _ eargs) as [pre2 [a2 [suffix2 [-> [epre [ea esuffix]]]]]].
    destruct (IH (aa_arg a2) (f_equal aa_arg ea)) as [a2' [step2 ea']].
    exists (mkApps (tFix mfix2 idx)
      (pre2 ++ mk_app_annot a2.(aa_name) a2.(aa_sdom) a2.(aa_scod) a2.(aa_dom) a2.(aa_cod) a2' :: suffix2)).
    split.
    + eapply pos_fix_arg;
        [rw -(skeleton_fix_argument_relevance _ _ _ emfix); exact fixrel|exact unfold2| |exact step2].
      rw -count. rw -(length_map skeleton_annot pre) epre length_map. reflexivity.
    + rw !skeleton_mkApps !map_app. cbn. rw epre esuffix. fold skeleton_def. rw emfix.
      unfold skeleton_annot. cbn. now rw ea'.
  - destruct (skeleton_app_inv _ _ _ _ _ _ _ _ same) as [n [s1 [s2 [D [C [f2 [a2 [-> [ef ea]]]]]]]]].
    destruct (IH f2 ef) as [f2' [step2 ef']].
    exists (tApp n s1 s2 D C f2' a2). split.
    + apply pos_step_app; [|exact step2].
      now rw -skeleton_fix_spine -ef skeleton_fix_spine.
    + cbn. now rw ef' ea.
  - destruct (skeleton_case_inv _ _ _ _ _ same) as [p2 [c2 [brs2 [-> [ep [ec ebrs]]]]]].
    destruct (IH c2 ec) as [c2' [step2 ec']].
    exists (tCase ci p2 c2' brs2). split; [eapply pos_step_case; eassumption|].
    change (tCase ci (skeleton_predicate p) (annotation_skeleton c') (map skeleton_branch brs) =
      tCase ci (skeleton_predicate p2) (annotation_skeleton c2') (map skeleton_branch brs2)).
    now rw ep ec' ebrs.
  - destruct (skeleton_proj_inv _ _ _ _ _ _ same) as [u2 [pars2 [s2 [c2 [-> ec]]]]].
    destruct (IH c2 ec) as [c2' [step2 ec']].
    exists (tProj p u2 pars2 s2 c2'). split; [now apply pos_step_proj|].
    cbn. now rw ec'.
Qed.

Corollary skeleton_reduction_simulation Γ Γ' t u :
  positivity_reduction Σ Γ t u ->
  forall t', annotation_skeleton t = annotation_skeleton t' ->
  ∑ u', positivity_reduction Σ Γ' t' u' × (annotation_skeleton u = annotation_skeleton u').
Proof.
  induction 1 as [t|t u v step red IH]; intros t' same.
  - exists t'. split; [apply pos_red_refl|exact same].
  - destruct (skeleton_step_simulation Γ Γ' t u step t' same) as [u' [step' eu]].
    destruct (IH u' eu) as [v' [red' ev]].
    exists v'. split; [eapply pos_red_step; eassumption|exact ev].
Qed.
End Simulation.

(** ** Steps create no free variable *)

Lemma closedn_fix_subst k mfix :
  forallb (test_def (closedn k) (closedn (#|mfix| + k))) mfix ->
  forallb (closedn k) (fix_subst mfix).
Proof.
  intros cl. unfold fix_subst. generalize #|mfix| at 1 as n.
  induction n; [reflexivity|]. cbn [forallb]. rw IHn andb_true_r. exact cl.
Qed.

Lemma closedn_cofix_subst k mfix :
  forallb (test_def (closedn k) (closedn (#|mfix| + k))) mfix ->
  forallb (closedn k) (cofix_subst mfix).
Proof.
  intros cl. unfold cofix_subst. generalize #|mfix| at 1 as n.
  induction n; [reflexivity|]. cbn [forallb]. rw IHn andb_true_r. exact cl.
Qed.

Lemma closedn_unfold_fix k mfix idx narg fn :
  forallb (test_def (closedn k) (closedn (#|mfix| + k))) mfix ->
  unfold_fix mfix idx = Some (narg, fn) -> closedn k fn.
Proof.
  intros cl. unfold unfold_fix.
  destruct (nth_error mfix idx) as [d|] eqn:found; [|discriminate]. intros e. injection e as _ <-.
  apply closedn_subst0; [exact (closedn_fix_subst k mfix cl)|].
  rw fix_subst_length Nat.add_comm.
  apply forallb_All in cl. eapply All_nth_error in cl; [|exact found].
  now move/andP: cl=> [_ body].
Qed.

Lemma closedn_unfold_cofix k mfix idx narg fn :
  forallb (test_def (closedn k) (closedn (#|mfix| + k))) mfix ->
  unfold_cofix mfix idx = Some (narg, fn) -> closedn k fn.
Proof.
  intros cl. unfold unfold_cofix.
  destruct (nth_error mfix idx) as [d|] eqn:found; [|discriminate]. intros e. injection e as _ <-.
  apply closedn_subst0; [exact (closedn_cofix_subst k mfix cl)|].
  rw cofix_subst_length Nat.add_comm.
  apply forallb_All in cl. eapply All_nth_error in cl; [|exact found].
  now move/andP: cl=> [_ body].
Qed.

(** The iota reduct of a closed match is closed, as long as the branch context
    read off the declaration is closed over the parameters. *)
Lemma closedn_positivity_iota_red k ind mdecl cdecl npar (p : predicate term) args br :
  forallb (closedn k) p.(pparams) -> forallb (closedn k) args ->
  closedn (#|br.(bcontext)| + k) br.(bbody) ->
  #|args| = (npar + context_assumptions cdecl.(cstr_args))%nat ->
  #|p.(pparams)| = mdecl.(ind_npars) ->
  closedn_ctx mdecl.(ind_npars) (cstr_branch_context ind mdecl cdecl) ->
  #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
  closedn k (positivity_iota_red ind mdecl cdecl npar p args br).
Proof.
  intros params_closed args_closed body_closed count params context binders.
  unfold positivity_iota_red, pre_case_branch_context_gen, inst_case_context.
  set (ctx := subst_context (List.rev p.(pparams)) 0
    (subst_instance p.(puinst) (cstr_branch_context ind mdecl cdecl))).
  assert (ctx_closed : closedn_ctx k ctx).
  { subst ctx. rw -(Nat.add_0_r k). apply closedn_ctx_subst.
    - rw closedn_subst_instance_context List.length_rev Nat.add_0_r params.
      eapply closedn_ctx_upwards; [exact context|lia].
    - now rw forallb_rev. }
  apply closedn_subst0.
  - rw forallb_rev. now apply forallb_skipn.
  - rw List.length_rev length_skipn count.
    replace (npar + context_assumptions (cstr_args cdecl) - npar)%nat
      with (context_assumptions ctx) by
      (subst ctx; rw context_assumptions_subst_context context_assumptions_subst_instance
        cstr_branch_context_assumptions; lia).
    unfold expand_lets.
    pose proof (closedn_expand_lets_eq k ctx 0 br.(bbody) ctx_closed) as e.
    rw !Nat.add_0_r in e. rw e.
    subst ctx. rw subst_context_length subst_instance_length cstr_branch_context_length -binders.
    now rw Nat.add_comm.
Qed.

Section Closure.
Context {cf : checker_flags} (Σ : global_env_ext).

Theorem positivity_step_closed Γ t u :
  positivity_step Σ Γ t u -> forall k, closedn k t -> closedn k u.
Proof.
  induction 1 as [na sA sB A B na' sA' sB' A' B' b a
    |na sB b B t T
    |c decl body u lookup has_body bodyclosed
    |ci k' u args p brs br mdecl idecl cdecl lookup relevant ctor branch count params closed binders
    |p u pars s mfix idx args narg fn unfold
    |p u pars s args u' arg found
    |mfix idx args narg fn fixrel unfold constructor
    |mfix idx pre a suffix a' narg fn fixrel unfold count step IH
    |na sA sB A B f f' a notfix step IH
    |ci p c c' brs mdecl idecl lookup relevant step IH
    |p u pars s c c' step IH]; intros k cl.
  - cbn in cl. rtoProp. apply closedn_subst0; cbn; [now rtoProp|now rw Nat.add_1_r].
  - cbn in cl. rtoProp. apply closedn_subst0; cbn; [now rtoProp|now rw Nat.add_1_r].
  - rw closedn_subst_instance. eapply closed_upwards; [exact bodyclosed|lia].
  - cbn in cl. move/andP: cl=> [/andP [pred scrutinee] branches].
    unfold test_predicate_k in pred. rtoProp.
    unfold test_branches_k in branches. apply forallb_All in branches.
    eapply All_nth_error in branches; [|exact branch].
    unfold test_branch_k in branches. move/andP: branches=> [_ body].
    eapply closedn_positivity_iota_red; eassumption.
  - cbn in cl |- *. move/andP: cl=> [pars_closed spine]. rw pars_closed /=.
    rw closedn_mkApps in spine |- *. move/andP: spine=> [head arguments].
    rw closedn_mkApps. apply/andP; split; [|exact arguments].
    eapply closedn_unfold_cofix; [exact head|exact unfold].
  - cbn in cl. move/andP: cl=> [_ args_closed].
    apply forallb_All in args_closed. eapply All_nth_error in args_closed; [|exact found].
    exact args_closed.
  - rw closedn_mkApps in cl. move/andP: cl=> [head arguments].
    rw closedn_mkApps. apply/andP; split; [|exact arguments].
    eapply closedn_unfold_fix; [exact head|exact unfold].
  - rw closedn_mkApps in cl. move/andP: cl=> [head arguments].
    rw forallb_app in arguments. move/andP: arguments=> [before rest].
    cbn in rest. move/andP: rest=> [annot after].
    unfold test_annot_k in annot. move/andP: annot=> [/andP [dom cod] arg].
    rw closedn_mkApps head forallb_app before /=. rw after andb_true_r.
    unfold test_annot_k. cbn. rw dom cod /=. exact (IH k arg).
  - cbn in cl |- *. rtoProp. repeat split; try assumption. now apply IH.
  - cbn in cl |- *. move/andP: cl=> [/andP [pred scrutinee] branches].
    rw pred branches andb_true_r /=. now apply IH.
  - cbn in cl |- *. move/andP: cl=> [pars_closed scrutinee]. rw pars_closed /=. now apply IH.
Qed.

Corollary positivity_reduction_closed Γ t u :
  positivity_reduction Σ Γ t u -> forall k, closedn k t -> closedn k u.
Proof.
  induction 1 as [t|t u v step red IH]; intros k cl; [exact cl|].
  apply IH. exact (positivity_step_closed Γ t u step k cl).
Qed.
End Closure.
