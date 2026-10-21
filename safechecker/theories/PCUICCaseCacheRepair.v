(* Distributed under the terms of the MIT license. *)
(** Deterministic repair of declaration-derived case caches. The repair keeps
    binder names and all computational syntax, including inversion indices.
    It is total, including for malformed terms; typing is a separate obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICCases PCUICLiftSubst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton PCUICRecursiveSkeleton.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Fixpoint replace_case_cache (cache canonical : context) : context :=
  match cache, canonical with
  | [], _ => []
  | d :: cache, d' :: canonical =>
      set_binder_name d.(decl_name) d' :: replace_case_cache cache canonical
  | _, [] => cache
  end.

Lemma replace_case_cache_names cache canonical :
  map decl_name (replace_case_cache cache canonical) = map decl_name cache.
Proof.
  induction cache as [|d cache IH] in canonical |- *;
    destruct canonical as [|d' canonical]; cbn; try reflexivity.
  destruct d'; cbn. now rw IH.
Qed.

Lemma replace_case_cache_length cache canonical :
  #|replace_case_cache cache canonical| = #|cache|.
Proof.
  pose proof (f_equal (@List.length _) (replace_case_cache_names cache canonical)) as same.
  now rw !length_map in same.
Qed.

Lemma replace_case_cache_rename cache canonical :
  #|cache| = #|canonical| ->
  replace_case_cache cache canonical = map2 set_binder_name (map decl_name cache) canonical.
Proof.
  induction cache as [|d cache IH] in canonical |- *;
    destruct canonical as [|d' canonical]; cbn; intro same;
    try discriminate; try reflexivity.
  f_equal. apply IH. now injection same.
Qed.

Definition repaired_predicate_cache (Σ : global_env) ind (cache : context) : context :=
  match lookup_inductive Σ ind with
  | Some (md, id) => replace_case_cache cache (ind_predicate_context ind md id)
  | None => cache
  end.

Definition repaired_branch_cache (Σ : global_env) ind i (cache : context) : context :=
  match lookup_constructor Σ ind i with
  | Some ((md, id), cd) => replace_case_cache cache (cstr_branch_context ind md cd)
  | None => cache
  end.

Lemma repaired_predicate_cache_names Σ ind cache :
  map decl_name (repaired_predicate_cache Σ ind cache) = map decl_name cache.
Proof.
  unfold repaired_predicate_cache. destruct lookup_inductive as [[md id]|];
    [apply replace_case_cache_names|reflexivity].
Qed.

Lemma repaired_branch_cache_names Σ ind i cache :
  map decl_name (repaired_branch_cache Σ ind i cache) = map decl_name cache.
Proof.
  unfold repaired_branch_cache. destruct lookup_constructor as [[[md id] cd]|];
    [apply replace_case_cache_names|reflexivity].
Qed.

Lemma repaired_predicate_cache_length Σ ind cache :
  #|repaired_predicate_cache Σ ind cache| = #|cache|.
Proof.
  pose proof (f_equal (@List.length _) (repaired_predicate_cache_names Σ ind cache)) as same.
  now rw !length_map in same.
Qed.

Lemma repaired_branch_cache_length Σ ind i cache :
  #|repaired_branch_cache Σ ind i cache| = #|cache|.
Proof.
  pose proof (f_equal (@List.length _) (repaired_branch_cache_names Σ ind i cache)) as same.
  now rw !length_map in same.
Qed.

Fixpoint repair_case_caches (Σ : global_env) (t : term) : term :=
  match t with
  | tRel _ | tVar _ | tSort _ | tConst _ _ => t
  | tEvar ev args => tEvar ev (map (repair_case_caches Σ) args)
  | tProd na sA sB A B =>
      tProd na sA sB (repair_case_caches Σ A) (repair_case_caches Σ B)
  | tLambda na sA sB A B b =>
      tLambda na sA sB (repair_case_caches Σ A) (repair_case_caches Σ B)
        (repair_case_caches Σ b)
  | tLetIn na s b A t B =>
      tLetIn na s (repair_case_caches Σ b) (repair_case_caches Σ A)
        (repair_case_caches Σ t) (repair_case_caches Σ B)
  | tApp na sA sB A B f a =>
      tApp na sA sB (repair_case_caches Σ A) (repair_case_caches Σ B)
        (repair_case_caches Σ f) (repair_case_caches Σ a)
  | tInd ind u args => tInd ind u (map (repair_case_caches Σ) args)
  | tConstruct ind i u args => tConstruct ind i u (map (repair_case_caches Σ) args)
  | tCase ci p c brs =>
      tCase ci
        {| pparams := map (repair_case_caches Σ) p.(pparams);
           pindices := map (repair_case_caches Σ) p.(pindices);
           puinst := p.(puinst); psort := p.(psort);
           pcontext := repaired_predicate_cache Σ ci.(ci_ind) p.(pcontext);
           preturn := repair_case_caches Σ p.(preturn) |}
        (repair_case_caches Σ c)
        (mapi (fun i b =>
          {| bcontext := repaired_branch_cache Σ ci.(ci_ind) i b.(bcontext);
             bbody := repair_case_caches Σ b.(bbody) |}) brs)
  | tProj p u args s c =>
      tProj p u (map (repair_case_caches Σ) args) s (repair_case_caches Σ c)
  | tFix ds i =>
      tFix (map (map_def (repair_case_caches Σ) (repair_case_caches Σ)) ds) i
  | tCoFix ds i =>
      tCoFix (map (map_def (repair_case_caches Σ) (repair_case_caches Σ)) ds) i
  | tPrim p => tPrim (map_prim (repair_case_caches Σ) p)
  end.

Lemma mapi_All_eq {A B} (f : nat -> A -> B) (g : A -> B) l :
  All (fun x => forall i, f i x = g x) l -> mapi f l = map g l.
Proof.
  intro hypotheses. unfold mapi. generalize 0 as n.
  induction hypotheses; intro n; cbn; [reflexivity|].
  rw p IHhypotheses. reflexivity.
Qed.

Theorem repair_case_caches_readback Σ t :
  trans (repair_case_caches Σ t) = trans t.
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def in *; cbn in *;
    try congruence; try solve [f_equal; solve_all].
  - now rw IHt3 IHt4.
  - rw repaired_predicate_cache_names map_mapi. f_equal; try assumption.
    + repeat progress (f_equal; solve_all).
    + apply mapi_All_eq. eapply All_impl; [eassumption|].
      intros b [_ same] i. cbn. rw repaired_branch_cache_names same. reflexivity.
  - destruct p as [tag value]; destruct value; cbn in *;
      autorewrite with map; try reflexivity; f_equal; solve_all.
Qed.

Lemma erased_context_from_names Γ Δ :
  map decl_name Γ = map decl_name Δ -> erased_context Γ = erased_context Δ.
Proof.
  intro names.
  unfold erased_context.
  transitivity (map (fun na => vass na Sort.type0 (tSort Sort.type0)) (map decl_name Γ)).
  - now rw map_map.
  - rw names map_map. reflexivity.
Qed.

Theorem repair_case_caches_skeleton Σ t :
  annotation_skeleton (repair_case_caches Σ t) = annotation_skeleton t.
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su in *; cbn in *;
    solve_all; try easy; try solve [repeat progress (f_equal; solve_all)].
  assert (predicate_cache :
    erased_context (repaired_predicate_cache Σ ind p.(pcontext)) =
    erased_context p.(pcontext)).
  { apply erased_context_from_names. apply repaired_predicate_cache_names. }
  unfold erased_context in predicate_cache.
  rw predicate_cache map_mapi. f_equal; try assumption.
  - f_equal; solve_all.
  - apply mapi_All_eq. eapply All_impl; [eassumption|].
    intros branch [_ same] index. cbn. rw same. f_equal.
    apply erased_context_from_names. apply repaired_branch_cache_names.
Qed.

Theorem repair_case_caches_lift Σ t n k :
  repair_case_caches Σ (lift n k t) = lift n k (repair_case_caches Σ t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; cbn;
    solve_all; try easy; try solve [repeat progress (f_equal; solve_all)].
  rw repaired_predicate_cache_length map_mapi mapi_map. f_equal; try apply IHt.
  - f_equal; solve_all.
  - unfold mapi. eapply Alli_mapi_spec.
    + eapply All_Alli; [eassumption|]. intros index branch same. exact same.
    + intros index branch [_ same]. cbn. rw repaired_branch_cache_length. f_equal. apply same.
Qed.

Theorem repair_case_caches_subst Σ t σ k :
  repair_case_caches Σ (subst σ k t) =
  subst (map (repair_case_caches Σ) σ) k (repair_case_caches Σ t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; cbn;
    solve_all; try easy; try solve [repeat progress (f_equal; solve_all)].
  - destruct (Nat.leb k n); cbn; [|reflexivity].
    rw nth_error_map. destruct (nth_error σ (n - k)); cbn;
      [apply repair_case_caches_lift|reflexivity].
  - rw repaired_predicate_cache_length map_mapi mapi_map. f_equal; try apply IHt.
    + f_equal; solve_all.
    + unfold mapi. eapply Alli_mapi_spec.
      * eapply All_Alli; [eassumption|]. intros index branch same. exact same.
      * intros index branch [_ same]. cbn. rw repaired_branch_cache_length.
        f_equal. apply same.
Qed.

Theorem repair_case_caches_instance Σ t u :
  repair_case_caches Σ (subst_instance u t) =
  subst_instance u (repair_case_caches Σ t).
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch in *;
    cbn in *; autorewrite with map; cbn;
    solve_all; try easy; try solve [repeat progress (f_equal; solve_all)].
  rw map_mapi mapi_map. f_equal; try assumption.
  - f_equal; solve_all.
  - unfold mapi. eapply Alli_mapi_spec.
    + eapply All_Alli; [eassumption|]. intros index branch same. exact same.
    + intros index branch [_ same]. cbn. now rw same.
Qed.

Lemma replace_case_cache_idempotent cache canonical :
  replace_case_cache (replace_case_cache cache canonical) canonical =
  replace_case_cache cache canonical.
Proof.
  induction cache as [|d cache IH] in canonical |- *;
    destruct canonical as [|d' canonical]; cbn; try reflexivity.
  destruct d'; cbn. now rw IH.
Qed.

Lemma repaired_predicate_cache_idempotent Σ ind cache :
  repaired_predicate_cache Σ ind (repaired_predicate_cache Σ ind cache) =
  repaired_predicate_cache Σ ind cache.
Proof.
  unfold repaired_predicate_cache. destruct lookup_inductive as [[md id]|];
    [apply replace_case_cache_idempotent|reflexivity].
Qed.

Lemma repaired_branch_cache_idempotent Σ ind i cache :
  repaired_branch_cache Σ ind i (repaired_branch_cache Σ ind i cache) =
  repaired_branch_cache Σ ind i cache.
Proof.
  unfold repaired_branch_cache. destruct lookup_constructor as [[[md id] cd]|];
    [apply replace_case_cache_idempotent|reflexivity].
Qed.

Theorem repair_case_caches_idempotent Σ t :
  repair_case_caches Σ (repair_case_caches Σ t) = repair_case_caches Σ t.
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def in *; cbn in *;
    solve_all; try easy; try solve [repeat progress (f_equal; solve_all)].
  rw repaired_predicate_cache_idempotent mapi_mapi. f_equal; try assumption.
  - f_equal; solve_all.
  - unfold mapi. eapply Alli_mapi_spec.
    + eapply All_Alli; [eassumption|]. intros index branch same. exact same.
    + intros index branch [_ same]. cbn. now rw repaired_branch_cache_idempotent same.
Qed.
