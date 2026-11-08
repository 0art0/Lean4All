(* Distributed under the terms of the MIT license. *)
(** * Positivity reduction ignores annotations

    [annotation_skeleton] keeps the computational structure of a term, its
    binders and the names that bind them, and replaces every cache by a closed
    placeholder. This covers reconstruction that changes only hidden caches;
    eta expansion requires a separate computational simulation.

    Positivity reduction reads no cache, but it does read lifts: a lift
    never steps, so a lift at the head of a spine blocks the step that the
    same spine without it takes. Equality of skeletons, which erases lifts,
    is therefore not preserved by steps, and the simulation goes through the
    directed [lift_erasure t t'], where [t'] is [t] with some lifts removed:
    [lift_erasure_step_simulation] matches each step of [t] by a step of
    [t'], to reducts that are again related. A step also never creates a free variable
    ([positivity_step_closed]), because the declarations it reads are asked
    to be closed. Together these transport positivity across reconstructed
    annotations, reduction included. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICCumulativitySpec
  PCUICClosed PCUICCases PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce.
From MetaRocq.PCUIC Require Export PCUICAnnotationSkeleton.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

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
    (absent : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args) :
  All (fun occurrence_term => Box (no_block_occ kn Γ' occurrence_term)) args'.
Proof.
  induction absent in args', same, closed |- *; destruct args'; cbn in same; try discriminate.
  - constructor.
  - injection same as head tail. cbn in closed. move/andP: closed=> [hc ht].
    constructor; [|now apply IHabsent].
    destruct p as [p]. constructor. unfold no_block_occ in *. move/andP: p=> [_ ha]. apply/andP. split; [exact hc|].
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

Lemma skeleton_mkApps f args :
  annotation_skeleton (mkApps f args) = mkApps (annotation_skeleton f) (map skeleton_annot args).
Proof. induction args in f |- *; [reflexivity|]. cbn. rw IHargs. reflexivity. Qed.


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

(** ** Lift erasure *)

(** [lift_erasure t t'] says that [t'] is [t] with some of its lifts
    removed ([le_drop]) or kept ([le_up]), every cache the skeleton forgets
    being free. It implies equality of skeletons, and unlike that equality it
    is directed: a step of the side with more lifts is matched by a step of
    the side with fewer ([lift_erasure_step_simulation]), since a lift never
    steps and is never at the head of a stepping spine. *)
Inductive lift_erasure : term -> term -> Type :=
| le_drop s s' A A' : lift_erasure A A' -> lift_erasure (tUp s s' A) A'
| le_up s s' r r' A A' : lift_erasure A A' -> lift_erasure (tUp s s' A) (tUp r r' A')
| le_rel n : lift_erasure (tRel n) (tRel n)
| le_var x : lift_erasure (tVar x) (tVar x)
| le_evar n args args' :
    All2 lift_erasure args args' -> lift_erasure (tEvar n args) (tEvar n args')
| le_sort s : lift_erasure (tSort s) (tSort s)
| le_prod na sA sB A B sA' sB' A' B' :
    lift_erasure A A' -> lift_erasure B B' ->
    lift_erasure (tProd na sA sB A B) (tProd na sA' sB' A' B')
| le_lambda na sA sB A B b sA' sB' A' B' b' :
    lift_erasure A A' -> lift_erasure b b' ->
    lift_erasure (tLambda na sA sB A B b) (tLambda na sA' sB' A' B' b')
| le_letin na s b A t T s' b' A' t' T' :
    lift_erasure b b' -> lift_erasure A A' -> lift_erasure t t' ->
    lift_erasure (tLetIn na s b A t T) (tLetIn na s' b' A' t' T')
| le_app na sA sB A B f a na' sA' sB' A' B' f' a' :
    lift_erasure f f' -> lift_erasure a a' ->
    lift_erasure (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a')
| le_const c u : lift_erasure (tConst c u) (tConst c u)
| le_ind ind u args args' :
    All2 lift_erasure args args' -> lift_erasure (tInd ind u args) (tInd ind u args')
| le_construct ind k u args args' :
    All2 lift_erasure args args' ->
    lift_erasure (tConstruct ind k u args) (tConstruct ind k u args')
| le_case ci p p' c c' brs brs' :
    p.(puinst) = p'.(puinst) ->
    All2 lift_erasure p.(pparams) p'.(pparams) ->
    erased_context p.(pcontext) = erased_context p'.(pcontext) ->
    lift_erasure p.(preturn) p'.(preturn) ->
    lift_erasure c c' ->
    All2 (fun b b' : branch term => (erased_context b.(bcontext) = erased_context b'.(bcontext)) ×
      lift_erasure b.(bbody) b'.(bbody)) brs brs' ->
    lift_erasure (tCase ci p c brs) (tCase ci p' c' brs')
| le_proj p u pars s c u' pars' s' c' :
    lift_erasure c c' -> lift_erasure (tProj p u pars s c) (tProj p u' pars' s' c')
| le_fix mfix mfix' idx :
    All2 (fun d d' : def sort term => (d.(dname) = d'.(dname)) × (lift_erasure d.(dtype) d'.(dtype) ×
      (lift_erasure d.(dbody) d'.(dbody) × (d.(rarg) = d'.(rarg))))) mfix mfix' ->
    lift_erasure (tFix mfix idx) (tFix mfix' idx)
| le_cofix mfix mfix' idx :
    All2 (fun d d' : def sort term => (d.(dname) = d'.(dname)) × (lift_erasure d.(dtype) d'.(dtype) ×
      (lift_erasure d.(dbody) d'.(dbody) × (d.(rarg) = d'.(rarg))))) mfix mfix' ->
    lift_erasure (tCoFix mfix idx) (tCoFix mfix' idx)
| le_prim p p' :
    annotation_skeleton (tPrim p) = annotation_skeleton (tPrim p') ->
    lift_erasure (tPrim p) (tPrim p').

Definition def_erasure_with (R : term -> term -> Type) (d d' : def sort term) :=
  (d.(dname) = d'.(dname)) × (R d.(dtype) d'.(dtype) × (R d.(dbody) d'.(dbody) × (d.(rarg) = d'.(rarg)))).

Definition branch_erasure_with (R : term -> term -> Type) (b b' : branch term) :=
  (erased_context b.(bcontext) = erased_context b'.(bcontext)) × R b.(bbody) b'.(bbody).

Section ErasureInduction.
Context (P : term -> term -> Type).
Hypothesis hdrop : forall s s' A A', lift_erasure A A' -> P A A' -> P (tUp s s' A) A'.
Hypothesis hup : forall s s' r r' A A', lift_erasure A A' -> P A A' -> P (tUp s s' A) (tUp r r' A').
Hypothesis hrel : forall n, P (tRel n) (tRel n).
Hypothesis hvar : forall x, P (tVar x) (tVar x).
Hypothesis hevar : forall n args args', All2 lift_erasure args args' -> All2 P args args' ->
  P (tEvar n args) (tEvar n args').
Hypothesis hsort : forall s, P (tSort s) (tSort s).
Hypothesis hprod : forall na sA sB A B sA' sB' A' B',
  lift_erasure A A' -> P A A' -> lift_erasure B B' -> P B B' ->
  P (tProd na sA sB A B) (tProd na sA' sB' A' B').
Hypothesis hlambda : forall na sA sB A B b sA' sB' A' B' b',
  lift_erasure A A' -> P A A' -> lift_erasure b b' -> P b b' ->
  P (tLambda na sA sB A B b) (tLambda na sA' sB' A' B' b').
Hypothesis hletin : forall na s b A t T s' b' A' t' T',
  lift_erasure b b' -> P b b' -> lift_erasure A A' -> P A A' -> lift_erasure t t' -> P t t' ->
  P (tLetIn na s b A t T) (tLetIn na s' b' A' t' T').
Hypothesis happ : forall na sA sB A B f a na' sA' sB' A' B' f' a',
  lift_erasure f f' -> P f f' -> lift_erasure a a' -> P a a' ->
  P (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a').
Hypothesis hconst : forall c u, P (tConst c u) (tConst c u).
Hypothesis hind : forall ind u args args', All2 lift_erasure args args' -> All2 P args args' ->
  P (tInd ind u args) (tInd ind u args').
Hypothesis hconstruct : forall ind k u args args', All2 lift_erasure args args' -> All2 P args args' ->
  P (tConstruct ind k u args) (tConstruct ind k u args').
Hypothesis hcase : forall ci p p' c c' brs brs',
  p.(puinst) = p'.(puinst) ->
  All2 lift_erasure p.(pparams) p'.(pparams) -> All2 P p.(pparams) p'.(pparams) ->
  erased_context p.(pcontext) = erased_context p'.(pcontext) ->
  lift_erasure p.(preturn) p'.(preturn) -> P p.(preturn) p'.(preturn) ->
  lift_erasure c c' -> P c c' ->
  All2 (branch_erasure_with lift_erasure) brs brs' -> All2 (branch_erasure_with P) brs brs' ->
  P (tCase ci p c brs) (tCase ci p' c' brs').
Hypothesis hproj : forall p u pars s c u' pars' s' c', lift_erasure c c' -> P c c' ->
  P (tProj p u pars s c) (tProj p u' pars' s' c').
Hypothesis hfix : forall mfix mfix' idx,
  All2 (def_erasure_with lift_erasure) mfix mfix' -> All2 (def_erasure_with P) mfix mfix' ->
  P (tFix mfix idx) (tFix mfix' idx).
Hypothesis hcofix : forall mfix mfix' idx,
  All2 (def_erasure_with lift_erasure) mfix mfix' -> All2 (def_erasure_with P) mfix mfix' ->
  P (tCoFix mfix idx) (tCoFix mfix' idx).
Hypothesis hprim : forall p p', annotation_skeleton (tPrim p) = annotation_skeleton (tPrim p') ->
  P (tPrim p) (tPrim p').

Fixpoint lift_erasure_rect' t t' (e : lift_erasure t t') {struct e} : P t t' :=
  let fix terms l l' (a : All2 lift_erasure l l') {struct a} : All2 P l l' :=
    match a in All2 _ l l' return All2 P l l' with
    | All2_nil => All2_nil
    | All2_cons _ _ _ _ h r => All2_cons (lift_erasure_rect' _ _ h) (terms _ _ r)
    end in
  let fix defs l l' (a : All2 (def_erasure_with lift_erasure) l l') {struct a} :
      All2 (def_erasure_with P) l l' :=
    match a in All2 _ l l' return All2 (def_erasure_with P) l l' with
    | All2_nil => All2_nil
    | All2_cons _ _ _ _ h r =>
      match h with
      | pair n (pair ty (pair body ra)) =>
        All2_cons (pair n (pair (lift_erasure_rect' _ _ ty) (pair (lift_erasure_rect' _ _ body) ra)))
          (defs _ _ r)
      end
    end in
  let fix branches l l' (a : All2 (branch_erasure_with lift_erasure) l l') {struct a} :
      All2 (branch_erasure_with P) l l' :=
    match a in All2 _ l l' return All2 (branch_erasure_with P) l l' with
    | All2_nil => All2_nil
    | All2_cons _ _ _ _ h r =>
      match h with
      | pair ctx body => All2_cons (pair ctx (lift_erasure_rect' _ _ body)) (branches _ _ r)
      end
    end in
  match e in lift_erasure t t' return P t t' with
  | le_drop s s' A A' h => hdrop s s' A A' h (lift_erasure_rect' _ _ h)
  | le_up s s' r r' A A' h => hup s s' r r' A A' h (lift_erasure_rect' _ _ h)
  | le_rel n => hrel n
  | le_var x => hvar x
  | le_evar n args args' h => hevar n args args' h (terms _ _ h)
  | le_sort s => hsort s
  | le_prod na sA sB A B sA' sB' A' B' hA hB =>
    hprod na sA sB A B sA' sB' A' B' hA (lift_erasure_rect' _ _ hA) hB (lift_erasure_rect' _ _ hB)
  | le_lambda na sA sB A B b sA' sB' A' B' b' hA hb =>
    hlambda na sA sB A B b sA' sB' A' B' b' hA (lift_erasure_rect' _ _ hA) hb (lift_erasure_rect' _ _ hb)
  | le_letin na s b A t T s' b' A' t' T' hb hA ht =>
    hletin na s b A t T s' b' A' t' T' hb (lift_erasure_rect' _ _ hb) hA (lift_erasure_rect' _ _ hA)
      ht (lift_erasure_rect' _ _ ht)
  | le_app na sA sB A B f a na' sA' sB' A' B' f' a' hf ha =>
    happ na sA sB A B f a na' sA' sB' A' B' f' a' hf (lift_erasure_rect' _ _ hf) ha (lift_erasure_rect' _ _ ha)
  | le_const c u => hconst c u
  | le_ind ind u args args' h => hind ind u args args' h (terms _ _ h)
  | le_construct ind k u args args' h => hconstruct ind k u args args' h (terms _ _ h)
  | le_case ci p p' c c' brs brs' hu hpars hctx hret hc hbrs =>
    hcase ci p p' c c' brs brs' hu hpars (terms _ _ hpars) hctx hret (lift_erasure_rect' _ _ hret)
      hc (lift_erasure_rect' _ _ hc) hbrs (branches _ _ hbrs)
  | le_proj p u pars s c u' pars' s' c' h => hproj p u pars s c u' pars' s' c' h (lift_erasure_rect' _ _ h)
  | le_fix mfix mfix' idx h => hfix mfix mfix' idx h (defs _ _ h)
  | le_cofix mfix mfix' idx h => hcofix mfix mfix' idx h (defs _ _ h)
  | le_prim p p' h => hprim p p' h
  end.
End ErasureInduction.

Lemma All2_skeleton_map l l' :
  All2 (fun a a' => annotation_skeleton a = annotation_skeleton a') l l' ->
  map annotation_skeleton l = map annotation_skeleton l'.
Proof. induction 1; cbn; congruence. Qed.

Lemma lift_erasure_skeleton t t' :
  lift_erasure t t' -> annotation_skeleton t = annotation_skeleton t'.
Proof.
  induction 1 using lift_erasure_rect'; cbn in *; try congruence.
  all: repeat match goal with
    | h : All2 (fun t t' : term => annotation_skeleton t = annotation_skeleton t') _ _ |- _ =>
      rewrite (All2_skeleton_map _ _ h); clear h end; try reflexivity.
  - rewrite H H0 IHX1 IHX2. f_equal.
    match goal with h : All2 (branch_erasure_with _) _ _ |- _ => clear -h; induction h as [|b b' l l' [ctx body] _ ih] end;
      cbn; congruence.
  - f_equal. match goal with h : All2 (def_erasure_with _) _ _ |- _ => clear -h; induction h as [|d d' l l' [n [ty [body ra]]] _ ih] end;
      cbn; [reflexivity|].
    f_equal; [|exact ih]. unfold map_def_su. now rewrite n ty body ra.
  - f_equal. match goal with h : All2 (def_erasure_with _) _ _ |- _ => clear -h; induction h as [|d d' l l' [n [ty [body ra]]] _ ih] end;
      cbn; [reflexivity|].
    f_equal; [|exact ih]. unfold map_def_su. now rewrite n ty body ra.
Qed.

Lemma lift_erasure_refl t : lift_erasure t t.
Proof.
  induction t using term_forall_list_ind; try (constructor; auto; fail).
  - constructor. now apply All_All2_refl.
  - constructor. now apply All_All2_refl.
  - constructor. now apply All_All2_refl.
  - destruct X as [hpars [_ [_ hret]]]. constructor; auto.
    + now apply All_All2_refl.
    + apply All_All2_refl. eapply All_impl; [exact X0|]. intros b [_ hb]. now split.
  - constructor. apply All_All2_refl. eapply All_impl; [exact X|].
    intros d [hty hbody]. repeat split; auto.
  - constructor. apply All_All2_refl. eapply All_impl; [exact X|].
    intros d [hty hbody]. repeat split; auto.
Qed.

Lemma All2_compose {A B C} (R : A -> B -> Type) (S : B -> C -> Type) (T : A -> C -> Type)
  l1 l2 l3 :
  (forall x y z, R x y -> S y z -> T x z) -> All2 R l1 l2 -> All2 S l2 l3 -> All2 T l1 l3.
Proof.
  intros h r. induction r as [|x y l1 l2 hr r ih] in l3 |- *; intros s;
  inversion s; subst; constructor; eauto.
Qed.

Lemma lift_erasure_trans t u v : lift_erasure t u -> lift_erasure u v -> lift_erasure t v.
Proof.
  intros e. revert v.
  induction e using lift_erasure_rect'; intros v ev.
  - apply le_drop. eauto.
  - inversion ev; subst; [apply le_drop|apply le_up]; eauto.
  - exact ev.
  - exact ev.
  - inversion ev; subst. constructor.
    eapply All2_compose; [|exact X0|eassumption]. cbn. eauto.
  - exact ev.
  - inversion ev; subst. constructor; eauto.
  - inversion ev; subst. constructor; eauto.
  - inversion ev; subst. constructor; eauto.
  - inversion ev; subst. constructor; eauto.
  - exact ev.
  - inversion ev; subst. constructor.
    eapply All2_compose; [|exact X0|eassumption]. cbn. eauto.
  - inversion ev; subst. constructor.
    eapply All2_compose; [|exact X0|eassumption]. cbn. eauto.
  - inversion ev; subst. constructor; try congruence; eauto.
    + eapply All2_compose; [|exact X0|eassumption]. cbn. eauto.
    + eapply All2_compose; [|exact X2|eassumption].
      intros b b' b'' [c1 h1] [c2 h2]. split; [congruence|eauto].
  - inversion ev; subst. constructor; eauto.
  - inversion ev; subst. constructor.
    eapply All2_compose; [|exact X0|eassumption].
    intros d d' d'' [n1 [t1 [b1 r1]]] [n2 [t2 [b2 r2]]]. repeat split; try congruence; eauto.
  - inversion ev; subst. constructor.
    eapply All2_compose; [|exact X0|eassumption].
    intros d d' d'' [n1 [t1 [b1 r1]]] [n2 [t2 [b2 r2]]]. repeat split; try congruence; eauto.
  - inversion ev; subst. constructor. congruence.
Qed.

Lemma erased_context_length Γ Γ' :
  erased_context Γ = erased_context Γ' -> #|Γ| = #|Γ'|.
Proof. intros e. apply (f_equal (@length _)) in e. unfold erased_context in e. now rewrite !length_map in e. Qed.

Lemma lift_erasure_lift n m t t' :
  lift_erasure t t' -> lift_erasure (lift n m t) (lift n m t').
Proof.
  intros e. revert m.
  induction e using lift_erasure_rect'; intros m; cbn.
  all: try solve [constructor; auto].
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor; cbn; auto.
    + apply All2_map. eapply All2_impl; [exact X0|]. auto.
    + rw (erased_context_length _ _ H0). auto.
    + apply All2_map. eapply All2_impl; [exact X2|]. intros b b' [hctx hb]. cbn. split; [exact hctx|].
      rw (erased_context_length _ _ hctx). auto.
  - constructor. apply All2_map. rw (All2_length X). eapply All2_impl; [exact X0|].
    intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
  - constructor. apply All2_map. rw (All2_length X). eapply All2_impl; [exact X0|].
    intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
  - apply le_prim.
    change (tPrim (map_prim (lift n m) p)) with (lift n m (tPrim p)).
    change (tPrim (map_prim (lift n m) p')) with (lift n m (tPrim p')).
    rewrite !annotation_skeleton_lift H. reflexivity.
Qed.

Lemma lift_erasure_subst σ σ' m t t' :
  All2 lift_erasure σ σ' -> lift_erasure t t' -> lift_erasure (subst σ m t) (subst σ' m t').
Proof.
  intros hσ e. revert m.
  induction e using lift_erasure_rect'; intros m; cbn.
  all: try solve [constructor; auto].
  - destruct (Nat.leb m n); [|constructor].
    destruct (nth_error σ (n - m)) eqn:hn.
    + destruct (All2_nth_error_Some _ _ hσ hn) as [t' [hn' ht]]. rw hn'. now apply lift_erasure_lift.
    + rw (All2_nth_error_None _ hσ hn). rw (All2_length hσ). constructor.
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor; cbn; auto.
    + apply All2_map. eapply All2_impl; [exact X0|]. auto.
    + rw (erased_context_length _ _ H0). auto.
    + apply All2_map. eapply All2_impl; [exact X2|]. intros b b' [hctx hb]. cbn. split; [exact hctx|].
      rw (erased_context_length _ _ hctx). auto.
  - constructor. apply All2_map. rw (All2_length X). eapply All2_impl; [exact X0|].
    intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
  - constructor. apply All2_map. rw (All2_length X). eapply All2_impl; [exact X0|].
    intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
  - apply le_prim.
    change (tPrim (map_prim (subst σ m) p)) with (subst σ m (tPrim p)).
    change (tPrim (map_prim (subst σ' m) p')) with (subst σ' m (tPrim p')).
    rewrite !annotation_skeleton_subst H.
    now rewrite (All2_skeleton_map _ _ (All2_impl hσ lift_erasure_skeleton)).
Qed.

(** ** Spines, recursive blocks and contexts under lift erasure *)

Definition annot_erasure (a a' : app_annot) := lift_erasure a.(aa_arg) a'.(aa_arg).

Lemma lift_erasure_mkApps f f' args args' :
  lift_erasure f f' -> All2 annot_erasure args args' ->
  lift_erasure (mkApps f args) (mkApps f' args').
Proof.
  intros hf ha. induction ha in f, f', hf |- *; cbn; [exact hf|].
  apply IHha. unfold mkApp. now constructor.
Qed.

Lemma lift_erasure_app_inv na sA sB A B f a t' :
  lift_erasure (tApp na sA sB A B f a) t' ->
  ∑ na' sA' sB' A' B' f' a', (t' = tApp na' sA' sB' A' B' f' a') ×
    (lift_erasure f f' × lift_erasure a a').
Proof.
  intros e. inversion e; subst.
  eexists _, _, _, _, _, _, _. split; [reflexivity|]. split; assumption.
Qed.

Lemma lift_erasure_mkApps_inv f args t' :
  lift_erasure (mkApps f args) t' ->
  ∑ f' args', (t' = mkApps f' args') × (lift_erasure f f' × All2 annot_erasure args args').
Proof.
  induction args as [|a args IH] in f, t' |- *; cbn; intros e.
  - exists t', []. split; [reflexivity|]. split; [exact e|constructor].
  - destruct (IH _ _ e) as [g' [args' [-> [hg ha]]]].
    unfold mkApp in hg. destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hg)
      as [na' [sA' [sB' [A' [B' [f' [a' [-> [hf hx]]]]]]]]].
    exists f', (mk_app_annot na' sA' sB' A' B' a' :: args'). split; [reflexivity|].
    split; [exact hf|]. constructor; [exact hx|exact ha].
Qed.

Definition is_up (t : term) : bool := match t with tUp _ _ _ => true | _ => false end.

Lemma lift_erasure_fix_spine t t' :
  lift_erasure t t' -> is_up (fst (decompose_app t)) = false -> fix_spine t' = fix_spine t.
Proof.
  unfold fix_spine, decompose_app.
  induction 1; cbn [decompose_app_rec fst]; intros hup; try reflexivity; try discriminate hup.
  rw !fst_decompose_app_rec in hup |- *. rw !fst_decompose_app_rec in IHX1. exact (IHX1 hup).
Qed.

Lemma lift_erasure_telescope_binder k t t' na :
  lift_erasure t t' -> telescope_binder k t = Some na -> telescope_binder k t' = Some na.
Proof.
  intros e. induction e in k |- *; cbn; intros h; try discriminate h.
  all: first [ exact (IHe _ h) | destruct k; [exact h|exact (IHe2 _ h)] | exact (IHe3 _ h) ].
Qed.

Lemma lift_erasure_strip_up t t' :
  lift_erasure t t' -> lift_erasure (strip_up t) (strip_up t').
Proof.
  intros e. generalize e. induction e; intros e0; cbn [strip_up]; try exact e0.
  all: exact (IHe e).
Qed.

Lemma lift_erasure_fix_relevance mfix mfix' idx r :
  All2 (def_erasure_with lift_erasure) mfix mfix' ->
  fix_recursive_relevance mfix idx = Some r -> fix_recursive_relevance mfix' idx = Some r.
Proof.
  unfold fix_recursive_relevance. intros h.
  destruct (nth_error mfix idx) as [d|] eqn:hd; [|discriminate].
  destruct (All2_nth_error_Some _ _ h hd) as [d' [hd' [_ [hty [_ hra]]]]]. rw hd'.
  destruct (telescope_binder (rarg d) (dtype d)) as [na|] eqn:ht; cbn; [|discriminate].
  intros e.
  rw -hra (lift_erasure_telescope_binder _ _ _ _ hty ht). exact e.
Qed.

Lemma lift_erasure_fix_subst mfix mfix' :
  All2 (def_erasure_with lift_erasure) mfix mfix' ->
  All2 lift_erasure (fix_subst mfix) (fix_subst mfix').
Proof.
  intros h. unfold fix_subst. rw (All2_length h). generalize #|mfix'| as n.
  induction n; cbn; constructor; [|exact IHn]. now constructor.
Qed.

Lemma lift_erasure_cofix_subst mfix mfix' :
  All2 (def_erasure_with lift_erasure) mfix mfix' ->
  All2 lift_erasure (cofix_subst mfix) (cofix_subst mfix').
Proof.
  intros h. unfold cofix_subst. rw (All2_length h). generalize #|mfix'| as n.
  induction n; cbn; constructor; [|exact IHn]. now constructor.
Qed.

Lemma lift_erasure_unfold_fix mfix mfix' idx narg fn :
  All2 (def_erasure_with lift_erasure) mfix mfix' -> unfold_fix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_fix mfix' idx = Some (narg, fn')) × lift_erasure fn fn'.
Proof.
  intros h. unfold unfold_fix.
  destruct (nth_error mfix idx) as [d|] eqn:hd; [|discriminate]. intros e. injection e as <- <-.
  destruct (All2_nth_error_Some _ _ h hd) as [d' [hd' [_ [_ [hb hra]]]]]. rw hd'.
  eexists. split; [rw hra; reflexivity|].
  apply lift_erasure_subst; [now apply lift_erasure_fix_subst|exact hb].
Qed.

Lemma lift_erasure_unfold_cofix mfix mfix' idx narg fn :
  All2 (def_erasure_with lift_erasure) mfix mfix' -> unfold_cofix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_cofix mfix' idx = Some (narg, fn')) × lift_erasure fn fn'.
Proof.
  intros h. unfold unfold_cofix.
  destruct (nth_error mfix idx) as [d|] eqn:hd; [|discriminate]. intros e. injection e as <- <-.
  destruct (All2_nth_error_Some _ _ h hd) as [d' [hd' [_ [_ [hb hra]]]]]. rw hd'.
  eexists. split; [rw hra; reflexivity|].
  apply lift_erasure_subst; [now apply lift_erasure_cofix_subst|exact hb].
Qed.

Lemma lift_erasure_is_constructor n args args' :
  All2 annot_erasure args args' ->
  is_constructor n (map aa_arg args) = true -> is_constructor n (map aa_arg args') = true.
Proof.
  unfold is_constructor. intros h. rw !nth_error_map.
  destruct (nth_error args n) as [a|] eqn:ha; cbn; [|discriminate].
  destruct (All2_nth_error_Some _ _ h ha) as [a' [ha' e]]. rw ha'. cbn.
  unfold annot_erasure in e. destruct e; cbn; easy.
Qed.

(** Local definitions erase alike when their bodies do; the types of a
    context are not read by [expand_lets]. *)
Definition body_erasure (d d' : context_decl) : Type :=
  match d.(decl_body), d'.(decl_body) with
  | Some b, Some b' => lift_erasure b b'
  | None, None => True
  | _, _ => False
  end.

Lemma body_erasure_refl Γ : All2 body_erasure Γ Γ.
Proof.
  apply All2_refl. intros d. unfold body_erasure. destruct (decl_body d); [apply lift_erasure_refl|exact I].
Qed.

Lemma body_erasure_assumptions Γ Γ' :
  All2 body_erasure Γ Γ' -> context_assumptions Γ = context_assumptions Γ'.
Proof.
  induction 1 as [|d d' Γ Γ' hd _ ih]; [reflexivity|]. unfold body_erasure in hd. cbn.
  destruct (decl_body d), (decl_body d'); easy.
Qed.

Lemma lift_erasure_extended_subst Γ Γ' k :
  All2 body_erasure Γ Γ' -> All2 lift_erasure (extended_subst Γ k) (extended_subst Γ' k).
Proof.
  intros h. induction h as [|d d' Γ Γ' hd h ih] in k |- *; cbn; [constructor|].
  unfold body_erasure in hd.
  destruct (decl_body d) as [b|], (decl_body d') as [b'|]; try easy; constructor; auto.
  - rw (body_erasure_assumptions _ _ h) (All2_length (ih k)).
    apply lift_erasure_subst; [apply ih|]. now apply lift_erasure_lift.
  - constructor.
Qed.

Lemma lift_erasure_subst_context σ σ' k Γ Γ' :
  All2 lift_erasure σ σ' -> All2 body_erasure Γ Γ' ->
  All2 body_erasure (subst_context σ k Γ) (subst_context σ' k Γ').
Proof.
  intros hσ h. induction h as [|d d' Γ Γ' hd h ih]; [constructor|].
  rw !subst_context_snoc (All2_length h). constructor; [|exact ih].
  unfold body_erasure in hd |- *. destruct d as [na [b|] ty], d' as [na' [b'|] ty']; cbn in *; try easy.
  now apply lift_erasure_subst.
Qed.

Lemma lift_erasure_expand_lets Γ Γ' t t' :
  All2 body_erasure Γ Γ' -> lift_erasure t t' ->
  lift_erasure (expand_lets Γ t) (expand_lets Γ' t').
Proof.
  intros h e. unfold expand_lets, expand_lets_k.
  rw (body_erasure_assumptions _ _ h) (All2_length h).
  apply lift_erasure_subst; [now apply lift_erasure_extended_subst|]. now apply lift_erasure_lift.
Qed.

Lemma All2_skipn {A B} (R : A -> B -> Type) n l l' :
  All2 R l l' -> All2 R (skipn n l) (skipn n l').
Proof.
  intros h. induction h in n |- *; destruct n; cbn; try constructor; auto.
Qed.

Lemma lift_erasure_iota ind mdecl cdecl npar (p p' : predicate term) args args' br br' :
  p.(puinst) = p'.(puinst) -> All2 lift_erasure p.(pparams) p'.(pparams) ->
  All2 lift_erasure args args' -> lift_erasure br.(bbody) br'.(bbody) ->
  lift_erasure (positivity_iota_red ind mdecl cdecl npar p args br)
    (positivity_iota_red ind mdecl cdecl npar p' args' br').
Proof.
  intros hu hpars hargs hbody. unfold positivity_iota_red, pre_case_branch_context_gen, inst_case_context.
  apply lift_erasure_subst; [apply All2_rev; now apply All2_skipn|].
  apply lift_erasure_expand_lets; [|exact hbody].
  rw hu. apply lift_erasure_subst_context; [now apply All2_rev|]. apply body_erasure_refl.
Qed.

(** ** Inversion at a head that is not a lift *)

Ltac le_inv := intros e; inversion e; subst.

Lemma lift_erasure_lambda_inv na sA sB A B b t' :
  lift_erasure (tLambda na sA sB A B b) t' ->
  ∑ sA' sB' A' B' b', (t' = tLambda na sA' sB' A' B' b') × lift_erasure b b'.
Proof. le_inv. eexists _, _, _, _, _. split; [reflexivity|assumption]. Qed.

Lemma lift_erasure_letin_inv na s b A t T t' :
  lift_erasure (tLetIn na s b A t T) t' ->
  ∑ s' b' A' u T', (t' = tLetIn na s' b' A' u T') × (lift_erasure b b' × lift_erasure t u).
Proof. le_inv. eexists _, _, _, _, _. split; [reflexivity|split; assumption]. Qed.

Lemma lift_erasure_const_inv c u t' : lift_erasure (tConst c u) t' -> t' = tConst c u.
Proof. le_inv. reflexivity. Qed.

Lemma lift_erasure_construct_inv ind k u args t' :
  lift_erasure (tConstruct ind k u args) t' ->
  ∑ args', (t' = tConstruct ind k u args') × All2 lift_erasure args args'.
Proof. le_inv. eexists. split; [reflexivity|assumption]. Qed.

Lemma lift_erasure_case_inv ci p c brs t' :
  lift_erasure (tCase ci p c brs) t' ->
  ∑ p' c' brs', (t' = tCase ci p' c' brs') ×
    ((p.(puinst) = p'.(puinst)) × (All2 lift_erasure p.(pparams) p'.(pparams) ×
    ((erased_context p.(pcontext) = erased_context p'.(pcontext)) ×
    (lift_erasure p.(preturn) p'.(preturn) × (lift_erasure c c' ×
    All2 (branch_erasure_with lift_erasure) brs brs'))))).
Proof. le_inv. eexists _, _, _. split; [reflexivity|]. repeat split; assumption. Qed.

Lemma lift_erasure_proj_inv p u pars s c t' :
  lift_erasure (tProj p u pars s c) t' ->
  ∑ u' pars' s' c', (t' = tProj p u' pars' s' c') × lift_erasure c c'.
Proof. le_inv. eexists _, _, _, _. split; [reflexivity|assumption]. Qed.

Lemma lift_erasure_ind_inv ind u args t' :
  lift_erasure (tInd ind u args) t' ->
  ∑ args', (t' = tInd ind u args') × All2 lift_erasure args args'.
Proof. le_inv. eexists. split; [reflexivity|assumption]. Qed.

Lemma lift_erasure_prod_inv na sA sB A B t' :
  lift_erasure (tProd na sA sB A B) t' ->
  ∑ sA' sB' A' B', (t' = tProd na sA' sB' A' B') × (lift_erasure A A' × lift_erasure B B').
Proof. le_inv. eexists _, _, _, _. split; [reflexivity|split; assumption]. Qed.

Lemma lift_erasure_letin_full_inv na s b A t T t' :
  lift_erasure (tLetIn na s b A t T) t' ->
  ∑ s' b' A' u T', (t' = tLetIn na s' b' A' u T') ×
    (lift_erasure b b' × (lift_erasure A A' × lift_erasure t u)).
Proof. le_inv. eexists _, _, _, _, _. split; [reflexivity|repeat split; assumption]. Qed.

(** A lift is either dropped or kept. *)
Lemma lift_erasure_up_inv s s' A t' :
  lift_erasure (tUp s s' A) t' ->
  lift_erasure A t' + ∑ r r' A', (t' = tUp r r' A') × lift_erasure A A'.
Proof. le_inv; [left; assumption|right; eexists _, _, _; split; [reflexivity|assumption]]. Qed.

Lemma lift_erasure_arguments kn Γ Γ' args args'
    (related : All2 lift_erasure args args')
    (closed : forallb (closedn #|Γ'|) args')
    (absent : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args) :
  All (fun occurrence_term => Box (no_block_occ kn Γ' occurrence_term)) args'.
Proof.
  eapply same_annotations_arguments; [|exact closed|exact absent].
  apply All2_skeleton_map. eapply All2_impl; [exact related|]. apply lift_erasure_skeleton.
Qed.

Lemma lift_erasure_fix_inv mfix idx t' :
  lift_erasure (tFix mfix idx) t' ->
  ∑ mfix', (t' = tFix mfix' idx) × All2 (def_erasure_with lift_erasure) mfix mfix'.
Proof. le_inv. eexists. split; [reflexivity|assumption]. Qed.

Lemma lift_erasure_cofix_inv mfix idx t' :
  lift_erasure (tCoFix mfix idx) t' ->
  ∑ mfix', (t' = tCoFix mfix' idx) × All2 (def_erasure_with lift_erasure) mfix mfix'.
Proof. le_inv. eexists. split; [reflexivity|assumption]. Qed.

Lemma All2_split_cons {A B} (R : A -> B -> Type) pre a suffix l' :
  All2 R (pre ++ a :: suffix) l' ->
  ∑ pre' a' suffix', (l' = pre' ++ a' :: suffix') ×
    (All2 R pre pre' × (R a a' × All2 R suffix suffix')).
Proof.
  induction pre as [|x pre IH] in l' |- *; cbn; intros h; destruct l' as [|y l']; try (inversion h; fail).
  - inversion h; subst. exists [], y, l'. split; [reflexivity|]. split; [constructor|split; assumption].
  - inversion h; subst. destruct (IH l' X0) as [pre' [a' [suffix' [-> [hp [ha hs]]]]]].
    exists (y :: pre'), a', suffix'. split; [reflexivity|]. split; [constructor; assumption|split; assumption].
Qed.

(** ** Simulation *)

Section Simulation.
Context (Σ : global_env_ext).

(** A step of the side with more lifts is matched by at most one step of
    the side with fewer, to reducts that are again related. A step that only
    drops a lift the other side has already dropped is matched by no step.
    When a step is matched, whether the head is a fixpoint's spine is read
    alike on both sides. *)
Ltac spine := first [reflexivity|apply lift_erasure_fix_spine; [eassumption|]];
  first [reflexivity|unfold decompose_app; rw decompose_app_rec_mkApps; reflexivity].

Theorem lift_erasure_step_simulation Γ Γ' t u t' :
  positivity_step Σ Γ t u -> lift_erasure t t' ->
  lift_erasure u t' +
  ∑ u', (positivity_step Σ Γ' t' u' × lift_erasure u u') × (fix_spine t' = fix_spine t).
Proof.
  intros st. induction st in t' |- *; intros hle.
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_lambda_inv _ _ _ _ _ _ _ hf) as [sA2 [sB2 [A2 [B2 [b2 [-> hb]]]]]].
    right. eexists. split; [|spine]. split; [apply pos_beta|]. apply lift_erasure_subst; [|exact hb]. now repeat constructor.
  - destruct (lift_erasure_letin_inv _ _ _ _ _ _ _ hle) as [s1 [b1 [A1 [t1 [T1 [-> [hb ht]]]]]]].
    right. eexists. split; [|spine]. split; [apply pos_zeta|]. apply lift_erasure_subst; [|exact ht]. now repeat constructor.
  - rw (lift_erasure_const_inv _ _ _ hle). right. eexists. split; [|spine]. split; [eapply pos_delta; eassumption|].
    apply lift_erasure_refl.
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [_ [_ [hc hbrs]]]]]]]]].
    destruct (lift_erasure_construct_inv _ _ _ _ _ hc) as [args1 [-> hargs]].
    destruct (All2_nth_error_Some _ _ hbrs ltac:(eassumption)) as [br1 [hbr1 [hctx hbody]]].
    right. eexists. split; [|spine]. split.
    + eapply pos_iota; try eassumption.
      * rw -(All2_length hargs). assumption.
      * rw -(All2_length hpars). assumption.
      * rw -(erased_context_length _ _ hctx). assumption.
    + apply lift_erasure_iota; assumption.
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_mkApps_inv _ _ _ hc) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_cofix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_cofix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    right. eexists. split; [|spine]. split; [eapply pos_cofix_proj; exact hfn1|].
    apply le_proj. now apply lift_erasure_mkApps.
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_construct_inv _ _ _ _ _ hc) as [args1 [-> hargs]].
    destruct (All2_nth_error_Some _ _ hargs ltac:(eassumption)) as [arg1 [harg1 harg]].
    right. eexists. split; [|spine]. split; [eapply pos_proj; exact harg1|exact harg].
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    right. eexists. split; [|spine]. split.
    + eapply pos_fix.
      * exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
      * exact hfn1.
      * exact (lift_erasure_is_constructor _ _ _ hargs ltac:(eassumption)).
    + now apply lift_erasure_mkApps.
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    destruct (All2_split_cons _ _ _ _ _ hargs) as [pre1 [a1 [suffix1 [-> [hpre [ha hsuffix]]]]]].
    destruct (IHst _ ha) as [ha2|[a2 [[sta ha2] _]]].
    + left. apply lift_erasure_mkApps; [now constructor|].
      apply All2_app; [exact hpre|]. constructor; [exact ha2|exact hsuffix].
    + right. eexists. split; [|spine]. split.
      * eapply pos_fix_arg.
        -- exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
        -- exact hfn1.
        -- rw -(All2_length hpre). assumption.
        -- exact sta.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact ha2|exact hsuffix].
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hf) as [hf'|[r [r' [f2 [-> hf']]]]].
    + left. now constructor.
    + right. eexists. split; [split; [apply pos_up_app|now constructor]|reflexivity].
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [hctx [hret [hc hbrs]]]]]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hc) as [hc'|[r [r' [c2 [-> hc']]]]].
    + left. now constructor.
    + right. eexists. split; [split; [eapply pos_up_case; eassumption|now constructor]|reflexivity].
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hc) as [hc'|[r [r' [c2 [-> hc']]]]].
    + left. now constructor.
    + right. eexists. split; [split; [apply pos_up_proj|now constructor]|reflexivity].
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    destruct (All2_split_cons _ _ _ _ _ hargs) as [pre1 [a1 [suffix1 [-> [hpre [ha hsuffix]]]]]].
    unfold annot_erasure in ha.
    match goal with H : aa_arg a = tUp _ _ _ |- _ => rw H in ha end.
    destruct (lift_erasure_up_inv _ _ _ _ ha) as [ha'|[r [r' [x1 [harg1 hx]]]]].
    + left. apply lift_erasure_mkApps; [now constructor|].
      apply All2_app; [exact hpre|]. constructor; [exact ha'|exact hsuffix].
    + right. eexists. split; [|spine]. split.
      * eapply pos_up_fix_arg.
        -- exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
        -- exact hfn1.
        -- rw -(All2_length hpre). assumption.
        -- exact harg1.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact hx|exact hsuffix].
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (IHst _ hf) as [hf2|[f2 [[stf hf2] spine_eq]]].
    + left. now constructor.
    + right. eexists. split; [split|].
      * apply pos_step_app; [|exact stf]. rw spine_eq. assumption.
      * now constructor.
      * rw !fix_spine_app. exact spine_eq.
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [hctx [hret [hc hbrs]]]]]]]]].
    destruct (IHst _ hc) as [hc2|[c2 [[stc hc2] _]]].
    + left. now constructor.
    + right. eexists. split; [split; [eapply pos_step_case; eassumption|now constructor]|reflexivity].
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (IHst _ hc) as [hc2|[c2 [[stc hc2] _]]].
    + left. now constructor.
    + right. eexists. split; [split; [apply pos_step_proj; exact stc|now constructor]|reflexivity].
Qed.

Corollary lift_erasure_reduction_simulation Γ Γ' t u t' :
  positivity_reduction Σ Γ t u -> lift_erasure t t' ->
  ∑ u', positivity_reduction Σ Γ' t' u' × lift_erasure u u'.
Proof.
  intros red. induction red in t' |- *; intros e.
  - exists t'. split; [constructor|exact e].
  - destruct (lift_erasure_step_simulation Γ Γ' _ _ _ p e) as [e'|[u' [[st e'] _]]].
    + exact (IHred _ e').
    + destruct (IHred _ e') as [v' [red' e'']].
      exists v'. split; [econstructor; eassumption|exact e''].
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
    |na sA sB A B s s' f a
    |ci p s s' c brs mdecl idecl lookup relevant
    |p u pars s0 s s' c
    |mfix idx pre a suffix s s' x narg fn fixrel unfold count harg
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
  - cbn in cl |- *. exact cl.
  - cbn in cl |- *. exact cl.
  - cbn in cl |- *. exact cl.
  - rw closedn_mkApps in cl. move/andP: cl=> [head arguments].
    rw forallb_app in arguments. move/andP: arguments=> [before rest].
    cbn in rest. move/andP: rest=> [annot after].
    unfold test_annot_k in annot. move/andP: annot=> [/andP [dom cod] arg].
    rw closedn_mkApps head forallb_app before /=. rw after andb_true_r.
    unfold test_annot_k. cbn. rw dom cod /=. rw harg in arg. exact arg.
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
