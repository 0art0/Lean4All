(* Distributed under the terms of the MIT license. *)
(** Multi-argument beta reduction on Template syntax.

    [beta_spine newest older body args] peels one lambda of [body] for each
    pending argument and performs a single simultaneous substitution of all
    consumed arguments. Iterated single-argument beta traverses the copies of
    earlier arguments again at each later step; on open terms this repeated
    reindexing dominates. The simultaneous substitution traverses the body
    once.

    Template substitution rebuilds every application node through [mkApps].
    Iterated beta therefore applies [subst [] 0] (the [mkApps] normal form)
    to every argument that a later beta step traverses, that is to every
    consumed argument except the last one. [beta_spine] reproduces this
    exactly: an argument is normalized once, when the next lambda is peeled,
    so that its result is the term iterated beta would reach.

    When the arguments outlast the lambdas of [body] and the substitution
    exposes a lambda, [beta_spine] continues with that lambda, as the weak
    head machine would. This keeps the extension of a spine by pending
    arguments syntactic ([beta_spine_app]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.PCUIC Require PCUICAstUtils.
From Stdlib Require Import Lia.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".

Fixpoint beta_spine (newest : term) (older : list term) (body : term) (args : list term) : term :=
 match args with
 | [] => TemplateSyntaxSharing.shared_subst (newest :: older) 0 body
 | a :: rest =>
   match body with
   | tLambda _ _ inner => beta_spine a (TemplateSyntaxSharing.shared_subst [] 0 newest :: older) inner rest
   | _ =>
     match TemplateSyntaxSharing.shared_subst (newest :: older) 0 body with
     | tLambda _ _ inner => beta_spine a [] inner rest
     | reduct => mkApps reduct args
     end
   end
 end.

(** ** Substitution facts for Template syntax *)

Lemma beta_lift_mkApps n k f l :
 lift n k (mkApps f l) = mkApps (lift n k f) (List.map (lift n k) l).
Proof.
 destruct l as [|x l]; [reflexivity|].
 destruct f; cbn; try reflexivity.
 now rw List.map_app.
Qed.

Lemma beta_subst_mkApps s k f l :
 subst s k (mkApps f l) = mkApps (subst s k f) (List.map (subst s k) l).
Proof.
 destruct l as [|x l]; [reflexivity|].
 destruct f; cbn; try reflexivity.
 rw List.map_app. now rw -mkApps_app.
Qed.

Definition beta_map_comp {A} (f g h : A -> A) (same : forall x, f (g x) = h x) :
 forall l, List.map f (List.map g l) = List.map h l :=
 fix go l := match l with
 | [] => eq_refl
 | x :: l => f_equal2 cons (same x) (go l) end.

Definition beta_option_comp {A} (f g h : A -> A) (same : forall x, f (g x) = h x) (o : option A) :
 option_map f (option_map g o) = option_map h o :=
 match o with Some x => f_equal Some (same x) | None => eq_refl end.

Definition beta_predicate_comp (f g h f' g' h' : term -> term)
 (same : forall x, f (g x) = h x) (same' : forall x, f' (g' x) = h' x) (p : predicate term) :
 map_predicate id f f' (map_predicate id g g' p) = map_predicate id h h' p.
Proof.
 destruct p as [u ps ctx ret inv]. unfold map_predicate. cbn.
 rw (beta_map_comp f g h same ps) (same' ret).
 rw (beta_option_comp (List.map f) (List.map g) (List.map h) (beta_map_comp f g h same) inv).
 reflexivity.
Defined.

Definition beta_branches_comp (f g h : nat -> term -> term) k1 k2 k3
 (same : forall n x, f (n + k1) (g (n + k2) x) = h (n + k3) x) (brs : list (branch term)) :
 List.map (fun b => map_branch (f (#|bcontext b| + k1)) b)
  (List.map (fun b => map_branch (g (#|bcontext b| + k2)) b) brs) =
 List.map (fun b => map_branch (h (#|bcontext b| + k3)) b) brs.
Proof.
 apply beta_map_comp. intros [ctx body]. unfold map_branch. cbn.
 now rw (same #|ctx| body).
Defined.

Definition beta_defs_comp (f g h f' g' h' : term -> term)
 (same : forall x, f (g x) = h x) (same' : forall x, f' (g' x) = h' x) (defs : list (def term)) :
 List.map (map_def f f') (List.map (map_def g g') defs) = List.map (map_def h h') defs.
Proof.
 apply beta_map_comp. intros [na ty body arg]. unfold map_def. cbn.
 now rw (same ty) (same' body).
Defined.

Definition beta_map_comp2 {A} (f g f' g' : A -> A) (same : forall x, f (g x) = f' (g' x)) :
 forall l, List.map f (List.map g l) = List.map f' (List.map g' l) :=
 fix go l := match l with
 | [] => eq_refl
 | x :: l => f_equal2 cons (same x) (go l) end.

Definition beta_predicate_comp2 (f g f' g' F G F' G' : term -> term)
 (same : forall x, f (g x) = f' (g' x)) (same' : forall x, F (G x) = F' (G' x)) (p : predicate term) :
 map_predicate id f F (map_predicate id g G p) = map_predicate id f' F' (map_predicate id g' G' p).
Proof.
 destruct p as [u ps ctx ret inv]. unfold map_predicate. cbn.
 rw (beta_map_comp2 f g f' g' same ps) (same' ret).
 destruct inv as [inv|]; cbn; [|reflexivity].
 now rw (beta_map_comp2 f g f' g' same inv).
Defined.

Definition beta_branches_comp2 (f g f' g' : nat -> term -> term) k1 k2 k1' k2'
 (same : forall n x, f (n + k1) (g (n + k2) x) = f' (n + k1') (g' (n + k2') x)) (brs : list (branch term)) :
 List.map (fun b => map_branch (f (#|bcontext b| + k1)) b)
  (List.map (fun b => map_branch (g (#|bcontext b| + k2)) b) brs) =
 List.map (fun b => map_branch (f' (#|bcontext b| + k1')) b)
  (List.map (fun b => map_branch (g' (#|bcontext b| + k2')) b) brs).
Proof.
 apply beta_map_comp2. intros [ctx body]. unfold map_branch. cbn.
 now rw (same #|ctx| body).
Defined.

Definition beta_defs_comp2 (f g f' g' F G F' G' : term -> term)
 (same : forall x, f (g x) = f' (g' x)) (same' : forall x, F (G x) = F' (G' x)) (defs : list (def term)) :
 List.map (map_def f F) (List.map (map_def g G) defs) = List.map (map_def f' F') (List.map (map_def g' G') defs).
Proof.
 apply beta_map_comp2. intros [na ty body arg]. unfold map_def. cbn.
 now rw (same ty) (same' body).
Defined.

Ltac beta_solve IH := 
    unfold Ast.map_predicate, Ast.map_branch, TemplateBasicAst.map_def;
    cbn; autorewrite with map;
    unfold Ast.tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
    try (match goal with |- context [Ast.pinvert ?p] =>
      let o := fresh in set (o := Ast.pinvert p) in *; clearbody o; destruct o; cbn in * end);
    PCUICAstUtils.solve_all; try easy;
    try (repeat progress (f_equal; PCUICAstUtils.solve_all)).

(** Substituting above a lift that skips the substituted indices only
    normalizes application nodes. *)
Lemma beta_subst_lift s n k p t : k <= p -> p <= n + k ->
 subst s p (lift (#|s| + n) k t) = lift n k (subst [] k t).
Proof.
  induction t in k, p |- * using TemplateSyntaxEquality.term_forall_list_rect; intros kp pn;
    cbn [Ast.subst Ast.lift];
    try rw beta_lift_mkApps; beta_solve idtac.
  destruct (Nat.leb_spec k n0) as [le|lt]; cbn.
  - destruct (Nat.leb_spec p (#|s| + n + n0)).
    2:{ lia. }
    assert (E : nth_error s (#|s| + n + n0 - p) = None).
    { apply nth_error_None. lia. }
    rw E. cbn. rw Nat.sub_0_r.
    replace (nth_error (@nil term) (n0 - k)) with (@None term) by now destruct (n0 - k). cbn.
    destruct (Nat.leb_spec k n0); [|lia]. f_equal. lia.
  - destruct (Nat.leb_spec p n0); [lia|]. cbn.
    destruct (Nat.leb_spec k n0); [lia|]. reflexivity.
Qed.

(** Composition of two substitutions: an outer substitution of [l] at [k]
    after an inner substitution of [s] just above it is one substitution of
    [l ++ s]; the inner terms are traversed by the outer substitution, which
    only normalizes their application nodes. *)
Lemma beta_subst_subst l s k k' t : k' = k + #|l| ->
 subst l k (subst s k' t) = subst (l ++ List.map (subst [] 0) s) k t.
Proof.
  induction t in k, k' |- * using TemplateSyntaxEquality.term_forall_list_rect; intros ->;
    cbn [Ast.subst];
    try rw beta_subst_mkApps; beta_solve idtac.
  destruct (Nat.leb_spec (k + #|l|) n) as [ge|lt].
  - destruct (Nat.leb_spec k n); [|lia].
    rw (nth_error_app2 l); [lia|]. rw nth_error_map.
    replace (n - k - #|l|) with (n - (k + #|l|)) by lia.
    destruct (nth_error s (n - (k + #|l|))) as [b|] eqn:E; cbn.
    + replace (k + #|l|) with (#|l| + k) by lia.
      rw (beta_subst_lift l k 0 k b); [lia|lia|]. reflexivity.
    + apply nth_error_None in E.
      destruct (Nat.leb_spec k (n - #|s|)); [|lia].
      rw (proj2 (nth_error_None l (n - #|s| - k))); [lia|].
      rw length_app length_map. f_equal. lia.
  - cbn. destruct (Nat.leb_spec k n); [|reflexivity].
    rw (nth_error_app1 l); [lia|].
    destruct (nth_error l (n - k)) eqn:E; [reflexivity|].
    apply nth_error_None in E. lia.
Qed.

Lemma beta_norm_idem t : subst [] 0 (subst [] 0 t) = subst [] 0 t.
Proof. exact (beta_subst_subst [] [] 0 0 t eq_refl). Qed.

Lemma beta_norm_list_idem l : List.map (subst [] 0) (List.map (subst [] 0) l) = List.map (subst [] 0) l.
Proof. exact (beta_map_comp _ _ _ beta_norm_idem l). Qed.

Lemma beta_spine_cons_other a older body c rest :
 (forall na A inner, body <> tLambda na A inner) ->
 beta_spine a older body (c :: rest) =
 match subst (a :: older) 0 body with
 | tLambda _ _ inner => beta_spine c [] inner rest
 | reduct => mkApps reduct (c :: rest)
 end.
Proof.
 intros other. destruct body as [ | | | | | | na A inner | | | | | | | | | | | | | | | ];
 try reflexivity. exfalso. exact (other na A inner eq_refl).
Qed.

(** Peeling the lambdas of a substituted body is substituting into the peeled
    lambdas: the syntactic agreement behind the fusion of spines. *)
Lemma beta_spine_subst args : forall a older s X,
 List.map (subst [] 0) older = older ->
 beta_spine a older (subst s (S #|older|) X) args = beta_spine a (older ++ List.map (subst [] 0) s) X args.
Proof.
 induction args as [|c args IH]; intros a older s X normal.
 - cbn [beta_spine]. exact (beta_subst_subst (a :: older) s 0 (S #|older|) X eq_refl).
 - assert (lambda_or_other : (exists na A Z, X = tLambda na A Z) \/ (forall na A Z, X <> tLambda na A Z)).
   { destruct X as [ | | | | | | na A Z | | | | | | | | | | | | | | | ];
     first [left; now do 3 eexists|right; intros; discriminate]. }
   destruct lambda_or_other as [[na [A [Z ->]]]|other].
   + cbn [subst beta_spine]. rw !TemplateSyntaxSharing.shared_subst_exact.
     change (S (S #|older|)) with (S #|subst [] 0 a :: older|).
     rw IH; cbn [List.map app]; try rw beta_norm_idem normal; reflexivity.
   + rw (beta_spine_cons_other a (older ++ List.map (subst [] 0) s) X c args other).
     change (a :: older ++ List.map (subst [] 0) s) with ((a :: older) ++ List.map (subst [] 0) s).
     rw -(beta_subst_subst (a :: older) s 0 (S #|older|) X eq_refl).
     destruct (subst s (S #|older|) X) as [ | | | | | | na A Z | | | | | | | | | | | | | | | ] eqn:E;
       try (rw beta_spine_cons_other; solve [reflexivity|intros; discriminate]).
     cbn [beta_spine subst]. rw !TemplateSyntaxSharing.shared_subst_exact.
     pose proof (IH c [] (a :: older) Z eq_refl) as step. cbn [length app List.map] in step.
     rw step. cbn [List.map]. rw normal. reflexivity.
Qed.

(** Pending arguments appended to a multi-argument beta step either extend
    its spine, or meet a lambda the step returned, whose beta step is then
    the extended spine. *)
Lemma beta_spine_app args : forall a older body extra,
 List.map (subst [] 0) older = older ->
 mkApps (beta_spine a older body args) extra = beta_spine a older body (args ++ extra) \/
 exists na A X e rest,
  mkApps (beta_spine a older body args) extra = tApp (tLambda na A X) (e :: rest) /\
  beta_spine a older body (args ++ extra) = beta_spine e [] X rest.
Proof.
 induction args as [|c args IH]; intros a older body extra normal.
 - destruct extra as [|e rest]; [left; reflexivity|].
   assert (lambda_or_other : (exists na A Z, body = tLambda na A Z) \/ (forall na A Z, body <> tLambda na A Z)).
   { destruct body as [ | | | | | | na A Z | | | | | | | | | | | | | | | ];
     first [left; now do 3 eexists|right; intros; discriminate]. }
   destruct lambda_or_other as [[na [A [Z ->]]]|other].
   + right. cbn [beta_spine subst app]. rw !TemplateSyntaxSharing.shared_subst_exact.
     do 5 eexists. split; [reflexivity|].
     pose proof (beta_spine_subst rest e [] (a :: older) Z eq_refl) as fused.
     cbn [length app List.map] in fused. rw fused. rw normal. reflexivity.
   + cbn [app]. rw (beta_spine_cons_other a older body e rest other).
     cbn [beta_spine]. rw !TemplateSyntaxSharing.shared_subst_exact.
     destruct (subst (a :: older) 0 body) as [ | | | | | | na A Z | | | | | | | | | | | | | | | ];
       try (left; reflexivity).
     right. do 5 eexists. split; reflexivity.
 - assert (lambda_or_other : (exists na A Z, body = tLambda na A Z) \/ (forall na A Z, body <> tLambda na A Z)).
   { destruct body as [ | | | | | | na A Z | | | | | | | | | | | | | | | ];
     first [left; now do 3 eexists|right; intros; discriminate]. }
   destruct lambda_or_other as [[na [A [Z ->]]]|other].
   + cbn [beta_spine app]. rw !TemplateSyntaxSharing.shared_subst_exact.
     apply IH. cbn [List.map]. rw beta_norm_idem normal. reflexivity.
   + cbn [app]. rw (beta_spine_cons_other a older body c args other).
     rw (beta_spine_cons_other a older body c (args ++ extra) other).
     destruct (subst (a :: older) 0 body) as [ | | | | | | na A Z | | | | | | | | | | | | | | | ];
       try (left; rw mkApps_app; reflexivity).
     apply IH. reflexivity.
Qed.
