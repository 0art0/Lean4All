(* Distributed under the terms of the MIT license. *)
(** * Computing the reduction positivity checking uses

    [head_reduct] computes the reduct of [positivity_step] when the term has
    one: it contracts the redex at the head of the term, or the one that
    blocks a match, a projection or a fixpoint on its recursive argument.
    The recursion is bounded by fuel, because a fixpoint's recursive argument
    is read off its spine and is not a structural subterm of the node the
    search stands at; [S (size t)] is always enough ([head_reduct_finds]).
    It returns a plain term, and [head_reduct_sound] supplies the step, so
    that statements about the search are statements about a function.

    Iterated, it computes the weak-head normal form positivity reads an
    argument's type at, as Lean's [whnf] and Rocq's [whd_all] do in their
    positivity checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize PCUICTyping.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma nth_error_split_at {A} (l : list A) n (a : A) :
  nth_error l n = Some a -> l = firstn n l ++ a :: skipn (S n) l /\ #|firstn n l| = n.
Proof.
  induction l in n |- *; destruct n; cbn; try discriminate.
  - intros [= ->]. split; reflexivity.
  - intro found. destruct (IHl n found) as [decomposed count]. split.
    + now rw -decomposed.
    + now rw count.
Qed.

(** The head of a spine does not depend on the arguments already read. *)
Lemma decompose_app_rec_head t l :
  fst (decompose_app_rec t l) = fst (decompose_app t).
Proof.
  induction t in l |- *; try reflexivity.
  cbn [decompose_app_rec]. unfold decompose_app. cbn [decompose_app_rec].
  now rw !IHt3.
Qed.

Lemma fix_spine_app na sA sB A B f a :
  fix_spine (tApp na sA sB A B f a) = fix_spine f.
Proof.
  unfold fix_spine, decompose_app. cbn [decompose_app_rec].
  now rw decompose_app_rec_head.
Qed.

Section Reduce.
Context (Σ : global_env_ext).

(** A step at a fixpoint applied to [args], from the point where the spine
    has been read: when the recursive argument is relevant, unfold the
    fixpoint if that argument is a constructor, and otherwise reduce it. *)
Definition fix_reduct (recurse : term -> option term) mfix idx (args : list app_annot) :
    option term :=
  match fix_recursive_relevance mfix idx, unfold_fix mfix idx with
  | Some Relevant, Some (narg, fn) =>
    match nth_error args narg with
    | Some a =>
      if is_constructor narg (map aa_arg args) then Some (mkApps fn args)
      else option_map (fun a' => mkApps (tFix mfix idx)
        (firstn narg args ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
          a.(aa_dom) a.(aa_cod) a' :: skipn (S narg) args))
        (recurse a.(aa_arg))
    | None => None
    end
  | _, _ => None
  end.

Fixpoint head_reduct (fuel : nat) (Γ : context) (t : term) {struct fuel} : option term :=
  match fuel with
  | 0 => None
  | S fuel =>
    match t with
    | tLetIn na sB b B body T => Some (body {0 := b})
    | tConst c inst =>
      match lookup_env Σ c with
      | Some (ConstantDecl decl) =>
        match decl.(cst_body) with
        | Some body => if closedn 0 body then Some body@[inst] else None
        | None => None
        end
      | _ => None
      end
    | tApp na sA sB A B f a =>
      if fix_spine f then
        match decompose_app t with
        | (tFix mfix idx, args) => fix_reduct (head_reduct fuel Γ) mfix idx args
        | _ => None
        end
      else
        match f with
        | tLambda _ _ _ _ _ body => Some (body {0 := a})
        | _ => option_map (fun f' => tApp na sA sB A B f' a) (head_reduct fuel Γ f)
        end
    | tCase ci p c brs =>
      match lookup_inductive Σ ci.(ci_ind) with
      | Some (mdecl, idecl) =>
        match idecl.(ind_relevance) with
        | Relevant =>
          match c with
          | tConstruct ind k u args =>
            if eqb ind ci.(ci_ind) then
              match nth_error idecl.(ind_ctors) k, nth_error brs k with
              | Some cdecl, Some br =>
                if Nat.eqb #|args| (ci.(ci_npar) + context_assumptions cdecl.(cstr_args)) &&
                   Nat.eqb #|p.(pparams)| mdecl.(ind_npars) &&
                   closedn_ctx mdecl.(ind_npars) (cstr_branch_context ci.(ci_ind) mdecl cdecl) &&
                   Nat.eqb #|br.(bcontext)| #|cdecl.(cstr_args)|
                then Some (positivity_iota_red ci.(ci_ind) mdecl cdecl ci.(ci_npar) p args br)
                else None
              | _, _ => None
              end
            else None
          | _ => option_map (fun c' => tCase ci p c' brs) (head_reduct fuel Γ c)
          end
        | Irrelevant => None
        end
      | None => None
      end
    | tProj p inst pars s c =>
      match c with
      | tConstruct ind k u' args =>
        if eqb ind p.(proj_ind) && Nat.eqb k 0
        then nth_error args (p.(proj_npars) + p.(proj_arg)) else None
      | _ =>
        match decompose_app c with
        | (tCoFix mfix idx, args) =>
          option_map (fun '(narg, fn) => tProj p inst pars s (mkApps fn args))
            (unfold_cofix mfix idx)
        | _ => option_map (fun c' => tProj p inst pars s c') (head_reduct fuel Γ c)
        end
      end
    | _ => None
    end
  end.

Ltac option_map_some h :=
  match type of h with
  | option_map _ ?o = Some _ =>
    let r := fresh "reduced" in
    destruct o eqn:r; cbn in h; [injection h as <-|discriminate h]
  end.

Lemma fix_reduct_sound recurse Γ mfix idx args u :
  (forall t u, recurse t = Some u -> positivity_step Σ Γ t u) ->
  fix_reduct recurse mfix idx args = Some u ->
  positivity_step Σ Γ (mkApps (tFix mfix idx) args) u.
Proof.
  intros rec found. unfold fix_reduct in found.
  destruct (fix_recursive_relevance mfix idx) as [[|]|] eqn:relevant;
    try (destruct (unfold_fix mfix idx) as [[]|]; discriminate).
  destruct (unfold_fix mfix idx) as [[narg fn]|] eqn:unfold; [|discriminate].
  destruct (nth_error args narg) as [a|] eqn:nth; [|discriminate].
  destruct (is_constructor narg (map aa_arg args)) eqn:constructor.
  - injection found as <-.
    exact (pos_fix Σ Γ mfix idx args narg fn relevant unfold constructor).
  - option_map_some found.
    destruct (nth_error_split_at args narg a nth) as [decomposed count].
    rw [X in positivity_step _ _ (mkApps _ X) _]decomposed.
    exact (pos_fix_arg Σ Γ mfix idx (firstn narg args) a (skipn (S narg) args) _ narg fn
      relevant unfold count (rec _ _ reduced)).
Qed.

Lemma head_reduct_sound fuel : forall Γ t u,
  head_reduct fuel Γ t = Some u -> positivity_step Σ Γ t u.
Proof.
  induction fuel as [|fuel IH]; intros Γ t u found; [discriminate|].
  destruct t as [| | | | | |na sB b B body T|na sA sB A B f a|c inst| | |ci p c brs|p inst pars s c| | |];
    cbn [head_reduct] in found; try discriminate.
  - injection found as <-. exact (pos_zeta Σ Γ na sB b B body T).
  - destruct (fix_spine f) eqn:fixf.
    + match type of found with context [decompose_app ?w] =>
        destruct (decompose_app w) as [h args] eqn:spine;
        assert (shape : w = mkApps h args) by (rw (mkApps_decompose_app w) spine; reflexivity)
      end.
      destruct h; try discriminate. rw shape.
      exact (fix_reduct_sound _ Γ _ _ _ _ (IH Γ) found).
    + destruct f; cbv beta iota in found;
        try (injection found as <-; exact (pos_beta Σ Γ _ _ _ _ _ _ _ _ _ _ _ _));
        option_map_some found; exact (pos_step_app Σ Γ _ _ _ _ _ _ _ _ fixf (IH _ _ _ reduced)).
  - destruct (lookup_env Σ c) as [[decl|decl]|] eqn:lookup; try discriminate.
    destruct (cst_body decl) as [body|] eqn:has_body; cbn in found; [|discriminate].
    destruct (closedn 0 body) eqn:closed; [|discriminate].
    injection found as <-. exact (pos_delta Σ Γ c decl body inst lookup has_body closed).
  - destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|discriminate].
    destruct (ind_relevance id) eqn:relevant; [|discriminate].
    destruct c; cbv beta iota in found;
      try (option_map_some found;
           exact (pos_step_case Σ Γ _ _ _ _ _ md id lookup relevant (IH _ _ _ reduced))).
    destruct (eqb ind ci.(ci_ind)) eqn:same; [|discriminate].
    apply eqb_eq in same. subst ind.
    destruct (nth_error (ind_ctors id) n) as [cd|] eqn:constructor; [|discriminate].
    destruct (nth_error brs n) as [br|] eqn:branch; [|discriminate].
    destruct (Nat.eqb #|args| (ci.(ci_npar) + context_assumptions cd.(cstr_args))) eqn:count;
      [|discriminate].
    destruct (Nat.eqb #|p.(pparams)| md.(ind_npars)) eqn:params; [|discriminate].
    destruct (closedn_ctx md.(ind_npars) (cstr_branch_context ci.(ci_ind) md cd)) eqn:closed;
      [|discriminate].
    destruct (Nat.eqb #|br.(bcontext)| #|cd.(cstr_args)|) eqn:binders; [|discriminate].
    apply Nat.eqb_eq in count, params, binders. injection found as <-.
    exact (pos_iota Σ Γ ci n ui args p brs br md id cd lookup relevant constructor branch count
      params closed binders).
  - destruct c; cbv beta iota in found;
      try (match type of found with context [decompose_app ?w] =>
             let h := fresh "h" in let xs := fresh "xs" in
             destruct (decompose_app w) as [h xs] eqn:spine;
             assert (shape : w = mkApps h xs)
               by (rw (mkApps_decompose_app w) spine; reflexivity);
             destruct h; cbv beta iota in found;
             try (option_map_some found; exact (pos_step_proj Σ Γ _ _ _ _ _ _ (IH _ _ _ reduced)));
             match type of found with context [unfold_cofix ?m ?i] =>
               let unfold := fresh "unfold" in
               destruct (unfold_cofix m i) as [[narg fn]|] eqn:unfold; cbn in found;
                 [|discriminate];
               injection found as <-; rw shape;
               exact (pos_cofix_proj Σ Γ p inst pars s m i xs narg fn unfold)
             end
           end).
    destruct (eqb ind p.(proj_ind) && Nat.eqb n 0) eqn:test; [|discriminate].
    move/andP: test => [same zero]. apply eqb_eq in same. apply Nat.eqb_eq in zero. subst.
    exact (pos_proj Σ Γ p inst pars s args ui u found).
Qed.
End Reduce.

(** ** Determinism, and completeness of the search

    The checker computes one reduct.  It decides positivity because the
    relation has at most one reduct, and because [head_reduct] finds it
    whenever there is one. *)

Lemma mkApps_cons_isApp f a l : isApp (mkApps f (a :: l)) = true.
Proof. induction l in f, a |- *; [destruct a; reflexivity|]. exact (IHl _ _). Qed.

(** A spine equal to a term that is not an application has no arguments. *)
Lemma mkApps_nonapp f args t : mkApps f args = t -> isApp t = false -> (args = []) * (f = t).
Proof.
  destruct args as [|a args]; [intros e _; exact (eq_refl, e)|].
  intros <- h. now rw mkApps_cons_isApp in h.
Qed.

Ltac spine_absurd h :=
  let nil := fresh "nil" in let head := fresh "head" in
  first [destruct (mkApps_nonapp _ _ _ h eq_refl) as [nil head]
        |symmetry in h; destruct (mkApps_nonapp _ _ _ h eq_refl) as [nil head]];
  try subst; try discriminate;
  first [match goal with hn : nth_error [] _ = Some _ |- _ => destruct _; discriminate hn end
        |match goal with hl : _ ++ _ :: _ = [] |- _ => destruct (app_cons_not_nil _ _ _ hl) end].

Lemma mkApps_fix_app mfix idx args na sA sB A B f a :
  mkApps (tFix mfix idx) args = tApp na sA sB A B f a ->
  ∑ args0, (args = args0 ++ [mk_app_annot na sA sB A B a]) ×
    (f = mkApps (tFix mfix idx) args0).
Proof.
  destruct args as [|x args] using rev_ind; [discriminate|].
  rw mkApps_app. destruct x. cbn. intros [= -> -> -> -> -> head ->].
  exists args. split; [reflexivity|symmetry; exact head].
Qed.

Lemma fix_spine_fix mfix idx args : fix_spine (mkApps (tFix mfix idx) args) = true.
Proof. unfold fix_spine. now rw decompose_app_mkApps. Qed.

Lemma mkApps_fix_inj mfix idx args mfix' idx' args' :
  mkApps (tFix mfix idx) args = mkApps (tFix mfix' idx') args' ->
  mfix = mfix' /\ idx = idx' /\ args = args'.
Proof.
  intro same. apply mkApps_eq_inj in same; [|reflexivity|reflexivity].
  destruct same as [[= -> ->] ->]. now repeat split.
Qed.

Lemma size_spine_argument h args n a :
  nth_error args n = Some a -> size a.(aa_arg) < size (mkApps h args).
Proof.
  rw size_mkApps. intro found.
  assert (size h > 0) by (destruct h; cbn; lia).
  induction args in n, found |- *; destruct n; cbn in found; try discriminate.
  - injection found as ->. cbn. unfold annot_size. lia.
  - specialize (IHargs n found). cbn. lia.
Qed.

Section Determinism.
Context (Σ : global_env_ext) (Γ : context).

Lemma step_shape t u : positivity_step Σ Γ t u ->
  match t with
  | tLetIn _ _ _ _ _ _ | tConst _ _ | tApp _ _ _ _ _ _ _ | tCase _ _ _ _
  | tProj _ _ _ _ _ => True
  | _ => False
  end.
Proof.
  intro step. destruct step; cbn; try exact I.
  - destruct args as [|a0 args]; [destruct narg; discriminate|].
    pose proof (mkApps_cons_isApp (tFix mfix idx) a0 args) as h.
    destruct (mkApps _ _); try exact I; discriminate h.
  - destruct pre as [|p0 pre]; cbn [app];
      [pose proof (mkApps_cons_isApp (tFix mfix idx) a suffix) as h
      |pose proof (mkApps_cons_isApp (tFix mfix idx) p0 (pre ++ a :: suffix)) as h];
      destruct (mkApps _ _); try exact I; discriminate h.
Qed.

Lemma app_step_inv na sA sB A B f a v :
  positivity_step Σ Γ (tApp na sA sB A B f a) v ->
  (∑ na' sa sb A' B' b, (f = tLambda na' sa sb A' B' b) × (v = b{0 := a}))
  + (∑ mfix idx args narg fn,
      (tApp na sA sB A B f a = mkApps (tFix mfix idx) args) ×
      (unfold_fix mfix idx = Some (narg, fn)) ×
      (is_constructor narg (map aa_arg args) = true) × (v = mkApps fn args))
  + (∑ mfix idx pre x suffix x' narg fn,
      (tApp na sA sB A B f a = mkApps (tFix mfix idx) (pre ++ x :: suffix)) ×
      (unfold_fix mfix idx = Some (narg, fn)) × (#|pre| = narg) ×
      positivity_step Σ Γ x.(aa_arg) x' ×
      (v = mkApps (tFix mfix idx) (pre ++ mk_app_annot x.(aa_name) x.(aa_sdom)
        x.(aa_scod) x.(aa_dom) x.(aa_cod) x' :: suffix)))
  + (∑ f', (fix_spine f = false) × positivity_step Σ Γ f f' ×
      (v = tApp na sA sB A B f' a)).
Proof.
  intro step. remember (tApp na sA sB A B f a) as t eqn:shape.
  destruct step; try discriminate.
  - injection shape; intros; subst. left; left; left.
    do 6 eexists. split; reflexivity.
  - left; left; right. do 5 eexists. split; [first [reflexivity|symmetry; exact shape]|].
    repeat split; first [eassumption|reflexivity].
  - subst. left; right. do 8 eexists. split; [first [reflexivity|symmetry; exact shape]|].
    repeat split; first [eassumption|reflexivity].
  - injection shape; intros; subst. right. eexists. repeat split; first [eassumption|reflexivity].
Qed.

Lemma case_step_inv ci p c brs v :
  positivity_step Σ Γ (tCase ci p c brs) v ->
  (∑ k u args br mdecl idecl cdecl, (c = tConstruct ci.(ci_ind) k u args) ×
     (lookup_inductive Σ ci.(ci_ind) = Some (mdecl, idecl)) ×
     (nth_error idecl.(ind_ctors) k = Some cdecl) ×
     (nth_error brs k = Some br) ×
     (v = positivity_iota_red ci.(ci_ind) mdecl cdecl ci.(ci_npar) p args br))
  + (∑ c', positivity_step Σ Γ c c' × (v = tCase ci p c' brs)).
Proof.
  intro step. remember (tCase ci p c brs) as t eqn:shape.
  destruct step; try discriminate.
  - injection shape; intros; subst. left. do 7 eexists. repeat split; eauto.
  - spine_absurd shape.
  - spine_absurd shape.
  - injection shape; intros; subst. right. eexists. split; eauto.
Qed.

Lemma proj_step_inv p u pars s c v :
  positivity_step Σ Γ (tProj p u pars s c) v ->
  (∑ mfix idx args narg fn, (c = mkApps (tCoFix mfix idx) args) ×
     (unfold_cofix mfix idx = Some (narg, fn)) × (v = tProj p u pars s (mkApps fn args)))
  + (∑ args u' arg, (c = tConstruct p.(proj_ind) 0 u' args) ×
     (nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg) × (v = arg))
  + (∑ c', positivity_step Σ Γ c c' × (v = tProj p u pars s c')).
Proof.
  intro step. remember (tProj p u pars s c) as t eqn:shape.
  destruct step; try discriminate.
  - injection shape; intros; subst. left; left. do 5 eexists. repeat split; eauto.
  - injection shape; intros; subst. left; right. do 3 eexists. repeat split; eauto.
  - spine_absurd shape.
  - spine_absurd shape.
  - injection shape; intros; subst. right. eexists. split; eauto.
Qed.

Lemma let_step_inv na sB b B t T v :
  positivity_step Σ Γ (tLetIn na sB b B t T) v -> v = t{0 := b}.
Proof.
  intro step. remember (tLetIn na sB b B t T) as w eqn:shape.
  destruct step; try discriminate; try (spine_absurd shape; fail).
  injection shape; intros; subst. reflexivity.
Qed.

Lemma const_step_inv c u v :
  positivity_step Σ Γ (tConst c u) v ->
  ∑ decl body, (lookup_env Σ c = Some (ConstantDecl decl)) ×
    (decl.(cst_body) = Some body) × (v = body@[u]).
Proof.
  intro step. remember (tConst c u) as w eqn:shape.
  destruct step; try discriminate; try (spine_absurd shape; fail).
  injection shape; intros; subst. do 2 eexists. repeat split; eassumption.
Qed.

Lemma lambda_no_step na sA sB A B b v : positivity_step Σ Γ (tLambda na sA sB A B b) v -> False.
Proof. intro step. exact (step_shape _ _ step). Qed.

Lemma construct_no_step ind k u args v : positivity_step Σ Γ (tConstruct ind k u args) v -> False.
Proof. intro step. exact (step_shape _ _ step). Qed.

Lemma constructor_arg_no_step a v :
  isConstruct_app a = true -> positivity_step Σ Γ a v -> False.
Proof.
  destruct a; try discriminate. intros _ step. exact (construct_no_step _ _ _ _ _ step).
Qed.

(** A spine headed by a cofixpoint only reduces under a projection. *)
Lemma cofix_spine_no_step mfix idx t v :
  fst (decompose_app t) = tCoFix mfix idx -> positivity_step Σ Γ t v -> False.
Proof.
  induction t in v |- *; intros head step; try exact (step_shape _ _ step);
    try (cbn in head; discriminate).
  - change (fst (decompose_app_rec t3 [mk_app_annot na sA sB t1 t2 t4]) = tCoFix mfix idx) in head.
    rw decompose_app_rec_head in head.
    destruct (app_step_inv _ _ _ _ _ _ _ _ step) as [[[[? [? [? [? [? [? [-> _]]]]]]]|
      [? [? [args [? [? [shape _]]]]]]]|[? [? [pre [? [? [? [? [? [shape _]]]]]]]]]]|
      [f' [_ [step' _]]]].
    + discriminate.
    + symmetry in shape. apply mkApps_fix_app in shape as [? [_ ->]].
      unfold decompose_app in head. rw decompose_app_rec_mkApps in head. discriminate.
    + symmetry in shape. apply mkApps_fix_app in shape as [? [_ ->]].
      unfold decompose_app in head. rw decompose_app_rec_mkApps in head. discriminate.
    + exact (IHt3 _ head step').
Qed.

Lemma lookup_constant_functional c d d' :
  lookup_env Σ c = Some (ConstantDecl d) -> lookup_env Σ c = Some (ConstantDecl d') -> d = d'.
Proof. intros e e'. rw e in e'. now injection e' as ->. Qed.

Theorem positivity_step_deterministic t u v :
  positivity_step Σ Γ t u -> positivity_step Σ Γ t v -> u = v.
Proof.
  remember (size t) as n eqn:sized. revert t u v sized.
  induction n as [n IH] using Wf_nat.lt_wf_rect. intros t u v sized s1 s2.
  destruct t; try (exfalso; exact (step_shape _ _ s1)).
  - (* let *)
    now rw (let_step_inv _ _ _ _ _ _ _ s1) (let_step_inv _ _ _ _ _ _ _ s2).
  - (* application *)
    destruct (app_step_inv _ _ _ _ _ _ _ _ s1) as [[[beta|fixed]|fixarg]|congr];
    destruct (app_step_inv _ _ _ _ _ _ _ _ s2) as [[[beta'|fixed']|fixarg']|congr'].
    + destruct beta as [? [? [? [? [? [? [-> ->]]]]]]].
      destruct beta' as [? [? [? [? [? [? [[= -> -> -> -> -> ->] ->]]]]]]]. reflexivity.
    + destruct beta as [? [? [? [? [? [? [-> _]]]]]]].
      destruct fixed' as [? [? [args [? [? [shape _]]]]]].
      symmetry in shape. apply mkApps_fix_app in shape as [? [_ e]].
      spine_absurd e.
    + destruct beta as [? [? [? [? [? [? [-> _]]]]]]].
      destruct fixarg' as [? [? [pre [? [? [? [? [? [shape _]]]]]]]]].
      symmetry in shape. apply mkApps_fix_app in shape as [args0 [_ e]].
      spine_absurd e.
    + destruct beta as [? [? [? [? [? [? [-> _]]]]]]].
      destruct congr' as [? [_ [step _]]]. exfalso. exact (lambda_no_step _ _ _ _ _ _ _ step).
    + (* symmetric of beta/fix *)
      destruct beta' as [? [? [? [? [? [? [-> _]]]]]]].
      destruct fixed as [? [? [args [? [? [shape _]]]]]].
      symmetry in shape. apply mkApps_fix_app in shape as [args0 [_ e]].
      spine_absurd e.
    + destruct fixed as [m [i [args [narg [fn [shape [unfold [_ ->]]]]]]]].
      destruct fixed' as [m' [i' [args' [narg' [fn' [shape' [unfold' [_ ->]]]]]]]].
      rw shape in shape'. apply mkApps_fix_inj in shape' as [<- [<- <-]].
      rw unfold in unfold'. now injection unfold' as <- <-.
    + destruct fixed as [m [i [args [narg [fn [shape [unfold [ctor _]]]]]]]].
      destruct fixarg' as [m' [i' [pre [x' [suffix [x'' [narg' [fn' [shape' [unfold' [count [step _]]]]]]]]]]]].
      rw shape in shape'. apply mkApps_fix_inj in shape' as [<- [<- ->]].
      rw unfold in unfold'. injection unfold' as <- <-.
      unfold is_constructor in ctor.
      rw nth_error_map nth_error_app_ge in ctor; [lia|].
      rw count Nat.sub_diag in ctor. cbn in ctor.
      exfalso. exact (constructor_arg_no_step _ _ ctor step).
    + destruct fixed as [m [i [args [? [? [shape _]]]]]].
      destruct congr' as [? [notfix _]].
      symmetry in shape. apply mkApps_fix_app in shape as [args0 [_ ->]].
      now rw fix_spine_fix in notfix.
    + destruct beta' as [? [? [? [? [? [? [-> _]]]]]]].
      destruct fixarg as [? [? [pre [? [? [? [? [? [shape _]]]]]]]]].
      symmetry in shape. apply mkApps_fix_app in shape as [args0 [_ e]].
      spine_absurd e.
    + (* symmetric of fix/fixarg *)
      destruct fixed' as [m [i [args [narg [fn [shape [unfold [ctor _]]]]]]]].
      destruct fixarg as [m' [i' [pre [x' [suffix [x'' [narg' [fn' [shape' [unfold' [count [step _]]]]]]]]]]]].
      rw shape in shape'. apply mkApps_fix_inj in shape' as [<- [<- ->]].
      rw unfold in unfold'. injection unfold' as <- <-.
      unfold is_constructor in ctor.
      rw nth_error_map nth_error_app_ge in ctor; [lia|].
      rw count Nat.sub_diag in ctor. cbn in ctor.
      exfalso. exact (constructor_arg_no_step _ _ ctor step).
    + destruct fixarg as [m [i [pre [x [suffix [x' [narg [fn [shape [unfold [count [step ->]]]]]]]]]]]].
      destruct fixarg' as [m' [i' [pre' [y [suffix' [y' [narg' [fn' [shape' [unfold' [count' [step' ->]]]]]]]]]]]].
      rw shape in shape'. apply mkApps_fix_inj in shape' as [<- [<- same]].
      rw unfold in unfold'. injection unfold' as <- <-.
      apply app_inj_length_l in same as [<- [= <- <-]]; [|lia].
      assert (smaller : size x.(aa_arg) < size (mkApps (tFix m i) (pre ++ x :: suffix))).
      { eapply size_spine_argument with (n := #|pre|). now rw nth_error_app_ge // Nat.sub_diag. }
      rw -shape in smaller.
      now rw (IH _ (ltac:(rw sized; exact smaller)) _ _ _ eq_refl step step').
    + destruct fixarg as [? [? [pre [? [? [? [? [? [shape _]]]]]]]]].
      destruct congr' as [? [notfix _]].
      symmetry in shape. apply mkApps_fix_app in shape as [args0 [_ ->]].
      now rw fix_spine_fix in notfix.
    + destruct beta' as [? [? [? [? [? [? [-> _]]]]]]].
      destruct congr as [? [_ [step _]]]. exfalso. exact (lambda_no_step _ _ _ _ _ _ _ step).
    + destruct fixed' as [? [? [args [? [? [shape _]]]]]].
      destruct congr as [? [notfix _]].
      symmetry in shape. apply mkApps_fix_app in shape as [args0 [_ ->]].
      now rw fix_spine_fix in notfix.
    + destruct fixarg' as [? [? [pre [? [? [? [? [? [shape _]]]]]]]]].
      destruct congr as [? [notfix _]].
      symmetry in shape. apply mkApps_fix_app in shape as [args0 [_ ->]].
      now rw fix_spine_fix in notfix.
    + destruct congr as [f' [_ [step ->]]]. destruct congr' as [f'' [_ [step' ->]]].
      assert (smaller : size t3 < size (tApp na sA sB t1 t2 t3 t4)) by (cbn; lia).
      now rw (IH _ (ltac:(rw sized; exact smaller)) _ _ _ eq_refl step step').
  - (* constant *)
    destruct (const_step_inv _ _ _ s1) as [d [body [lookup [defined ->]]]].
    destruct (const_step_inv _ _ _ s2) as [d' [body' [lookup' [defined' ->]]]].
    rw lookup in lookup'. injection lookup' as <-. rw defined in defined'.
    now injection defined' as <-.
  - (* match *)
    destruct (case_step_inv _ _ _ _ _ s1) as
      [[k [u' [args [br [md [id [cd [-> [lookup [ctor [branch ->]]]]]]]]]]]|[c' [step ->]]];
    destruct (case_step_inv _ _ _ _ _ s2) as
      [[k' [u'' [args' [br' [md' [id' [cd' [same [lookup' [ctor' [branch' ->]]]]]]]]]]]|[c'' [step' ->]]].
    + injection same as <- <- <-. rw branch in branch'. injection branch' as <-.
      rw lookup in lookup'. injection lookup' as <- <-.
      rw ctor in ctor'. now injection ctor' as <-.
    + exfalso. exact (construct_no_step _ _ _ _ _ step').
    + subst. exfalso. exact (construct_no_step _ _ _ _ _ step).
    + assert (smaller : size t < size (tCase indn p t brs)) by (cbn; lia).
      now rw (IH _ (ltac:(rw sized; exact smaller)) _ _ _ eq_refl step step').
  - (* projection *)
    destruct (proj_step_inv _ _ _ _ _ _ s1) as [[[m [i [args [narg [fn [-> [unfold ->]]]]]]]|
      [args [u' [arg [-> [found ->]]]]]]|[c' [step ->]]];
    destruct (proj_step_inv _ _ _ _ _ _ s2) as [[[m' [i' [args' [narg' [fn' [same [unfold' ->]]]]]]]|
      [args' [u'' [arg' [same [found' ->]]]]]]|[c'' [step' ->]]].
    + apply mkApps_eq_inj in same as [[= <- <-] <-]; [|reflexivity|reflexivity].
      rw unfold in unfold'. now injection unfold' as <- <-.
    + exfalso. spine_absurd same.
    + exfalso. eapply cofix_spine_no_step; [|exact step'].
      unfold decompose_app. now rw decompose_app_rec_mkApps.
    + exfalso. spine_absurd same.
    + injection same as <- <-. rw found in found'. now injection found' as <-.
    + exfalso. exact (construct_no_step _ _ _ _ _ step').
    + subst. exfalso. eapply cofix_spine_no_step; [|exact step].
      unfold decompose_app. now rw decompose_app_rec_mkApps.
    + subst. exfalso. exact (construct_no_step _ _ _ _ _ step).
    + assert (smaller : size t < size (tProj p ui params s t)) by (cbn; lia).
      now rw (IH _ (ltac:(rw sized; exact smaller)) _ _ _ eq_refl step step').
Qed.
End Determinism.

(** The search finds the step whenever there is one, and [S (size t)] fuel
    is enough. *)
Section Completeness.
Context (Σ : global_env_ext) (Γ : context).

Lemma firstn_length_app {A} (l m : list A) : firstn #|l| (l ++ m) = l.
Proof. induction l; cbn; [reflexivity|now rw IHl]. Qed.

Lemma skipn_length_app {A} (l : list A) a m : skipn (S #|l|) (l ++ a :: m) = m.
Proof. induction l; cbn; [reflexivity|exact IHl]. Qed.

Lemma nth_error_length_app {A} (l : list A) a m : nth_error (l ++ a :: m) #|l| = Some a.
Proof. induction l; cbn; [reflexivity|exact IHl]. Qed.

Lemma fix_spine_reduct fuel mfix idx args : args <> [] ->
  head_reduct Σ (S fuel) Γ (mkApps (tFix mfix idx) args) =
  fix_reduct (head_reduct Σ fuel Γ) mfix idx args.
Proof.
  intro nonempty. destruct args as [|x args] using rev_ind; [contradiction|].
  remember (mkApps (tFix mfix idx) (args ++ [x])) as w eqn:whole.
  pose proof whole as unfolded. rw mkApps_app in unfolded. destruct x as [xn xsd xsc xd xc xa].
  cbn in unfolded. unfold mkApp in unfolded. simpl in unfolded.
  rw unfolded. cbn [head_reduct]. rw fix_spine_fix. rw -unfolded whole.
  rw decompose_app_mkApps; reflexivity.
Qed.

Lemma head_reduct_proj fuel p inst pars s c :
  (forall ind k u args, c <> tConstruct ind k u args) ->
  head_reduct Σ (S fuel) Γ (tProj p inst pars s c) =
  match decompose_app c with
  | (tCoFix mfix idx, args) =>
    option_map (fun '(narg, fn) => tProj p inst pars s (mkApps fn args))
      (unfold_cofix mfix idx)
  | _ => option_map (fun c' => tProj p inst pars s c') (head_reduct Σ fuel Γ c)
  end.
Proof. intro other. destruct c; try reflexivity. exfalso. eapply other. reflexivity. Qed.

Lemma head_reduct_app_step fuel na sA sB A B f a :
  fix_spine f = false -> (forall na' sa sb A' B' b, f <> tLambda na' sa sb A' B' b) ->
  head_reduct Σ (S fuel) Γ (tApp na sA sB A B f a) =
  option_map (fun f' => tApp na sA sB A B f' a) (head_reduct Σ fuel Γ f).
Proof.
  intros notfix other. cbn [head_reduct]. rw notfix.
  destruct f; try reflexivity. exfalso. eapply other. reflexivity.
Qed.

Lemma head_reduct_case_step fuel ci p c brs mdecl idecl :
  lookup_inductive Σ ci.(ci_ind) = Some (mdecl, idecl) ->
  idecl.(ind_relevance) = Relevant ->
  (forall ind k u args, c <> tConstruct ind k u args) ->
  head_reduct Σ (S fuel) Γ (tCase ci p c brs) =
  option_map (fun c' => tCase ci p c' brs) (head_reduct Σ fuel Γ c).
Proof.
  intros lookup relevant other. cbn [head_reduct]. rw lookup. cbv beta iota. rw relevant.
  destruct c; try reflexivity. exfalso. eapply other. reflexivity.
Qed.

Lemma not_construct_of_step c c' :
  positivity_step Σ Γ c c' -> forall ind k u args, c <> tConstruct ind k u args.
Proof. intros step ind k u args ->. exact (construct_no_step Σ Γ _ _ _ _ _ step). Qed.

Theorem head_reduct_complete t u : positivity_step Σ Γ t u ->
  forall fuel, size t < fuel -> head_reduct Σ fuel Γ t = Some u.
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
    |p u pars s c c' step IH];
    intros fuel bound; destruct fuel as [|fuel]; try lia.
  - reflexivity.
  - reflexivity.
  - cbn [head_reduct]. rw lookup. cbv beta iota. rw has_body. cbv beta iota.
    rw bodyclosed. reflexivity.
  - cbn [head_reduct]. rw lookup. cbv beta iota. rw relevant eqb_refl ctor branch.
    rw (proj2 (Nat.eqb_eq _ _) count) (proj2 (Nat.eqb_eq _ _) params) closed
      (proj2 (Nat.eqb_eq _ _) binders). reflexivity.
  - rw head_reduct_proj.
    { intros ind k u0 args0 same.
      destruct (mkApps_nonapp _ _ _ same eq_refl) as [_ head]. discriminate head. }
    rw decompose_app_mkApps; [reflexivity|]. rw unfold. reflexivity.
  - cbn [head_reduct]. rw eqb_refl. exact found.
  - rw fix_spine_reduct; [intros ->; destruct narg; discriminate constructor|].
    unfold fix_reduct. rw fixrel unfold.
    destruct (nth_error args narg) as [a|] eqn:found.
    + rw constructor. reflexivity.
    + unfold is_constructor in constructor. rw nth_error_map found in constructor.
      discriminate constructor.
  - rw fix_spine_reduct; [destruct pre; discriminate|].
    unfold fix_reduct. subst narg. rw fixrel unfold nth_error_length_app.
    destruct (is_constructor #|pre| (map aa_arg (pre ++ a :: suffix))) eqn:constructor.
    + exfalso. unfold is_constructor in constructor.
      rw nth_error_map nth_error_length_app in constructor. cbn in constructor.
      exact (constructor_arg_no_step Σ Γ _ _ constructor step).
    + pose proof (size_spine_argument (tFix mfix idx) (pre ++ a :: suffix) #|pre| a
        (nth_error_length_app pre a suffix)) as smaller.
      rw (IH fuel ltac:(lia)). cbn. rw firstn_length_app skipn_length_app. reflexivity.
  - rw head_reduct_app_step; [exact notfix|..].
    { intros ? ? ? ? ? ? ->. exact (lambda_no_step Σ Γ _ _ _ _ _ _ _ step). }
    cbn [size] in bound. rw (IH fuel ltac:(lia)). reflexivity.
  - rw (head_reduct_case_step fuel ci p c brs mdecl idecl lookup relevant
      (not_construct_of_step _ _ step)).
    cbn [size] in bound. rw (IH fuel ltac:(lia)). reflexivity.
  - rw head_reduct_proj; [exact (not_construct_of_step _ _ step)|].
    destruct (decompose_app c) as [h xs] eqn:spine.
    assert (notcofix : forall m i, h <> tCoFix m i).
    { intros m i ->. apply (cofix_spine_no_step Σ Γ m i c c'); [|exact step].
      now rw spine. }
    cbn [size] in bound.
    destruct h; try (exfalso; eapply notcofix; reflexivity);
      cbv beta iota; rw (IH fuel ltac:(lia)); reflexivity.
Qed.

Corollary head_reduct_finds t u : positivity_step Σ Γ t u ->
  head_reduct Σ (S (size t)) Γ t = Some u.
Proof. intro step. exact (head_reduct_complete t u step _ (Nat.lt_succ_diag_r _)). Qed.
End Completeness.

(** Positivity reduction never reads the local context, so it transports to
    any other context. *)
Lemma positivity_step_context {cf : checker_flags} (Σ : global_env_ext) Γ Γ' t u :
  positivity_step Σ Γ t u -> positivity_step Σ Γ' t u.
Proof.
  induction 1.
  - apply pos_beta.
  - apply pos_zeta.
  - eapply pos_delta; eassumption.
  - eapply pos_iota; eassumption.
  - eapply pos_cofix_proj; eassumption.
  - eapply pos_proj; eassumption.
  - eapply pos_fix; eassumption.
  - eapply pos_fix_arg; eassumption.
  - eapply pos_step_app; eassumption.
  - eapply pos_step_case; eassumption.
  - eapply pos_step_proj; eassumption.
Qed.

Lemma positivity_reduction_context {cf : checker_flags} (Σ : global_env_ext) Γ Γ' t u :
  positivity_reduction Σ Γ t u -> positivity_reduction Σ Γ' t u.
Proof.
  induction 1.
  - apply pos_red_refl.
  - eapply pos_red_step; [exact (positivity_step_context Σ Γ Γ' _ _ p)|exact IHX].
Qed.
