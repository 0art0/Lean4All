(* Distributed under the terms of the MIT license. *)
(** * The weak-head reduction positivity checking uses

    [positive_cstr_arg] of [Common.EnvironmentTyping] reads the type of a
    constructor argument after weak-head reduction, as Lean's kernel
    ([check_positivity] calls [whnf]) and Rocq's ([check_strict_positivity]
    calls [whd_all]) do.  This is the relation it uses for PCUIC.

    It is the step relation of [PCUICDeepNormal] restricted to the rules that
    need neither normal forms nor typing: beta, zeta, delta, iota and
    projection on a constructor, fixpoint and cofixpoint unfolding, and the
    head congruences that expose them.  Iota at an irrelevant scrutinee is
    left out, since deciding it compares the normal forms of two types, and
    so is the unfolding of a let-bound variable of the context: positivity
    substitutes every let of the telescope it walks, so its context holds
    assumptions only.  The instance agreements the computational relation
    asks for at iota and projection are left out as well: they make the
    reduct typable, which positivity does not need.

    No rule reads a cached annotation. Iota takes the branch's context from
    the constructor's declaration, instantiated by the match's parameters,
    rather than from the context the branch stores. Fixpoint unfolding, and
    the reduction of the recursive argument that exposes it, happen only when
    that argument is relevant, as in conversion; the relevance is read from
    the binder the fixpoint's declared type gives the argument, which is part
    of the term and not a cache. Two terms that differ only in their caches
    therefore reduce alike, which is what lets positivity be transported to
    the annotations recovery reconstructs.

    Delta and iota also ask that what they read from the environment be
    closed: the constant's body, and the constructor's branch context over the
    parameters the match supplies, which must be as many as the declaration
    has, while the branch binds as many variables as the constructor has
    arguments. Every well-formed environment satisfies these, and with them a
    step never creates a free variable, without having to know that the
    environment is well formed.

    Two choices make the relation deterministic, which is what lets a
    checker that computes one reduct decide it: declarations are found by
    [lookup_env], so a name unfolds to one body, and a step inside the head
    of an application is not taken when that head is a fixpoint's spine,
    whose steps are the fixpoint rules on the whole spine.

    A lift at an elimination position (the head of an application, the
    scrutinee of a match on a relevant inductive, the argument of a
    projection, the recursive argument of a fixpoint) is dropped by a step of
    its own (TO_REVIEW note 61). No well typed term has such a lift, so the
    criterion is unchanged on typed declarations; the steps let a checker
    that reduces the erasure of a term, which has no lifts, be reflected on
    terms that are not typed, such as nested container field instances.

    An arity lift is a function, so it does occur at the head of a well
    typed application. It is pushed to the root of the application by a step
    of its own, the twin of the conversion rule [dn_upA_beta] (TO_REVIEW
    notes 93, 94 and 98). Like that rule the push is lazy: the function
    under the lift is reduced first, and the push fires only at a function
    the argument lets reduce, [pos_lift_value]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICCumulativitySpec.

Set Default Goal Selector "!".

(** Whether the head of an application spine is a fixpoint. *)
Definition fix_spine (t : term) : bool :=
  match fst (decompose_app t) with tFix _ _ => true | _ => false end.

(** Iota with the branch context read off the constructor's declaration. *)
(** The [k]-th product binder of a type, skipping local definitions and
    lifts (TO_REVIEW note 57). An arity lift is read through as well
    (TO_REVIEW note 101): the checker reads the erased telescope, and a
    sorted type has no arity lift at a root of its telescope. *)
Fixpoint telescope_binder (k : nat) (t : term) : option aname :=
  match t with
  | tProd na _ _ _ B => match k with 0 => Some na | S k => telescope_binder k B end
  | tLetIn _ _ _ _ t _ => telescope_binder k t
  | tUp _ _ A => telescope_binder k A
  | tUpA _ _ f => telescope_binder k f
  | _ => None
  end.

(** The relevance of a fixpoint's recursive argument, read from the binder
    its declared type gives it, through lifts as [check_one_fix] reads the
    telescope. *)
Definition fix_recursive_relevance (mfix : mfixpoint) (idx : nat) : option relevance :=
  match nth_error mfix idx with
  | Some d => option_map binder_relevance (telescope_binder d.(rarg) d.(dtype))
  | None => None
  end.

(** The functions an arity lift is pushed around: a lambda, a fixpoint
    spine that does not have its recursive argument yet, and an arity lift
    of one of these. They are the functions that an argument lets reduce, by
    beta, by unfolding, or by the reduction of the recursive argument. The
    predicate is syntactic, since this file cannot mention the computational
    weak head normal forms; on a typed term each of these is one. *)
Fixpoint pos_lift_value (f : term) : bool :=
  match f with
  | tLambda _ _ _ _ _ _ => true
  | tUpA _ _ g => pos_lift_value g
  | _ =>
    match decompose_app f with
    | (tFix mfix idx, args) =>
        match nth_error mfix idx with
        | Some d => #|args| <=? d.(rarg)
        | None => false
        end
    | _ => false
    end
  end.

Definition positivity_iota_red ind mdecl cdecl npar (p : predicate term) args (br : branch term) :=
  subst (List.rev (List.skipn npar args)) 0
    (expand_lets (pre_case_branch_context_gen ind mdecl cdecl p.(pparams) p.(puinst))
      br.(bbody)).

(** A cofixpoint spine, possibly under arity lifts. No typed arity lift
    holds one, since the type of a cofixpoint spine concludes at a
    coinductive type and not at a sort (TO_REVIEW note 102). *)
Fixpoint pos_cofix_value (f : term) : bool :=
  match f with
  | tUpA _ _ g => pos_cofix_value g
  | _ => match decompose_app f with (tCoFix _ _, _) => true | _ => false end
  end.

(** What an elimination looks for under arity lifts: a constructor or a
    cofixpoint spine. Such a term takes no step, so the rules that drop an
    arity lift around one overlap with no congruence (TO_REVIEW note 102). *)
Fixpoint pos_elim_value (c : term) : bool :=
  match c with
  | tUpA _ _ g => pos_elim_value g
  | tConstruct _ _ _ _ => true
  | _ => match decompose_app c with (tCoFix _ _, _) => true | _ => false end
  end.

(** The arity that the push of an arity lift reads from the stored one: the
    stored arity without the sort lifts on its spine. A typed arity lift
    stores an arity, which has none ([arity_core_arity]), so the push reads
    the stored arity itself. On an untyped term the stored arity is a cache
    that a substitution can fill with anything, and reading it up to sort
    lifts is what makes the reduction stable under the removal of sort lifts
    (TO_REVIEW note 103). *)
Fixpoint arity_core (T : term) : term :=
  match T with
  | tUp _ _ X => arity_core X
  | tProd na sA sB A B => tProd na sA sB A (arity_core B)
  | _ => T
  end.

Lemma arity_core_arity T s : arity_concl T = Some s -> arity_core T = T.
Proof.
  induction T in s |- *; cbn [arity_concl arity_core]; intro h;
    try discriminate h; try reflexivity.
  f_equal. eapply IHT2. exact h.
Qed.

(** Whether an arity lift can be pushed through an application: the arity
    read from its stored one is a product whose codomain is an arity. A
    typed arity lift always is (TO_REVIEW note 101). *)
Definition arity_pushable (T : term) : bool :=
  match arity_core T with
  | tProd _ _ _ _ B => match arity_concl B with Some _ => true | None => false end
  | _ => false
  end.

Section Steps.
Context (Σ : global_env_ext).

Inductive positivity_step (Γ : context) : term -> term -> Type :=
| pos_beta na sA sB A B na' sA' sB' A' B' b a :
    positivity_step Γ
      (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a})
| pos_zeta na sB b B t T :
    positivity_step Γ (tLetIn na sB b B t T) (t{0 := b})
| pos_delta c decl body u :
    lookup_env Σ c = Some (ConstantDecl decl) -> decl.(cst_body) = Some body ->
    closedn 0 body ->
    positivity_step Γ (tConst c u) body@[u]
| pos_iota ci k u args p brs br mdecl idecl cdecl :
    lookup_inductive Σ ci.(ci_ind) = Some (mdecl, idecl) ->
    idecl.(ind_relevance) = Relevant ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error brs k = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions cdecl.(cstr_args))%nat ->
    #|p.(pparams)| = mdecl.(ind_npars) ->
    closedn_ctx mdecl.(ind_npars) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
    #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
    positivity_step Γ
      (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
      (positivity_iota_red ci.(ci_ind) mdecl cdecl ci.(ci_npar) p args br)
| pos_cofix_proj p u pars s mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    positivity_step Γ
      (tProj p u pars s (mkApps (tCoFix mfix idx) args))
      (tProj p u pars s (mkApps fn args))
| pos_proj p u pars s args u' arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    positivity_step Γ
      (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg
| pos_fix mfix idx args narg fn :
    fix_recursive_relevance mfix idx = Some Relevant ->
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg (map aa_arg args) = true ->
    positivity_step Γ (mkApps (tFix mfix idx) args) (mkApps fn args)
| pos_fix_arg mfix idx pre a suffix a' narg fn :
    fix_recursive_relevance mfix idx = Some Relevant ->
    unfold_fix mfix idx = Some (narg, fn) ->
    #|pre| = narg ->
    positivity_step Γ a.(aa_arg) a' ->
    positivity_step Γ
      (mkApps (tFix mfix idx) (pre ++ a :: suffix))
      (mkApps (tFix mfix idx)
        (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
          a.(aa_dom) a.(aa_cod) a' :: suffix))
| pos_up_app na sA sB A B s s' f a :
    positivity_step Γ
      (tApp na sA sB A B (tUp s s' f) a) (tApp na sA sB A B f a)
| pos_up_case ci p s s' c brs mdecl idecl :
    lookup_inductive Σ ci.(ci_ind) = Some (mdecl, idecl) ->
    idecl.(ind_relevance) = Relevant ->
    positivity_step Γ (tCase ci p (tUp s s' c) brs) (tCase ci p c brs)
| pos_up_proj p u pars s0 s s' c :
    positivity_step Γ (tProj p u pars s0 (tUp s s' c)) (tProj p u pars s0 c)
| pos_up_fix_arg mfix idx pre a suffix s s' x narg fn :
    fix_recursive_relevance mfix idx = Some Relevant ->
    unfold_fix mfix idx = Some (narg, fn) ->
    #|pre| = narg ->
    a.(aa_arg) = tUp s s' x ->
    positivity_step Γ
      (mkApps (tFix mfix idx) (pre ++ a :: suffix))
      (mkApps (tFix mfix idx)
        (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
          a.(aa_dom) a.(aa_cod) x :: suffix))
| pos_step_app na sA sB A B f f' a :
    fix_spine f = false ->
    positivity_step Γ f f' ->
    positivity_step Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
| pos_step_case ci p c c' brs mdecl idecl :
    lookup_inductive Σ ci.(ci_ind) = Some (mdecl, idecl) ->
    idecl.(ind_relevance) = Relevant ->
    positivity_step Γ c c' ->
    positivity_step Γ (tCase ci p c brs) (tCase ci p c' brs)
| pos_step_proj p u pars s c c' :
    positivity_step Γ c c' ->
    positivity_step Γ (tProj p u pars s c) (tProj p u pars s c')
| pos_step_upA T s' f f' :
    positivity_step Γ f f' ->
    positivity_step Γ (tUpA T s' f) (tUpA T s' f')
| pos_upA_beta na sA sB A B T na' sA' sB' A' B' s s' f a :
    arity_core T = tProd na' sA' sB' A' B' ->
    arity_concl B' = Some s -> pos_lift_value f = true ->
    positivity_step Γ
      (tApp na sA sB A B (tUpA T s' f) a)
      (up_at (B'{0 := a}) s' (tApp na' sA' sB' A' B' f a))
(** The five rules below have no instance on a typed term (TO_REVIEW
    note 101, after note 61): a typed arity lift stores a product arity with
    a conclusion, has a product type, so it is never a scrutinee, a
    projection argument or a recursive argument, and its function has a
    product type, so it is neither a sort lift nor a constructor. They drop
    an arity lift, or a sort lift under one, where an untyped term can hold
    it, which makes the reduction total on the untyped field instances of a
    nested container. Each is silent: the erasure of the term is unchanged.
    Each waits for the lifted term to be a value, which takes no step, so
    the reduction stays deterministic (TO_REVIEW note 102). *)
| pos_upA_app na sA sB A B T s' f a :
    arity_pushable T = false ->
    pos_lift_value f || pos_cofix_value f = true ->
    positivity_step Γ
      (tApp na sA sB A B (tUpA T s' f) a) (tApp na sA sB A B f a)
| pos_upA_case ci p T s' c brs mdecl idecl :
    lookup_inductive Σ ci.(ci_ind) = Some (mdecl, idecl) ->
    idecl.(ind_relevance) = Relevant ->
    pos_elim_value c = true ->
    positivity_step Γ (tCase ci p (tUpA T s' c) brs) (tCase ci p c brs)
| pos_upA_proj p u pars s0 T s' c :
    pos_elim_value c = true ->
    positivity_step Γ (tProj p u pars s0 (tUpA T s' c)) (tProj p u pars s0 c)
| pos_upA_fix_arg mfix idx pre a suffix T s' x narg fn :
    fix_recursive_relevance mfix idx = Some Relevant ->
    unfold_fix mfix idx = Some (narg, fn) ->
    #|pre| = narg ->
    a.(aa_arg) = tUpA T s' x ->
    pos_elim_value x = true ->
    positivity_step Γ
      (mkApps (tFix mfix idx) (pre ++ a :: suffix))
      (mkApps (tFix mfix idx)
        (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
          a.(aa_dom) a.(aa_cod) x :: suffix))
| pos_upA_up T s' s1 s2 g :
    positivity_step Γ (tUpA T s' (tUp s1 s2 g)) (tUpA T s' g)
(** An arity lift of a cofixpoint spine is pushed like one of a lambda, so
    that a projection can unfold the cofixpoint. The rule is silent, and it
    is a weak head step whenever the term is typed, a cofixpoint spine being
    a weak head normal form (TO_REVIEW note 102). *)
| pos_upA_cofix na sA sB A B T na' sA' sB' A' B' s s' f a :
    arity_core T = tProd na' sA' sB' A' B' ->
    arity_concl B' = Some s -> pos_cofix_value f = true ->
    positivity_step Γ
      (tApp na sA sB A B (tUpA T s' f) a)
      (up_at (B'{0 := a}) s' (tApp na' sA' sB' A' B' f a)).

(** The push of an arity lift that stores an arity, which is the form every
    typed arity lift has. *)
Lemma pos_upA_beta_arity Γ na sA sB A B na' sA' sB' A' B' s s' f a :
  arity_concl B' = Some s -> pos_lift_value f = true ->
  positivity_step Γ
    (tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a)
    (up_at (B'{0 := a}) s' (tApp na' sA' sB' A' B' f a)).
Proof.
  intros concl value. eapply pos_upA_beta; [|exact concl|exact value].
  cbn [arity_core]. f_equal. eapply arity_core_arity. exact concl.
Qed.

Lemma pos_upA_cofix_arity Γ na sA sB A B na' sA' sB' A' B' s s' f a :
  arity_concl B' = Some s -> pos_cofix_value f = true ->
  positivity_step Γ
    (tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a)
    (up_at (B'{0 := a}) s' (tApp na' sA' sB' A' B' f a)).
Proof.
  intros concl value. eapply pos_upA_cofix; [|exact concl|exact value].
  cbn [arity_core]. f_equal. eapply arity_core_arity. exact concl.
Qed.

(** Any number of steps. *)
Inductive positivity_reduction (Γ : context) : term -> term -> Type :=
| pos_red_refl t : positivity_reduction Γ t t
| pos_red_step t u v :
    positivity_step Γ t u -> positivity_reduction Γ u v ->
    positivity_reduction Γ t v.
End Steps.

(** The production reduction relation is an opt-in instance, like the
    positivity criterion ([PCUICPositivityDefault]): a file selects it by
    importing this module, and a file that keeps [PositivityReduction]
    abstract is not affected by it. *)
#[export] Instance pcuic_positivity_reduction : PositivityReduction :=
  fun Σ Γ t u => positivity_reduction Σ Γ t u.
