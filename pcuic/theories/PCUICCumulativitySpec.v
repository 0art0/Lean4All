(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import CRelationClasses.
From Equations.Type Require Import Relation Relation_Properties.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Definition cumul_predicate (cumul : context -> term -> term -> term -> Type) cumul_universe Γ p p' pty ps :=
  All3 (cumul Γ) p.(pparams) p'.(pparams) pty ×
  cmp_universe_instance cumul_universe p.(puinst) p'.(puinst) ×
  eq_context_upto_names p.(pcontext) p'.(pcontext) ×
  cumul (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort ps).

Definition cumul_predicate_dep
  {cumul : context -> term -> term -> term -> Type}
  {cumul_universe : Universe.t -> Universe.t -> Prop}
  {Γ p p' pty ps}
  (H : cumul_predicate cumul cumul_universe Γ p p' pty ps)
  (cumul' : forall Γ t u A, cumul Γ t u A -> Type)
  (cumul_universe' : forall x y, cumul_universe x y -> Prop)
  : Type :=
  All3_dep (cumul' Γ) H.1
  × (cmp_universe_instance_dep cumul_universe cumul_universe' H.2.1
     × (cumul' _ _ _ _ H.2.2.2)).
(* Projections rather than [let '(...) := H in ...] so that the definition
   still computes on a non-constructor [H]. *)

Lemma cumul_predicate_impl {cumul cumul' cumul_universe Γ p p' pty ps} :
  cumul_predicate cumul cumul_universe Γ p p' pty ps ->
  (forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A) ->
  cumul_predicate cumul' cumul_universe Γ p p' pty ps.
Proof.
  unfold cumul_predicate.
  intros [Hpars [Huniv [Hctx Hret]]] h.
  refine (All3_impl Hpars _ , (Huniv , (Hctx , h _ _ _ _ Hret))).
  intros x y z hxyz. exact (h _ _ _ _ hxyz).
Defined.

Definition cumul_branch (cumul_term : context -> term -> term -> term -> Type) Γ p br br' ty :=
  eq_context_upto_names br.(bcontext) br'.(bcontext) ×
  cumul_term (Γ ,,, inst_case_branch_context p br) br.(bbody) br'.(bbody) ty.

Definition cumul_branches cumul_term Γ p brs brs' typs := All3 (cumul_branch cumul_term Γ p) brs brs' typs.

Definition cumul_mfixpoint (cumul_term : context -> term -> term -> term -> Type) Γ mfix mfix' :=
  All2 (fun d d' =>
    ∑ s, cumul_term Γ d.(dtype) d'.(dtype) (tSort s) ×
    cumul_term (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype)) ×
    d.(rarg) = d'.(rarg) ×
    eq_binder_annot d.(dname) d'.(dname)
  ) mfix mfix'.

(* Dependent liftings and non-dependent [impl] lemmas for the combinators
   above; used by the induction principles at the end of this file. *)

Definition cumul_branch_dep
  {cumul_term : context -> term -> term -> term -> Type} {Γ p br br' ty}
  (H : cumul_branch cumul_term Γ p br br' ty)
  (cumul_term' : forall Γ t u A, cumul_term Γ t u A -> Type)
  : Type :=
  cumul_term' _ _ _ _ H.2.

Definition cumul_branches_dep
  {cumul_term : context -> term -> term -> term -> Type} {Γ p brs brs' typs}
  (H : cumul_branches cumul_term Γ p brs brs' typs)
  (cumul_term' : forall Γ t u A, cumul_term Γ t u A -> Type)
  : Type :=
  All3_dep (fun br br' ty (h : cumul_branch cumul_term Γ p br br' ty) =>
              cumul_branch_dep h cumul_term') H.

Definition cumul_mfixpoint_dep
  {cumul_term : context -> term -> term -> term -> Type} {Γ mfix mfix'}
  (H : cumul_mfixpoint cumul_term Γ mfix mfix')
  (cumul_term' : forall Γ t u A, cumul_term Γ t u A -> Type)
  : Type :=
  All2_dep (fun d d' Hd =>
      (cumul_term' Γ d.(dtype) d'.(dtype) (tSort Hd.π1) (Hd.π2).1)
    × (cumul_term' (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody)
         (lift0 #|fix_context mfix| d.(dtype)) ((Hd.π2).2).1)) H.

Lemma cumul_branches_impl {cumul cumul' Γ p brs brs' typs} :
  cumul_branches cumul Γ p brs brs' typs ->
  (forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A) ->
  cumul_branches cumul' Γ p brs brs' typs.
Proof.
  unfold cumul_branches, cumul_branch.
  intros H h. refine (All3_impl H _).
  intros x y z [hctx hbod]. exact (hctx , h _ _ _ _ hbod).
Defined.

Lemma cumul_mfixpoint_impl {cumul cumul' Γ mfix mfix'} :
  cumul_mfixpoint cumul Γ mfix mfix' ->
  (forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A) ->
  cumul_mfixpoint cumul' Γ mfix mfix'.
Proof.
  unfold cumul_mfixpoint.
  intros H h. refine (All2_impl H _).
  intros x y [s [hty [hbod [hrarg hname]]]].
  exact (existT _ s (h _ _ _ _ hty , (h _ _ _ _ hbod , (hrarg , hname)))).
Defined.

Reserved Notation " Σ ;;; Γ ⊢ t ≤s[ pb ] u : A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ≤s[ pb ]  u : A ").

Definition cumul_Ind_univ {cf} (Σ : global_env_ext) pb i napp :=
  cmp_global_instance Σ (compare_universe Σ) pb (IndRef i) napp.

Definition cumul_Construct_univ {cf} (Σ : global_env_ext) pb  i k napp :=
  cmp_global_instance Σ (compare_universe Σ) pb (ConstructRef i k) napp.

Definition is_relevant (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type) 
  (Σ : global_env_ext) Γ A :=
  ∑ s, typing Σ Γ A (tSort s) * isSortRel s Relevant.

Definition is_irrelevant (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type) 
  (Σ : global_env_ext) Γ A :=
  ∑ s, typing Σ Γ A (tSort s) * isSortRel s Irrelevant.

(** [bctx] is the context stored in the generated branches, and must be the
    *uninstantiated* constructor branch context: [on_free_vars] and [wf_branch]
    require every [bcontext] to be closed under the parameters.  [ctx] is the
    context the de Bruijn indices refer to, which is the instantiated one.  The
    two have the same length, so the index arithmetic is the same for both.

    [ctx_args] is the suffix of [ctx] that is still to be projected, so the
    declaration being treated sits at position [#|ctx| - S #|ctx_args|] of
    [ctx], and that is the index its branch body returns: an index in the
    *unsmashed* context, which is what a branch of a [tCase] on [ctx] binds.

    A let-declaration gets no projection of its own.  It is not a component of
    the scrutinee: its value is determined by the assumptions around it, and
    [expand_lets] has already replaced it in the branch body [iota_red]
    substitutes into.  So the list holds exactly one entry per assumption, its
    [i]-th entry projecting the [i]-th entry of [smash_context [] ctx_args],
    and its length is [context_assumptions ctx_args]
    ([make_projections_length]).

    That is also why the return predicate substitutes into
    [expand_lets ctx_args (decl_type d)] and not into [decl_type d] itself: the
    type of the declaration lives in [ctx_args], [expand_lets] moves it to
    [smash_context [] ctx_args], and [proj_list] is precisely a substitution
    for that smashed context.  On a let-free [ctx_args], [expand_lets] is the
    identity. *)
Fixpoint make_projections ci c pparams puinst pcontext (bctx ctx ctx_args : context) :=
  match ctx_args with
  | [] => []
  | d :: ctx_args =>
    let proj_list := make_projections ci c pparams puinst pcontext bctx ctx ctx_args in
    match d.(decl_body) with
    | Some _ => proj_list
    | None =>
      (* The result is a term of the ambient context, but it is placed as
         [preturn], which map_predicate_shift traverses under #|pcontext|
         binders, so it must be lifted.  This also makes the motive constant,
         which is what a projection encoded as a match needs: its result type
         must not depend on the scrutinee.  Without the lift no commutation
         lemma for rename or inst is statable at all, since proj_list then
         occurs at two binder depths. *)
      let Tsubst := lift0 #|pcontext|
                      (subst0 proj_list (expand_lets ctx_args d.(decl_type))) in
      tCase ci (mk_predicate pparams puinst pcontext Tsubst) c
        [mk_branch bctx (tRel (#|ctx| - (S #|ctx_args|)))] :: proj_list
    end
  end.

Lemma make_projections_length ci c pparams puinst pcontext bctx ctx ctx_args :
  #|make_projections ci c pparams puinst pcontext bctx ctx ctx_args| =
  context_assumptions ctx_args.
Proof.
  induction ctx_args as [|[na [b|] ty] ctx_args ih]; cbn; auto.
  all: now rewrite ih.
Qed.

(** [ctx] only ever enters [make_projections] through its length, in the de
    Bruijn index of the branch body, so a context of the same length may be put
    in its place.  Both the renaming and the instantiation commutation lemmas
    need this to bring the [ctx] and [ctx_args] arguments back in step. *)
Lemma make_projections_ctx_length ci c pparams puinst pcontext bctx ctx ctx' ctx_args :
  #|ctx| = #|ctx'| ->
  make_projections ci c pparams puinst pcontext bctx ctx ctx_args =
  make_projections ci c pparams puinst pcontext bctx ctx' ctx_args.
Proof.
  intros h. induction ctx_args as [|[na [b|] ty] ctx_args ih]; cbn.
  - reflexivity.
  - exact ih.
  - rewrite ih. now rewrite h.
Qed.

Lemma eq_context_upto_names_context_assumptions (Gamma Delta : context) :
  eq_context_upto_names Gamma Delta ->
  context_assumptions Gamma = context_assumptions Delta.
Proof.
  induction 1 as [|d d' Gamma' Delta' hd _ ih]; [reflexivity|].
  destruct hd; cbn; now rewrite ih.
Qed.

(** The branch context [case_branch_type] computes has the same assumptions as
    the [bcontext] the branch stores: instantiation preserves
    [context_assumptions], and the two are alpha-equal by the premise
    [case_branch_typing] carries. *)
Lemma case_branch_context_assumptions_alpha ind mdecl p br cdecl :
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind mdecl cdecl) ->
  context_assumptions
    (case_branch_context ind mdecl p (forget_types br.(bcontext)) cdecl) =
  context_assumptions br.(bcontext).
Proof.
  intros halpha.
  apply All2_length in halpha as hlen.
  unfold case_branch_context, case_branch_context_gen,
    pre_case_branch_context_gen.
  rewrite map2_set_binder_name_context_assumptions.
  - rewrite inst_case_context_assumptions.
    symmetry. now apply eq_context_upto_names_context_assumptions.
  - unfold forget_types. len. rewrite hlen. now len.
Qed.

(** The arity obligation of [cumul_iota_irrel] below: the projection list it
    hands to [iota_red 0] has exactly the [context_assumptions br.(bcontext)]
    entries that [expand_lets (inst_case_branch_context p br)] leaves to be
    filled. *)
Lemma make_projections_case_branch_length ind mdecl idecl cdecl p br ptm ci_br x :
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind mdecl cdecl) ->
  let cbty := case_branch_type ind mdecl idecl p br ptm 0 cdecl in
  let get_proj y := List.rev (make_projections ci_br y p.(pparams) p.(puinst)
                       p.(pcontext) (cstr_branch_context ind mdecl cdecl)
                       cbty.1 cbty.1) in
  #|get_proj x| = context_assumptions br.(bcontext).
Proof.
  intros halpha cbty get_proj.
  unfold get_proj, cbty.
  rewrite List.length_rev, make_projections_length, case_branch_type_fst.
  now apply case_branch_context_assumptions_alpha.
Qed.

(** ** Typing relation *)

Include PCUICEnvTyping.

(* ---------------------------------------------------------------------- *)
(* Defined here rather than in PCUICTyping.v: the typed cumulativity        *)
(* rules below must mirror the premises of the corresponding typing         *)
(* rules, and this file is imported *by* PCUICTyping.v, so these            *)
(* definitions have to precede it.                                          *)
(* ---------------------------------------------------------------------- *)

(* AXIOM Postulate existence of a guard condition checker *)

Inductive FixCoFix : Type := Fix | CoFix.

Class GuardChecker :=
{ (* guard check for both fixpoints (Fix) and cofixpoints (CoFix)  *)
  guard : FixCoFix -> global_env_ext -> context -> mfixpoint term -> Prop ;
}.

Axiom guard_checking : GuardChecker.
#[global]
Existing Instance guard_checking.

Definition fix_guard := guard Fix.
Definition cofix_guard := guard CoFix.

Definition destInd (t : term) :=
  match t with
  | tInd ind u => Some (ind, u)
  | _ => None
  end.

Definition isFinite (r : recursivity_kind) :=
  match r with
  | Finite => true
  | _ => false
  end.

Definition isCoFinite (r : recursivity_kind) :=
  match r with
  | CoFinite => true
  | _ => false
  end.

Definition check_recursivity_kind
  (lookup: kername -> option global_decl) ind r :=
  match lookup ind with
  | Some (InductiveDecl mib) => ReflectEq.eqb mib.(ind_finite) r
  | _ => false
  end.

(** No body of the block declares primitive projections.  A match or a
    fixpoint on such a record is ruled out: record eta makes it convertible
    to the same computation on the projections, and a weak head machine
    that does not eta expand a stuck scrutinee could not see that
    conversion.  See [case_side_conditions]. *)
Definition check_no_projections
  (lookup: kername -> option global_decl) ind :=
  match lookup ind with
  | Some (InductiveDecl mib) =>
      forallb (fun idecl => match idecl.(ind_projs) with [] => true | _ => false end)
        mib.(ind_bodies)
  | _ => false
  end.

Definition check_one_fix d :=
  let '{| dname := na;
         dtype := ty;
         dbody := b;
         rarg := arg |} := d in
  let '(ctx, ty) := decompose_prod_assum [] ty in
  match nth_error (List.rev (smash_context [] ctx)) arg with
  | Some argd =>
    let (hd, args) := decompose_app argd.(decl_type) in
    match destInd hd with
    | Some (mkInd mind _, u) => Some mind
    | None => None (* Not recursive on an inductive type *)
    end
  | None => None (* Recursive argument not found *)
  end.

Definition wf_fixpoint_gen
  (lookup: kername -> option global_decl) mfix :=
  forallb (isLambda ∘ dbody) mfix &&
  let checks := map check_one_fix mfix in
  match map_option_out checks with
  | Some (ind :: inds) =>
    (* Check that mutually recursive fixpoints are all on the same mututal
       inductive block *)
    forallb (eqb ind) inds &&
    check_recursivity_kind lookup ind Finite &&
    check_no_projections lookup ind
  | _ => false
  end.

Definition wf_fixpoint (Σ : global_env) := wf_fixpoint_gen (lookup_env Σ).

Definition check_one_cofix d :=
  let '{| dname := na;
         dtype := ty;
         dbody := b;
         rarg := arg |} := d in
  let '(ctx, ty) := decompose_prod_assum [] ty in
  let (hd, args) := decompose_app ty in
  match destInd hd with
  | Some (mkInd ind _, u) => Some ind
  | None => None (* Not recursive on an inductive type *)
  end.

Definition wf_cofixpoint_gen
  (lookup: kername -> option global_decl) mfix :=
  let checks := map check_one_cofix mfix in
  match map_option_out checks with
  | Some (ind :: inds) =>
    (* Check that mutually recursive cofixpoints are all producing
       coinductives in the same mututal coinductive block *)
    forallb (eqb ind) inds &&
    check_recursivity_kind lookup ind CoFinite
  | _ => false
  end.

Definition wf_cofixpoint (Σ : global_env) := wf_cofixpoint_gen (lookup_env Σ).

Variant case_side_conditions `{checker_flags} wf_local_fun typing Σ Γ ci p ps mdecl idecl indices predctx :=
| case_side_info
    (eq_npars : mdecl.(ind_npars) = ci.(ci_npar))
    (wf_pred : wf_predicate mdecl idecl p)
    (cons : consistent_instance_ext Σ (ind_universes mdecl) p.(puinst))
    (wf_pctx : wf_local_fun Σ (Γ ,,, predctx))
    (* The predicate context is fixed, it is only used as a cache for information from the
      global environment *)
    (conv_pctx : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl))
    (allowed_elim : is_allowed_elimination idecl.(ind_kelim) ps)
    (elim_relevance : isSortRel ps ci.(ci_relevance))
    (ind_inst : ctx_inst (typing Σ) Γ (p.(pparams) ++ indices)
                         (List.rev (subst_instance p.(puinst)
                                                   (ind_params mdecl ,,, ind_indices idecl : context))))
    (not_cofinite : isCoFinite mdecl.(ind_finite) = false)
    (* No match on a record with primitive projections.  Record eta relates
       [x] to the constructor applied to its projections, so a match on a
       stuck [x] is convertible to its branch instantiated with those
       projections, which weak head reduction does not compute.  The branch
       on the projections is always available instead. *)
    (no_projs : idecl.(ind_projs) = []).

Variant case_branch_typing `{checker_flags} wf_local_fun typing Σ Γ (ci:case_info) p ps mdecl idecl ptm  brs :=
| case_branch_info
    (wf_brs : wf_branches idecl brs)
    (brs_ty :
       All2i (fun i cdecl br =>
        (* Also a cache, brctxty is built from br.(bcontext) by substituting in the
           parameters and universe instance  *)
                eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ×
                let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
                (wf_local_fun Σ (Γ ,,, brctxty.1) ×
                ((typing Σ (Γ ,,, brctxty.1) br.(bbody) (brctxty.2)) ×
                (typing Σ (Γ ,,, brctxty.1) brctxty.2 (tSort ps)))))
             0 idecl.(ind_ctors) brs).

Scheme All for case_side_conditions. 

(** * Definition of cumulativity and conversion relations *)
Local Unset Elimination Schemes.

Inductive cumulSpec0 {cf : checker_flags} 
  (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) Γ (pb : conv_pb) : term -> term -> term -> Type :=

(* transitivity *)

| cumul_Trans : forall t u v A,
    (* typing instead of is_closed_context *)
    is_closed_context Γ -> 
    Σ ;;; Γ ⊢ t ≤s[pb] u : A ->
    Σ ;;; Γ ⊢ u ≤s[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤s[pb] v : A

(* symmetry *)

| cumul_Sym : forall t u A,
    Σ ;;; Γ ⊢ t ≤s[Conv] u : A ->
    Σ ;;; Γ ⊢ u ≤s[pb] t : A

(* reflexivity *)

| cumul_Refl : forall t A,
    typing Σ Γ t A ->
    Σ ;;; Γ ⊢ t ≤s[pb] t : A

(* type conversion: the judgement must be closed under conversion of the type,
   exactly as typing is via type_Cumul.  Without it cumulSpec0 is not stable
   under type_Cumul, and any induction over typing whose motive is a cumulSpec0
   statement at a fixed type index gets stuck there.  Cf. [conv] of
   https://github.com/CoqHott/logrel-mltt Definition/Typed.agda:
     conv : Γ ⊢ t ≡ u ∷ A ^ r -> Γ ⊢ A ≡ B ^ r -> Γ ⊢ t ≡ u ∷ B ^ r *)
| cumul_Cumul : forall t u A B s,
    Σ ;;; Γ ⊢ t ≤s[pb] u : A ->
    typing Σ Γ B (tSort s) ->
    Σ ;;; Γ ⊢ A ≤s[Conv] B : tSort s ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : B

(* Conversion rules. The legacy [pb] index is retained for API compatibility;
   all universe comparisons use equality, including at [Cumul]. *)

| cumul_Ind : forall i u u' mdecl idecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    (* Inductive cumulativity is deliberately NOT available: the instances are
       compared POSITIONWISE at [Conv], exactly as in [cumul_Const], and not
       through the declaration's variance.  Lean, whose type theory this
       development targets, has no cumulative inductives, so the feature is
       out of scope.  Comparing through the variance would also be UNSOUND
       here: [A] is pinned by typing the left side only, while a
       variance-related [u'] gives the right side a different type.  [u']
       still needs its own consistency, for the reason recorded at
       [cumul_Const]: [cmp_universe_instance] does not syntactically give
       declaredness of its levels.

       There is NO ARGUMENT SPINE, and the rule mirrors [type_Ind] exactly.  A
       spine would serve ONLY to carry inductive cumulativity, where the
       declaration's variance relates [mkApps (tInd i u) args] to
       [mkApps (tInd i u') args'] directly, at once, so that the rule has to
       see the whole application.  With the variance ruled out a spine is not
       merely idle but harmful: the list [typs] is tied to the inductive's
       telescope by no premise at all, and the type [A] of the conclusion has
       to be supplied by a typing premise on the left-hand side, which leaves
       the right-hand side untypeable without inversion onto an inductive
       spine.  Argument comparisons are spelled by iterated [cumul_App]
       instead, which threads the domain and codomain of each [tProd] and so
       pins every intermediate type by construction. *)
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ ⊢ tInd i u ≤s[pb] tInd i u' : idecl.(ind_type)@[u]

| cumul_Construct : forall i k u u' mdecl idecl cdecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    (* As in [cumul_Ind], the instances are compared positionwise at [Conv]
       rather than through the declaration's variance.  [u'] still needs its
       own consistency: [cmp_universe_instance] does not syntactically give
       declaredness of its levels, and [consistent_instance]'s first conjunct
       is exactly that syntactic check, so without this premise the right-hand
       side could be untypeable at any type.

       There is NO ARGUMENT SPINE here either, for the same reason as at
       [cumul_Ind]: one would carry inductive cumulativity and nothing else.
       The rule mirrors [type_Construct], concluding at
       [type_of_constructor mdecl cdecl (i, k) u], which is a CLOSED form, so
       the right-hand side is typed by [type_Construct] at [u'] followed by
       [type_Cumul] with no inversion anywhere.  Arguments are compared by
       iterated [cumul_App]. *)
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ ⊢ tConstruct i k u ≤s[pb] tConstruct i k u'
         : type_of_constructor mdecl cdecl (i, k) u

| cumul_Sort : forall s s',
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    wf_sort Σ s -> wf_sort Σ s' ->
    compare_sort Σ Conv s s' ->
    Σ ;;; Γ ⊢ tSort s ≤s[pb] tSort s' : tSort (Sort.super s')

| cumul_Const : forall c decl u u',
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constant Σ c decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    (* cmp_universe_instance does not syntactically give declaredness of u'.
       It may be recoverable semantically, but only through a valuation
       argument; type_Const carries the hypothesis, so this rule does too. *)
    consistent_instance_ext Σ decl.(cst_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ ⊢ tConst c u ≤s[pb] tConst c u' : decl.(cst_type)@[u]

(* congruence rules *)

| cumul_App : forall t t' u u' na A B s,
    (* type_App's "paranoid" premise, which it keeps for the same reason: it is
       what validity would otherwise have to supply. *)
    typing Σ Γ (tProd na A B) (tSort s) ->
    Σ ;;; Γ ⊢ t ≤s[pb] t' : tProd na A B  ->
    Σ ;;; Γ ⊢ u ≤s[Conv] u' : A ->
    Σ ;;; Γ ⊢ tApp t u ≤s[pb] tApp t' u' : B{0 := u}

| cumul_Lambda : forall na na' ty ty' codom s s2 t t',
    eq_binder_annot na na' ->
    (* mirrors type_Lambda; needed to build wf_local for Γ ,, vass na ty.
       Sort-pinned at the same [s] as the premise below, as in cumul_Prod. *)
    lift_typing typing Σ Γ (j_vass_s na ty s) ->
    Σ ;;; Γ ⊢ ty ≤s[Conv] ty' : tSort s ->
    (* The CODOMAIN is sorted.  This goes BEYOND mirroring [type_Lambda],
       which does not sort its codomain, and that is a deliberate departure:
       without it the right half of this case in
       [PCUICCumulTyping.cumulSpec0_typing] cannot retype [tLambda na' ty' t']
       at [tProd na ty codom], the sort of that product being exactly what is
       missing, and [cumul_Lambda_right] of PCUICValidity.v takes precisely
       this premise.  The price is paid in Typing/PCUICUnivInstanceCongr.v,
       which has to rebuild this rule out of [type_Lambda]'s premises and
       therefore needs validity.  What is bought is a SMALLER specification,
       hence an easier specification-implies-algorithm direction. *)
    typing Σ (Γ ,, vass na ty) codom (tSort s2) ->
    Σ ;;; Γ ,, vass na ty ⊢ t ≤s[Conv] t' : codom ->
    Σ ;;; Γ ⊢ tLambda na ty t ≤s[pb] tLambda na' ty' t' : tProd na ty codom

| cumul_Prod : forall na na' a a' b b' s1 s2,
    eq_binder_annot na na' ->
    (* mirrors type_Prod: pins isSortRel s1 na.(binder_relevance) *)
    lift_typing typing Σ Γ (j_vass_s na a s1) ->
    Σ ;;; Γ ⊢ a ≤s[Conv] a' : tSort s1 ->
    Σ ;;; Γ ,, vass na a ⊢ b ≤s[pb] b' : tSort s2 ->
    Σ ;;; Γ ⊢ tProd na a b ≤s[pb] tProd na' a' b' : tSort (Sort.sort_of_product s1 s2)

| cumul_LetIn : forall na na' t t' ty ty' codom s s2 u u',
    eq_binder_annot na na' ->
    (* mirrors type_LetIn; needed to build wf_local for Γ ,, vdef na t ty.
       Sort-pinned at the same [s] as the premise below (there is no j_vdef_s,
       hence the explicit Judge). *)
    lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
    Σ ;;; Γ ⊢ t ≤s[Conv] t' : ty ->
    Σ ;;; Γ ⊢ ty ≤s[Conv] ty' : tSort s ->
    (* As at [cumul_Lambda], and for the same half of the same proof:
       [cumul_LetIn_right] takes it. *)
    typing Σ (Γ ,, vdef na t ty) codom (tSort s2) ->
    Σ ;;; Γ ,, vdef na t ty ⊢ u ≤s[Conv] u' : codom ->
    Σ ;;; Γ ⊢ tLetIn na t ty u ≤s[pb] tLetIn na' t' ty' u' : tLetIn na t ty codom

| cumul_Case : forall ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
    let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
    (* mirrors type_Case: without these, mdecl/idecl -- hence predctx, ptm and
       the type in the conclusion -- are arbitrary, and brs is never typed. *)
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p ps mdecl idecl ptm brs ->
    (* The FOUR MIRROR premises, at the RIGHT-hand predicate [p'].  They go
       beyond mirroring [type_Case], and they are exactly the four
       [cn_Case] of Conversion/PCUICAlgoConv.v already carries, for the
       reason its design note gives: without them the primed side is never
       typed, so the right half of case 13 in
       [PCUICCumulTyping.cumulSpec0_typing] has to transport
       [case_side_conditions] and [case_branch_typing] from [p] to [p'] along
       the predicate conversion, which is most of (G8).  With them that half
       is [type_Case] at [p'] plus the retyping of [c'] at the [p'] spine and
       one [type_Cumul], and (G8) shrinks to those two.  The SCRUTINEE mirror
       is deliberately NOT here: it would be subject reduction at the
       scrutinee for (O2), whose [wh_case] case builds this rule, and that is
       a fact (O2) does not need today. *)
    typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps') ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
    cumul_predicate (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) (compare_universe Σ Conv) Γ p p' pty ps ->
    Σ ;;; Γ ⊢ c ≤s[Conv] c' : (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    cumul_branches (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) Γ p brs brs' typs ->
    Σ ;;; Γ ⊢ tCase ci p c brs ≤s[pb] tCase ci p' c' brs' : mkApps ptm (indices ++ [c])

| cumul_Proj : forall p c c' u mdecl idecl cdecl pdecl args s,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    (* The CONCLUSION TYPE is sorted.  Like [cumul_Lambda]'s and
       [cumul_LetIn]'s codomain premises this goes beyond mirroring
       [type_Proj], which does not sort the projection's instantiated type,
       and for the same reason: the right half of this case in
       [PCUICCumulTyping.cumulSpec0_typing] retypes [tProj p c'] along a
       substitution congruence, and both [type_Cumul]'s second premise and
       the congruence (G5) want that sort.  The premise is free at every
       construction site except the ones that already carry validity, where it
       is free too. *)
    typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ->
    Σ ;;; Γ ⊢ c ≤s[Conv] c' : mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ ⊢ tProj p c ≤s[pb] tProj p c' : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]

| cumul_Fix : forall mfix mfix' idx decl,
    nth_error mfix idx = Some decl ->
    (* mirrors type_Fix, on both mfixpoints: the guard condition is an axiom and
       wf_fixpoint is a decidable check, neither transportable along conversion *)
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
    wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A ) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tFix mfix idx ≤s[pb] tFix mfix' idx : decl.(dtype)

| cumul_CoFix : forall mfix mfix' idx decl,
    nth_error mfix idx = Some decl ->
    (* mirrors type_CoFix, on both mfixpoints *)
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
    wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tCoFix mfix idx ≤s[pb] tCoFix mfix' idx : decl.(dtype)

(* | cumul_Prim p p' :
  wf_local Σ Γ ->
  primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag p) cdecl ->
  primitive_typing_hyps typing Σ Γ p ->
  Σ ;;; Γ |- tPrim p : prim_type p prim_ty
  onPrims (fun x y => Σ ;;; Γ ⊢ x ≤s[Conv] y) (compare_universe Σ Conv) p p' ->
  Σ ;;; Γ ⊢ tPrim p ≤s[pb] tPrim p' 
*)

(** Reductions *)

(** Beta red *)
| cumul_beta : forall na A t a B sB,
    lift_typing typing Σ Γ (j_vass na A) ->
    typing Σ (Γ ,, vass na A) t B ->
    (* The CODOMAIN is sorted.  This is what [type_App] needs to retype the
       redex, in the shape [Σ ;;; Γ |- tProd na A B : tSort _], and it is the
       only thing the presupposition proof of PCUICCumulTyping.v was using
       validity for on this side.  There is no [type_*] rule that produces a
       redex, so nothing has to rebuild this rule out of a typing derivation
       and the premise is free at every construction site.  The CONGRUENCES
       cannot be enriched the same way, since a [type_*] rule does have to
       rebuild them. *)
    typing Σ (Γ ,, vass na A) B (tSort sB) ->
    typing Σ Γ a A ->
    Σ ;;; Γ ⊢ tApp (tLambda na A t) a ≤s[pb] t {0 := a} : B {0 := a}

(** Let *)
| cumul_zeta : forall na A t a B sB,
    (* mirrors type_LetIn: the definition [a] must be in scope in the body's
       context, so this is j_vdef/vdef, not j_vass/vass (which was a verbatim
       copy of cumul_beta's premises). *)
    lift_typing typing Σ Γ (j_vdef na a A) ->
    typing Σ (Γ ,, vdef na a A) t B ->
    (* As at [cumul_beta]: the sort of the body's type, which is what
       [type_LetIn] plus one [type_Cumul] needs to retype the redex. *)
    typing Σ (Γ ,, vdef na a A) B (tSort sB) ->
    Σ ;;; Γ ⊢ tLetIn na a A t ≤s[pb] t {0 := a} : B {0 := a}

| cumul_rel i body decl :
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    nth_error Γ i = Some decl ->
    decl.(decl_body) = Some body ->
    Σ ;;; Γ ⊢ tRel i ≤s[pb] lift0 (S i) body : lift0 (S i) decl.(decl_type)

(** iota red for relevant types *)
| cumul_iota_rel : forall ci mdecl idecl c u args p ps brs br indices,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    typing Σ Γ (mkApps (tConstruct ci.(ci_ind) c u) args) (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams)++indices)) ->
    is_relevant typing Σ Γ (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams)++indices)) ->
    (* mirrors type_Case: the branches were otherwise never typed *)
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ) typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ) typing Σ Γ ci p ps mdecl idecl ptm brs ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    (* the scrutinee is the WHOLE application, so the type is
       mkApps ptm (indices ++ [mkApps (tConstruct ..) args]); dropping [args]
       here would leave this rule's left-hand side unprovable outright. *)
    Σ ;;; Γ ⊢ tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs  ≤s[pb] iota_red ci.(ci_npar) p args br 
      : mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c u) args])

(** iota red for irrelevant types *)
(** following the paper https://nantes-universite.hal.science/hal-05688985/ *)
(** we just check that the return type of the match and the type of the (unique) branch coincide *)
| cumul_iota_irrel : forall ci mdecl idecl cdecl indices c p ps brs br s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    (* SINGLETON ELIMINATION, and the rule is UNSOUND without it.  The
       right-hand side projects the constructor's arguments out of the
       scrutinee with [make_projections], each projection a [tCase] at
       [Irrelevant] whose motive is the projected argument's own type, and
       [type_Case] types such a projection only under
       [case_side_conditions], which carries
       [is_allowed_elimination idecl.(ind_kelim)] at that motive's sort.
       [is_irrelevant] above is about the SCRUTINEE's type, so it pins
       [idecl]'s own sort and says nothing about its constructor's argument
       types; an inductive in [sProp] with one constructor taking an argument
       in [sType] has [ind_kelim = IntoProp], a case on it into an [sProp]
       motive type checks, and that argument's projection cannot be typed at
       all.

       Stated as "every sort is allowed" rather than as
       [ind_kelim = IntoAny] so that it is usable where it is needed, which is
       at one motive sort at a time.  For an inductive in [sProp] the two are
       the same condition: [check_ind_sorts] asks
       [allowed_eliminations_subset ind_kelim (elim_sort_prop_ind ...)], and
       [elim_sort_prop_ind] is [IntoAny] exactly when the inductive is empty
       or is a SINGLETON whose constructor's arguments are all propositional.
       That is also exactly when projecting a proof's fields is sound. *)
    (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
    typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams)++indices)) ->
    is_irrelevant typing Σ Γ (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams)++indices)) -> 
    (* mirrors type_Case, as for cumul_iota_rel *)
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ) typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ) typing Σ Γ ci p ps mdecl idecl ptm brs ->
    nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    (* At [Conv], not at the [pb] of the conclusion.  This rule is a REDUCTION
       rule: it says the match reduces to its single branch, and the premise
       is the side condition that the return type and the branch type agree,
       not a place where cumulativity is being used.  Carried at [pb] it
       would not line up with [PCUICReduction.red_iota_irrel], which carries
       it at [Conv], and closing the right half of this rule's validity would
       then need that mismatch as a standing assumption. *)
    Σ ;;; Γ ,,, cbty.1 ⊢ lift0 #|cbty.1| (mkApps ptm (indices ++ [c])) ≤s[Conv] cbty.2 : tSort s ->
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    (* One projection per *assumption* of the branch context, and no let-free
       restriction: its length is [context_assumptions br.(bcontext)]
       ([make_projections_case_branch_length]), which is exactly the number of
       terms [iota_red 0] consumes.

       The [List.rev] is the argument order.  [make_projections] emits the
       projections in context order, the innermost (most recently bound)
       assumption first, which is the order the return predicates substitute
       them in; [iota_red] reverses the list it is given, so what it must be
       given is the constructor-application order, outermost argument first,
       exactly as [cumul_iota_rel] hands it [args].  Without the [List.rev] the
       branch body would receive its arguments backwards. *)
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(puinst)
                        p.(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1
                        cbty.1) in
    (* 0, not ci_npar: [get_proj c] is the branch's arguments alone, with no
       parameters in front to skip, unlike cumul_iota_rel's [args]. *)
    Σ ;;; Γ ⊢ tCase ci p c brs ≤s[pb] iota_red 0 p (get_proj c) br : mkApps ptm (indices ++ [c])

(** Fix unfolding, with guard *)
| cumul_fix : forall mfix idx args narg fn arg Targ T,
    (* Only unfold a fixpoint whose STRUCTURAL ARGUMENT has a relevant type.
       [T], the type of the fixpoint application itself, is the WRONG type to
       ask relevance of: what decides whether the recursive call may fire is
       the argument being matched on, exactly as [cumul_iota_rel] asks it of
       the scrutinee.  Asking it of [T] would also make the rule undecidable
       in practice, [T] not being determined by the redex, and it is the
       premise that would block (O2). *)
    typing Σ Γ (mkApps (tFix mfix idx) args) T ->
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg args = true ->
    nth_error args narg = Some arg ->
    typing Σ Γ arg Targ ->
    is_relevant typing Σ Γ Targ ->
    Σ ;;; Γ ⊢ mkApps (tFix mfix idx) args ≤s[pb] mkApps fn args : T

(** CoFix-case unfolding *)
| cumul_cofix_case : forall ip p mfix idx args narg fn brs T,
    typing Σ Γ (tCase ip p (mkApps (tCoFix mfix idx) args) brs) T ->
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ ⊢ tCase ip p (mkApps (tCoFix mfix idx) args) brs ≤s[pb] tCase ip p (mkApps fn args) brs : T

(** CoFix-proj unfolding *)
| cumul_cofix_proj : forall p mfix idx args narg fn T,
    typing Σ Γ (tProj p (mkApps (tCoFix mfix idx) args)) T ->
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ ⊢ tProj p (mkApps (tCoFix mfix idx) args) ≤s[pb] tProj p (mkApps fn args) : T

(** Constant unfolding *)
| cumul_delta : forall c decl body (isdecl : declared_constant Σ c decl) u,
    typing Σ Γ (tConst c u) (decl.(cst_type)@[u]) ->
    decl.(cst_body) = Some body ->
    Σ ;;; Γ ⊢ tConst c u ≤s[pb] body@[u] : decl.(cst_type)@[u]

(** Proj *)
| cumul_proj : forall p args u arg T,
    typing Σ Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) T ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    Σ ;;; Γ ⊢ tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) ≤s[pb] arg : T

(** Proof Irrelveance *)
| cumul_PI : forall t u A,
    typing Σ Γ t A ->
    typing Σ Γ u A ->
    is_irrelevant typing Σ Γ A ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : A

(** η for functions *)
| cumul_η_fun : forall na t u A B,
    (* logrel-mltt's η-eq carries the domain judgement `Γ ⊢ F`; recovering it
       from the tProd typing below would need inversion. *)
    lift_typing typing Σ Γ (j_vass na A) ->
    typing Σ Γ t (tProd na A B) ->
    typing Σ Γ u (tProd na A B) ->
    Σ ;;; Γ ,, vass na A ⊢ tApp (lift0 1 t) (tRel 0) ≤s[Conv] tApp (lift0 1 u) (tRel 0) : B ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : tProd na A B

(** η for records *)
| cumul_η_record : forall t u p mdecl idecl cdecl pdecl univ args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    let ind := p.(proj_ind) in
    typing Σ Γ t (mkApps (tInd ind univ) args) ->
    typing Σ Γ u (mkApps (tInd ind univ) args) ->
    let nargs := mdecl.(ind_npars) in
    let build_record := tConstruct ind 0 univ in
    let get_proj x i _ := tProj (mkProjection ind nargs i) x in
    Σ ;;; Γ ⊢ mkApps build_record
                (args ++ mapi (get_proj t) (idecl.(ind_projs))) 
         ≤s[Conv] mkApps build_record
                (args ++ mapi (get_proj u) (idecl.(ind_projs))) : (mkApps (tInd ind univ) args) ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : (mkApps (tInd ind univ) args)

where " Σ ;;; Γ ⊢ t ≤s[ pb ] u : A" := (@cumulSpec0 _ _ Σ Γ pb t u A) : type_scope.

Definition convSpec `{checker_flags} typing (Σ : global_env_ext) Γ := cumulSpec0 typing Σ Γ Conv.
Definition cumulSpec `{checker_flags} typing (Σ : global_env_ext) Γ := cumulSpec0 typing Σ Γ Conv.

Include PCUICConversion.

Module PCUICConversionParSpec <: EnvironmentTyping.ConversionParSig PCUICTerm PCUICEnvironment PCUICTermUtils PCUICEnvTyping.
  Definition cumul_gen := @cumulSpec0.
End PCUICConversionParSpec.


Notation " Σ ⊢ Γ ≤s[ pb ] Δ " := (@cumul_pb_context _ pb Σ Γ Δ) (at level 50, Γ, Δ at next level) : type_scope.
Notation " Σ ⊢ Γ ≤s Δ " := (@cumul_pb_context _ Cumul Σ Γ Δ) (at level 50, Γ, Δ at next level) : type_scope.
Notation " Σ ⊢ Γ =s Δ " := (@cumul_pb_context _ Conv Σ Γ Δ) (at level 50, Γ, Δ at next level) : type_scope.

Lemma cumul_spec_refl {cf:checker_flags} typing Σ Γ pb t T : typing Σ Γ t T -> cumulSpec0 typing Σ Γ pb t t T.
Proof. intro; constructor 3; eauto. Qed.

(* ------------------------------------------------------------------------- *)
(* Induction principles for the *typed* [cumulSpec0].                          *)
(*                                                                            *)
(*   [cumulSpec0_ind_all]  (non-dependent motive)        ** RECOMMENDED **     *)
(*   [convSpec0_ind_all]   (Conv-specialised, derived from the former)         *)
(*   [cumulSpec0_rect]     (fully dependent motive)                            *)
(*                                                                            *)
(* [Local Unset Elimination Schemes.] is in force above, so [cumulSpec0] has   *)
(* no generated eliminator at all -- [destruct] still works (it builds the     *)
(* case analysis on the fly), which is all the proofs below need.             *)
(*                                                                            *)
(* NB.  [Scheme All for cumulSpec0.] is *not* what is wanted here: it would    *)
(* demand predicates on [checker_flags], [global_env_ext], [context],          *)
(* [conv_pb] and a lifting of the [typing] parameter; it is the unary          *)
(* parametricity translation, not an induction principle.  Same reason         *)
(* [All3_dep] rather than [All3_all] is used for the nested premises.          *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* [cumulSpec0_ind_all] -- NON-DEPENDENT motive.  ** RECOMMENDED **           *)
(*                                                                            *)
(*  Motive:  P : context -> conv_pb -> term -> term -> term -> Type            *)
(*                                                                            *)
(*  Conventions (the same as [typing_ind_env], PCUICTyping.v):                 *)
(*   - each *direct* recursive premise is handed over twice: the derivation    *)
(*     and its induction hypothesis;                                           *)
(*   - each *nested* recursive premise is handed over once, at the conjoined   *)
(*     relation [fun Δ t u A => cumulSpec0 .. Δ Conv t u A × P Δ Conv t u A],  *)
(*     using the very same combinators [All3] / [cumul_predicate] /            *)
(*     [cumul_branches] / [cumul_mfixpoint].  (This is [Prop_conj typing P Σ]  *)
(*     from PCUICTyping.v transposed to the 4-ary relation.)  Keeping the      *)
(*     pair together matters for [cumul_mfixpoint], whose element is a Σ-type: *)
(*     the sort [s] must be shared by the derivation and the IH.               *)
(*   - hypotheses are in DECLARATION ORDER, which is the order [destruct]      *)
(*     produces the goals in.                                                  *)
(*   - non-recursive side conditions are passed through verbatim.              *)
(* ========================================================================= *)

Section CumulSpec0IndAll.
  Context {cf : checker_flags}.
  Context (typing : forall (Σ : global_env_ext) (Γ : context),
              term -> term -> Type).
  Context (Σ : global_env_ext).
  Context (P : context -> conv_pb -> term -> term -> term -> Type).

  (* [cumulS] : the relation itself.  [cumulP pb] : the conjoined relation,
     of type [context -> term -> term -> term -> Type], as expected by
     [cumul_predicate] / [cumul_branches] / [cumul_mfixpoint]. *)
  Abbreviation cumulS Δ pb t u A := (@cumulSpec0 cf typing Σ Δ pb t u A).
  Abbreviation cumulP pb :=
    (fun Δ t u A => ((@cumulSpec0 cf typing Σ Δ pb t u A) × (P Δ pb t u A))%type).
  Abbreviation wfl Γ := (All_local_env (lift_typing1 (typing Σ)) Γ).

  Lemma cumulSpec0_ind_all :

    (* 1. cumul_Trans *)
    (forall Γ pb t u v A,
        is_closed_context Γ ->
        cumulS Γ pb t u A -> P Γ pb t u A ->
        cumulS Γ pb u v A -> P Γ pb u v A ->
        P Γ pb t v A) ->

    (* 2. cumul_Sym *)
    (forall Γ pb t u A,
        cumulS Γ Conv t u A -> P Γ Conv t u A ->
        P Γ pb u t A) ->

    (* 3. cumul_Refl *)
    (forall Γ pb t A,
        typing Σ Γ t A ->
        P Γ pb t t A) ->

    (* 4. cumul_Cumul *)
    (forall Γ pb t u A B s,
        cumulS Γ pb t u A -> P Γ pb t u A ->
        typing Σ Γ B (tSort s) ->
        cumulS Γ Conv A B (tSort s) -> P Γ Conv A B (tSort s) ->
        P Γ pb t u B) ->

    (* 5. cumul_Ind *)
    (forall Γ pb i u u' mdecl idecl,
        wfl Γ ->
        declared_inductive Σ i mdecl idecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        P Γ pb (tInd i u) (tInd i u') (idecl.(ind_type)@[u])) ->

    (* 6. cumul_Construct *)
    (forall Γ pb i k u u' mdecl idecl cdecl,
        wfl Γ ->
        declared_constructor Σ (i, k) mdecl idecl cdecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        P Γ pb (tConstruct i k u) (tConstruct i k u')
               (type_of_constructor mdecl cdecl (i, k) u)) ->

    (* 7. cumul_Sort *)
    (forall Γ pb s s',
        wfl Γ -> wf_sort Σ s -> wf_sort Σ s' ->
        compare_sort Σ Conv s s' ->
        P Γ pb (tSort s) (tSort s') (tSort (Sort.super s'))) ->

    (* 8. cumul_Const *)
    (forall Γ pb c decl u u',
        wfl Γ ->
        declared_constant Σ c decl ->
        consistent_instance_ext Σ decl.(cst_universes) u ->
        consistent_instance_ext Σ decl.(cst_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        P Γ pb (tConst c u) (tConst c u') (decl.(cst_type)@[u])) ->

    (* 9. cumul_App *)
    (forall Γ pb t t' u u' na A B s,
        typing Σ Γ (tProd na A B) (tSort s) ->
        cumulS Γ pb t t' (tProd na A B) -> P Γ pb t t' (tProd na A B) ->
        cumulS Γ Conv u u' A -> P Γ Conv u u' A ->
        P Γ pb (tApp t u) (tApp t' u') (B {0 := u})) ->

    (* 10. cumul_Lambda *)
    (forall Γ pb na na' ty ty' codom s s2 t t',
        eq_binder_annot na na' ->
        lift_typing typing Σ Γ (j_vass_s na ty s) ->
        cumulS Γ Conv ty ty' (tSort s) -> P Γ Conv ty ty' (tSort s) ->
        typing Σ (Γ ,, vass na ty) codom (tSort s2) ->
        cumulS (Γ ,, vass na ty) Conv t t' codom ->
        P (Γ ,, vass na ty) Conv t t' codom ->
        P Γ pb (tLambda na ty t) (tLambda na' ty' t') (tProd na ty codom)) ->

    (* 11. cumul_Prod *)
    (forall Γ pb na na' a a' b b' s1 s2,
        eq_binder_annot na na' ->
        lift_typing typing Σ Γ (j_vass_s na a s1) ->
        cumulS Γ Conv a a' (tSort s1) -> P Γ Conv a a' (tSort s1) ->
        cumulS (Γ ,, vass na a) pb b b' (tSort s2) ->
        P (Γ ,, vass na a) pb b b' (tSort s2) ->
        P Γ pb (tProd na a b) (tProd na' a' b')
               (tSort (Sort.sort_of_product s1 s2))) ->

    (* 12. cumul_LetIn *)
    (forall Γ pb na na' t t' ty ty' codom s s2 u u',
        eq_binder_annot na na' ->
        lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
        cumulS Γ Conv t t' ty -> P Γ Conv t t' ty ->
        cumulS Γ Conv ty ty' (tSort s) -> P Γ Conv ty ty' (tSort s) ->
        typing Σ (Γ ,, vdef na t ty) codom (tSort s2) ->
        cumulS (Γ ,, vdef na t ty) Conv u u' codom ->
        P (Γ ,, vdef na t ty) Conv u u' codom ->
        P Γ pb (tLetIn na t ty u) (tLetIn na' t' ty' u')
               (tLetIn na t ty codom)) ->

    (* 13. cumul_Case *)
    (forall Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
        let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps') ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
        cumul_predicate (cumulP Conv) (compare_universe Σ Conv) Γ p p' pty ps ->
        cumulS Γ Conv c c'
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        P Γ Conv c c'
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        cumul_branches (cumulP Conv) Γ p brs brs' typs ->
        P Γ pb (tCase ci p c brs) (tCase ci p' c' brs')
               (mkApps ptm (indices ++ [c]))) ->

    (* 14. cumul_Proj *)
    (forall Γ pb p c c' u mdecl idecl cdecl pdecl args s,
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        #|args| = ind_npars mdecl ->
        typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
          (tSort s) ->
        cumulS Γ Conv c c' (mkApps (tInd p.(proj_ind) u) args) ->
        P Γ Conv c c' (mkApps (tInd p.(proj_ind) u) args) ->
        P Γ pb (tProj p c) (tProj p c')
               (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])) ->

    (* 15. cumul_Fix *)
    (forall Γ pb mfix mfix' idx decl,
        nth_error mfix idx = Some decl ->
        wfl Γ ->
        fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
        All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
        All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
        All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
        All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
        wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
        cumul_mfixpoint (cumulP Conv) Γ mfix mfix' ->
        P Γ pb (tFix mfix idx) (tFix mfix' idx) decl.(dtype)) ->

    (* 16. cumul_CoFix *)
    (forall Γ pb mfix mfix' idx decl,
        nth_error mfix idx = Some decl ->
        wfl Γ ->
        cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
        All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
        All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
        All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
        All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
        wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
        cumul_mfixpoint (cumulP Conv) Γ mfix mfix' ->
        P Γ pb (tCoFix mfix idx) (tCoFix mfix' idx) decl.(dtype)) ->

    (* 17. cumul_beta *)
    (forall Γ pb na A t a B sB,
        lift_typing typing Σ Γ (j_vass na A) ->
        typing Σ (Γ ,, vass na A) t B ->
        typing Σ (Γ ,, vass na A) B (tSort sB) ->
        typing Σ Γ a A ->
        P Γ pb (tApp (tLambda na A t) a) (t {0 := a}) (B {0 := a})) ->

    (* 18. cumul_zeta *)
    (forall Γ pb na A t a B sB,
        lift_typing typing Σ Γ (j_vdef na a A) ->
        typing Σ (Γ ,, vdef na a A) t B ->
        typing Σ (Γ ,, vdef na a A) B (tSort sB) ->
        P Γ pb (tLetIn na a A t) (t {0 := a}) (B {0 := a})) ->

    (* 19. cumul_rel *)
    (forall Γ pb i body decl,
        wfl Γ ->
        nth_error Γ i = Some decl ->
        decl.(decl_body) = Some body ->
        P Γ pb (tRel i) (lift0 (S i) body) (lift0 (S i) decl.(decl_type))) ->

    (* 20. cumul_iota_rel *)
    (forall Γ pb ci mdecl idecl c u args p ps brs br indices,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        typing Σ Γ (mkApps (tConstruct ci.(ci_ind) c u) args)
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        is_relevant typing Σ Γ
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        nth_error brs c = Some br ->
        #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
        P Γ pb (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs)
               (iota_red ci.(ci_npar) p args br)
               (mkApps ptm
                  (indices ++ [mkApps (tConstruct ci.(ci_ind) c u) args]))) ->

    (* 21. cumul_iota_irrel *)
    (forall Γ pb ci mdecl idecl cdecl indices c p ps brs br s,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
        typing Σ Γ c
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        is_irrelevant typing Σ Γ
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
        nth_error brs 0 = Some br ->
        let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
        cumulS (Γ ,,, cbty.1) Conv
          (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
        P (Γ ,,, cbty.1) Conv
          (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
        let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
        let get_proj x := List.rev (make_projections ci_br x p.(pparams)
                            p.(puinst) p.(pcontext)
                            (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                            cbty.1 cbty.1) in
        P Γ pb (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
               (mkApps ptm (indices ++ [c]))) ->

    (* 22. cumul_fix *)
    (forall Γ pb mfix idx args narg fn arg Targ T,
        typing Σ Γ (mkApps (tFix mfix idx) args) T ->
        unfold_fix mfix idx = Some (narg, fn) ->
        is_constructor narg args = true ->
        nth_error args narg = Some arg ->
        typing Σ Γ arg Targ ->
        is_relevant typing Σ Γ Targ ->
        P Γ pb (mkApps (tFix mfix idx) args) (mkApps fn args) T) ->

    (* 23. cumul_cofix_case *)
    (forall Γ pb ip p mfix idx args narg fn brs T,
        typing Σ Γ (tCase ip p (mkApps (tCoFix mfix idx) args) brs) T ->
        unfold_cofix mfix idx = Some (narg, fn) ->
        P Γ pb (tCase ip p (mkApps (tCoFix mfix idx) args) brs)
               (tCase ip p (mkApps fn args) brs) T) ->

    (* 24. cumul_cofix_proj *)
    (forall Γ pb p mfix idx args narg fn T,
        typing Σ Γ (tProj p (mkApps (tCoFix mfix idx) args)) T ->
        unfold_cofix mfix idx = Some (narg, fn) ->
        P Γ pb (tProj p (mkApps (tCoFix mfix idx) args))
               (tProj p (mkApps fn args)) T) ->

    (* 25. cumul_delta *)
    (forall Γ pb c decl body (isdecl : declared_constant Σ c decl) u,
        typing Σ Γ (tConst c u) (decl.(cst_type)@[u]) ->
        decl.(cst_body) = Some body ->
        P Γ pb (tConst c u) (body@[u]) (decl.(cst_type)@[u])) ->

    (* 26. cumul_proj *)
    (forall Γ pb p args u arg T,
        typing Σ Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) T ->
        nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
        P Γ pb (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) arg T) ->

    (* 27. cumul_PI *)
    (forall Γ pb t u A,
        typing Σ Γ t A ->
        typing Σ Γ u A ->
        is_irrelevant typing Σ Γ A ->
        P Γ pb t u A) ->

    (* 28. cumul_η_fun *)
    (forall Γ pb na t u A B,
        lift_typing typing Σ Γ (j_vass na A) ->
        typing Σ Γ t (tProd na A B) ->
        typing Σ Γ u (tProd na A B) ->
        cumulS (Γ ,, vass na A) Conv
          (tApp (lift0 1 t) (tRel 0)) (tApp (lift0 1 u) (tRel 0)) B ->
        P (Γ ,, vass na A) Conv
          (tApp (lift0 1 t) (tRel 0)) (tApp (lift0 1 u) (tRel 0)) B ->
        P Γ pb t u (tProd na A B)) ->

    (* 29. cumul_η_record *)
    (forall Γ pb t u p mdecl idecl cdecl pdecl univ args,
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        let ind := p.(proj_ind) in
        typing Σ Γ t (mkApps (tInd ind univ) args) ->
        typing Σ Γ u (mkApps (tInd ind univ) args) ->
        let nargs := mdecl.(ind_npars) in
        let build_record := tConstruct ind 0 univ in
        let get_proj x i _ := tProj (mkProjection ind nargs i) x in
        cumulS Γ Conv
          (mkApps build_record (args ++ mapi (get_proj t) (idecl.(ind_projs))))
          (mkApps build_record (args ++ mapi (get_proj u) (idecl.(ind_projs))))
          (mkApps (tInd ind univ) args) ->
        P Γ Conv
          (mkApps build_record (args ++ mapi (get_proj t) (idecl.(ind_projs))))
          (mkApps build_record (args ++ mapi (get_proj u) (idecl.(ind_projs))))
          (mkApps (tInd ind univ) args) ->
        P Γ pb t u (mkApps (tInd ind univ) args)) ->

    forall Γ pb t u A (Xlast : cumulS Γ pb t u A), P Γ pb t u A.
  Proof.
    intros Xtrans Xsym Xrefl Xcumul Xind Xconstruct Xsort Xconst Xapp Xlambda
           Xprod Xletin Xcase Xproj Xfix Xcofix Xbeta Xzeta Xrel Xiotarel
           Xiotairrel Xunfoldfix Xcofixcase Xcofixproj Xdelta Xprojc XPI
           Xetafun Xetarecord.
    (* [fix aux 6] introduces the six leading binders itself, taking their
       names from the goal (cf. PCUICInduction.v:49, PCUICWcbvEval.v:451). *)
    fix aux 6.
    (* [fix] does not introduce the binders, so we do it explicitly. *)
    intros Γ pb t u A Xlast.
    move aux at top.
    destruct Xlast as
      [ t u v A Hctx Htu Huv                                    (*  1 Trans   *)
      | t u A Htu                                               (*  2 Sym     *)
      | t A Ht                                                  (*  3 Refl    *)
      | t u A B s Htu HB HAB                                    (*  4 Cumul   *)
      | ind ui ui' mdecl idecl
          Hwf Hdecl Hcons Hcons' Hui                            (*  5 Ind     *)
      | ind k ui ui' mdecl idecl cdecl
          Hwf Hdecl Hcons Hcons' Hui                            (*  6 Constr  *)
      | s s' Hwf Hws Hws' Hs                                    (*  7 Sort    *)
      | kn cbody ui ui' Hwf Hdecl Hcons Hcons' Hui              (*  8 Const   *)
      | t t' u u' na A B s HProd Ht Hu                          (*  9 App     *)
      | na na' ty ty' codom s s2 t t' Hna Hj Hty Hcod Ht        (* 10 Lambda  *)
      | na na' a a' b b' s1 s2 Hna Hj Ha Hb                     (* 11 Prod    *)
      | na na' t t' ty ty' codom s s2 u u' Hna Hj Ht Hty Hcod Hu (* 12 LetIn  *)
      | ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
          predctx ptm predctx' ptm'
          Hdecl Hret Hside Hbrty Hret' Hside' Hbrty' Hp Hc Hbrs
                                                                (* 13 Case    *)
      | pr c c' ui mdecl idecl cdecl pdecl args s
          Hdecl Hnpars Hs Hc                                    (* 14 Proj    *)
      | mfix mfix' idx d Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
          Hwff Hwff' Hmfix                                      (* 15 Fix     *)
      | mfix mfix' idx d Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
          Hwff Hwff' Hmfix                                      (* 16 CoFix   *)
      | na A t a B sB Hj Hbod HB Ha                             (* 17 beta    *)
      | na A t a B sB Hj Hbod HB                                (* 18 zeta    *)
      | n body d Hwf Hnth Hbody                                 (* 19 rel     *)
      | ci mdecl idecl n ui args p ps brs br indices
          predctx ptm Hdecl Ht Hrel Hret Hside Hbrty Hbr Hlen   (* 20 iota_rel*)
      | ci mdecl idecl cdecl indices c p ps brs br s
          predctx ptm Hdecl Helim Ht Hirr Hret Hside Hbrty Hcd Hbr cbty Hconv
          ci_br get_proj                                   (* 21 iota_irr*)
      | mfix idx args narg fn arg Targ T
          Ht Hufix Hctor Hnth Harg Hrel                         (* 22 fix     *)
      | ip p mfix idx args narg fn brs T Ht Hucofix             (* 23 cof_case*)
      | pr mfix idx args narg fn T Ht Hucofix                   (* 24 cof_proj*)
      | kn d body isdecl ui Ht Hbody                            (* 25 delta   *)
      | pr args ui arg T Ht Hnth                                (* 26 proj    *)
      | t u A Ht Hu Hirr                                        (* 27 PI      *)
      | na t u A B Hj Ht Hu Hrec                                (* 28 eta_fun *)
      | t u pr mdecl idecl cdecl pdecl univ args Hdecl
          ind Ht Hu nargs build_record get_proj Hrec            (* 29 eta_rec *)
      ].

    (*  1 *) - exact (Xtrans Γ pb t u v A Hctx
                        Htu (aux _ _ _ _ _ Htu) Huv (aux _ _ _ _ _ Huv)).
    (*  2 *) - exact (Xsym Γ pb t u A Htu (aux _ _ _ _ _ Htu)).
    (*  3 *) - exact (Xrefl Γ pb t A Ht).
    (*  4 *) - exact (Xcumul Γ pb t u A B s Htu (aux _ _ _ _ _ Htu) HB
                        HAB (aux _ _ _ _ _ HAB)).
    (*  5 *) - exact (Xind Γ pb ind ui ui' mdecl idecl
                        Hwf Hdecl Hcons Hcons' Hui).
    (*  6 *) - exact (Xconstruct Γ pb ind k ui ui' mdecl idecl cdecl
                        Hwf Hdecl Hcons Hcons' Hui).
    (*  7 *) - exact (Xsort Γ pb s s' Hwf Hws Hws' Hs).
    (*  8 *) - exact (Xconst Γ pb kn cbody ui ui' Hwf Hdecl Hcons Hcons' Hui).
    (*  9 *) - exact (Xapp Γ pb t t' u u' na A B s HProd
                        Ht (aux _ _ _ _ _ Ht) Hu (aux _ _ _ _ _ Hu)).
    (* 10 *) - exact (Xlambda Γ pb na na' ty ty' codom s s2 t t' Hna Hj
                        Hty (aux _ _ _ _ _ Hty) Hcod Ht (aux _ _ _ _ _ Ht)).
    (* 11 *) - exact (Xprod Γ pb na na' a a' b b' s1 s2 Hna Hj
                        Ha (aux _ _ _ _ _ Ha) Hb (aux _ _ _ _ _ Hb)).
    (* 12 *) - exact (Xletin Γ pb na na' t t' ty ty' codom s s2 u u' Hna Hj
                        Ht (aux _ _ _ _ _ Ht) Hty (aux _ _ _ _ _ Hty)
                        Hcod Hu (aux _ _ _ _ _ Hu)).
    (* 13 *) - refine (Xcase Γ pb ci p p' pty ps ps' c c' brs brs' typs indices
                         indices' mdecl idecl Hdecl Hret Hside Hbrty
                         Hret' Hside' Hbrty'
                         _ Hc (aux _ _ _ _ _ Hc) _).
               { (* cumul_predicate at the conjoined relation *)
                 clear -Hp aux.
                 unfold cumul_predicate in *.
                 destruct Hp as [Hparams [Huniv [Heqctx Hret]]].
                 refine (_ , (Huniv , (Heqctx , (Hret, aux _ _ _ _ _ Hret)))).
                 clear -Hparams aux.
                 revert Hparams.
                 set (l1 := p.(pparams)). set (l2 := p'.(pparams)).
                 clearbody l1 l2.
                 revert l1 l2 pty.
                 fix aux' 4. intros ? ? ? Hparams.
                 destruct Hparams as [|x y z l l' l'' r rs].
                 { exact All3_nil. }
                 { exact (All3_cons (r, aux _ _ _ _ _ r) (aux' _ _ _ rs)). } }
               { (* cumul_branches at the conjoined relation *)
                 clear -Hbrs aux.
                 unfold cumul_branches in *.
                 revert brs brs' typs Hbrs.
                 fix aux' 4. intros brs brs' typs Hbrs.
                 destruct Hbrs as [|x y z l l' l'' r rs].
                 { exact All3_nil. }
                 { refine (All3_cons _ (aux' _ _ _ rs)).
                   destruct r as [Heqctx Hbody].
                   exact (Heqctx , (Hbody , aux _ _ _ _ _ Hbody)). } }
    (* 14 *) - exact (Xproj Γ pb pr c c' ui mdecl idecl cdecl pdecl args s
                        Hdecl Hnpars Hs Hc (aux _ _ _ _ _ Hc)).
    (* 15 *) - refine (Xfix Γ pb mfix mfix' idx d Hnth Hwf Hg Hg'
                         Hty1 Hbod1 Hty2 Hbod2 Hwff Hwff' _).
               clear -Hmfix aux.
               unfold cumul_mfixpoint in *.
               set (Δ := fix_context mfix) in *. clearbody Δ.
               revert mfix mfix' Hmfix.
               fix aux' 3. intros mfix mfix' Hmfix.
               destruct Hmfix as [|x y l l' r rs].
               { exact All2_nil. }
               { refine (All2_cons _ (aux' _ _ rs)).
                 destruct r as [s [Hty [Hbody [Hrarg Hname]]]].
                 exact (existT _ s ((Hty , aux _ _ _ _ _ Hty) ,
                                    ((Hbody , aux _ _ _ _ _ Hbody) ,
                                     (Hrarg , Hname)))). }
    (* 16 *) - refine (Xcofix Γ pb mfix mfix' idx d Hnth Hwf Hg Hg'
                         Hty1 Hbod1 Hty2 Hbod2 Hwff Hwff' _).
               clear -Hmfix aux.
               unfold cumul_mfixpoint in *.
               set (Δ := fix_context mfix) in *. clearbody Δ.
               revert mfix mfix' Hmfix.
               fix aux' 3. intros mfix mfix' Hmfix.
               destruct Hmfix as [|x y l l' r rs].
               { exact All2_nil. }
               { refine (All2_cons _ (aux' _ _ rs)).
                 destruct r as [s [Hty [Hbody [Hrarg Hname]]]].
                 exact (existT _ s ((Hty , aux _ _ _ _ _ Hty) ,
                                    ((Hbody , aux _ _ _ _ _ Hbody) ,
                                     (Hrarg , Hname)))). }
    (* 17 *) - exact (Xbeta Γ pb na A t a B sB Hj Hbod HB Ha).
    (* 18 *) - exact (Xzeta Γ pb na A t a B sB Hj Hbod HB).
    (* 19 *) - exact (Xrel Γ pb n body d Hwf Hnth Hbody).
    (* 20 *) - exact (Xiotarel Γ pb ci mdecl idecl n ui args p ps brs br
                        indices Hdecl Ht Hrel Hret Hside Hbrty Hbr Hlen).
    (* 21 *) - exact (Xiotairrel Γ pb ci mdecl idecl cdecl indices c p ps brs
                        br s Hdecl Helim Ht Hirr Hret Hside Hbrty Hcd Hbr
                        Hconv (aux _ _ _ _ _ Hconv)).
    (* 22 *) - exact (Xunfoldfix Γ pb mfix idx args narg fn arg Targ T
                        Ht Hufix Hctor Hnth Harg Hrel).
    (* 23 *) - exact (Xcofixcase Γ pb ip p mfix idx args narg fn brs T
                        Ht Hucofix).
    (* 24 *) - exact (Xcofixproj Γ pb pr mfix idx args narg fn T Ht Hucofix).
    (* 25 *) - exact (Xdelta Γ pb kn d body isdecl ui Ht Hbody).
    (* 26 *) - exact (Xprojc Γ pb pr args ui arg T Ht Hnth).
    (* 27 *) - exact (XPI Γ pb t u A Ht Hu Hirr).
    (* 28 *) - exact (Xetafun Γ pb na t u A B Hj Ht Hu Hrec
                        (aux _ _ _ _ _ Hrec)).
    (* 29 *) - exact (Xetarecord Γ pb t u pr mdecl idecl cdecl pdecl univ args
                        Hdecl Ht Hu Hrec (aux _ _ _ _ _ Hrec)).
  Defined.

End CumulSpec0IndAll.

(* ========================================================================= *)
(* [convSpec0_ind_all] -- the Conv-specialised principle.                     *)
(*                                                                            *)
(* Worth having?  Marginally, but it is cheap: every recursive premise of      *)
(* every constructor is either at [Conv] or at the *same* [pb] as its          *)
(* conclusion (Trans pb/pb, Sym Conv, Ind/Construct Conv, App pb+Conv, Lambda  *)
(* Conv, Prod Conv+pb, LetIn Conv, Case Conv, Proj Conv, Fix/CoFix Conv,       *)
(* iota_irrel pb, eta_fun Conv, eta_record Conv), so a [Conv]-rooted           *)
(* derivation is at [Conv] throughout.  The gain over just using [cumulSpec0_ind_all]     *)
(* pb-ignoring motive is that the *side conditions* specialise too:            *)
(* [compare_sort Σ Conv], [compare_universe Σ Conv], ... instead of the       *)
(* [pb]-generic ones.  It is derived from the above by instantiating the motive *)
(*    fun Γ pb t u A => (pb = Conv -> P Γ t u A).                              *)
(* ========================================================================= *)

Section ConvSpec0IndAll.
  Context {cf : checker_flags}.
  Context (typing : forall (Σ : global_env_ext) (Γ : context),
              term -> term -> Type).
  Context (Σ : global_env_ext).
  Context (P : context -> term -> term -> term -> Type).

  Abbreviation convS Δ t u A := (@cumulSpec0 cf typing Σ Δ Conv t u A).
  Abbreviation convP :=
    (fun Δ t u A => ((@cumulSpec0 cf typing Σ Δ Conv t u A) × (P Δ t u A))%type).
  Abbreviation wfl Γ := (All_local_env (lift_typing1 (typing Σ)) Γ).

  Lemma convSpec0_ind_all :

    (* 1. cumul_Trans *)
    (forall Γ t u v A,
        is_closed_context Γ ->
        convS Γ t u A -> P Γ t u A ->
        convS Γ u v A -> P Γ u v A ->
        P Γ t v A) ->

    (* 2. cumul_Sym *)
    (forall Γ t u A,
        convS Γ t u A -> P Γ t u A ->
        P Γ u t A) ->

    (* 3. cumul_Refl *)
    (forall Γ t A,
        typing Σ Γ t A ->
        P Γ t t A) ->

    (* 4. cumul_Cumul *)
    (* The type conversion premise is at [Conv]. This compatibility
       induction principle passes it without an induction hypothesis. *)
    (forall Γ t u A B s,
        convS Γ t u A -> P Γ t u A ->
        typing Σ Γ B (tSort s) ->
        @cumulSpec0 cf typing Σ Γ Conv A B (tSort s) ->
        P Γ t u B) ->

    (* 5. cumul_Ind *)
    (forall Γ i u u' mdecl idecl,
        wfl Γ ->
        declared_inductive Σ i mdecl idecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        P Γ (tInd i u) (tInd i u') (idecl.(ind_type)@[u])) ->

    (* 6. cumul_Construct *)
    (forall Γ i k u u' mdecl idecl cdecl,
        wfl Γ ->
        declared_constructor Σ (i, k) mdecl idecl cdecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        P Γ (tConstruct i k u) (tConstruct i k u')
            (type_of_constructor mdecl cdecl (i, k) u)) ->

    (* 7. cumul_Sort *)
    (forall Γ s s',
        wfl Γ -> wf_sort Σ s -> wf_sort Σ s' ->
        compare_sort Σ Conv s s' ->
        P Γ (tSort s) (tSort s') (tSort (Sort.super s'))) ->

    (* 8. cumul_Const *)
    (forall Γ c decl u u',
        wfl Γ ->
        declared_constant Σ c decl ->
        consistent_instance_ext Σ decl.(cst_universes) u ->
        consistent_instance_ext Σ decl.(cst_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        P Γ (tConst c u) (tConst c u') (decl.(cst_type)@[u])) ->

    (* 9. cumul_App *)
    (forall Γ t t' u u' na A B s,
        typing Σ Γ (tProd na A B) (tSort s) ->
        convS Γ t t' (tProd na A B) -> P Γ t t' (tProd na A B) ->
        convS Γ u u' A -> P Γ u u' A ->
        P Γ (tApp t u) (tApp t' u') (B {0 := u})) ->

    (* 10. cumul_Lambda *)
    (forall Γ na na' ty ty' codom s s2 t t',
        eq_binder_annot na na' ->
        lift_typing typing Σ Γ (j_vass_s na ty s) ->
        convS Γ ty ty' (tSort s) -> P Γ ty ty' (tSort s) ->
        typing Σ (Γ ,, vass na ty) codom (tSort s2) ->
        convS (Γ ,, vass na ty) t t' codom ->
        P (Γ ,, vass na ty) t t' codom ->
        P Γ (tLambda na ty t) (tLambda na' ty' t') (tProd na ty codom)) ->

    (* 11. cumul_Prod *)
    (forall Γ na na' a a' b b' s1 s2,
        eq_binder_annot na na' ->
        lift_typing typing Σ Γ (j_vass_s na a s1) ->
        convS Γ a a' (tSort s1) -> P Γ a a' (tSort s1) ->
        convS (Γ ,, vass na a) b b' (tSort s2) ->
        P (Γ ,, vass na a) b b' (tSort s2) ->
        P Γ (tProd na a b) (tProd na' a' b')
               (tSort (Sort.sort_of_product s1 s2))) ->

    (* 12. cumul_LetIn *)
    (forall Γ na na' t t' ty ty' codom s s2 u u',
        eq_binder_annot na na' ->
        lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
        convS Γ t t' ty -> P Γ t t' ty ->
        convS Γ ty ty' (tSort s) -> P Γ ty ty' (tSort s) ->
        typing Σ (Γ ,, vdef na t ty) codom (tSort s2) ->
        convS (Γ ,, vdef na t ty) u u' codom ->
        P (Γ ,, vdef na t ty) u u' codom ->
        P Γ (tLetIn na t ty u) (tLetIn na' t' ty' u')
               (tLetIn na t ty codom)) ->

    (* 13. cumul_Case *)
    (forall Γ ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
        let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps') ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
        cumul_predicate convP (compare_universe Σ Conv) Γ p p' pty ps ->
        convS Γ c c'
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        P Γ c c'
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        cumul_branches convP Γ p brs brs' typs ->
        P Γ (tCase ci p c brs) (tCase ci p' c' brs')
               (mkApps ptm (indices ++ [c]))) ->

    (* 14. cumul_Proj *)
    (forall Γ p c c' u mdecl idecl cdecl pdecl args s,
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        #|args| = ind_npars mdecl ->
        typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
          (tSort s) ->
        convS Γ c c' (mkApps (tInd p.(proj_ind) u) args) ->
        P Γ c c' (mkApps (tInd p.(proj_ind) u) args) ->
        P Γ (tProj p c) (tProj p c')
               (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])) ->

    (* 15. cumul_Fix *)
    (forall Γ mfix mfix' idx decl,
        nth_error mfix idx = Some decl ->
        wfl Γ ->
        fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
        All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
        All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
        All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
        All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
        wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
        cumul_mfixpoint convP Γ mfix mfix' ->
        P Γ (tFix mfix idx) (tFix mfix' idx) decl.(dtype)) ->

    (* 16. cumul_CoFix *)
    (forall Γ mfix mfix' idx decl,
        nth_error mfix idx = Some decl ->
        wfl Γ ->
        cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
        All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
        All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
        All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
        All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
        wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
        cumul_mfixpoint convP Γ mfix mfix' ->
        P Γ (tCoFix mfix idx) (tCoFix mfix' idx) decl.(dtype)) ->

    (* 17. cumul_beta *)
    (forall Γ na A t a B sB,
        lift_typing typing Σ Γ (j_vass na A) ->
        typing Σ (Γ ,, vass na A) t B ->
        typing Σ (Γ ,, vass na A) B (tSort sB) ->
        typing Σ Γ a A ->
        P Γ (tApp (tLambda na A t) a) (t {0 := a}) (B {0 := a})) ->

    (* 18. cumul_zeta *)
    (forall Γ na A t a B sB,
        lift_typing typing Σ Γ (j_vdef na a A) ->
        typing Σ (Γ ,, vdef na a A) t B ->
        typing Σ (Γ ,, vdef na a A) B (tSort sB) ->
        P Γ (tLetIn na a A t) (t {0 := a}) (B {0 := a})) ->

    (* 19. cumul_rel *)
    (forall Γ i body decl,
        wfl Γ ->
        nth_error Γ i = Some decl ->
        decl.(decl_body) = Some body ->
        P Γ (tRel i) (lift0 (S i) body) (lift0 (S i) decl.(decl_type))) ->

    (* 20. cumul_iota_rel *)
    (forall Γ ci mdecl idecl c u args p ps brs br indices,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        typing Σ Γ (mkApps (tConstruct ci.(ci_ind) c u) args)
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        is_relevant typing Σ Γ
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        nth_error brs c = Some br ->
        #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
        P Γ (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs)
               (iota_red ci.(ci_npar) p args br)
               (mkApps ptm
                  (indices ++ [mkApps (tConstruct ci.(ci_ind) c u) args]))) ->

    (* 21. cumul_iota_irrel *)
    (forall Γ ci mdecl idecl cdecl indices c p ps brs br s,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
        typing Σ Γ c
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        is_irrelevant typing Σ Γ
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
        nth_error brs 0 = Some br ->
        let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
        convS (Γ ,,, cbty.1)
          (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
        P (Γ ,,, cbty.1)
          (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
        let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
        let get_proj x := List.rev (make_projections ci_br x p.(pparams)
                            p.(puinst) p.(pcontext)
                            (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                            cbty.1 cbty.1) in
        P Γ (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
               (mkApps ptm (indices ++ [c]))) ->

    (* 22. cumul_fix *)
    (forall Γ mfix idx args narg fn arg Targ T,
        typing Σ Γ (mkApps (tFix mfix idx) args) T ->
        unfold_fix mfix idx = Some (narg, fn) ->
        is_constructor narg args = true ->
        nth_error args narg = Some arg ->
        typing Σ Γ arg Targ ->
        is_relevant typing Σ Γ Targ ->
        P Γ (mkApps (tFix mfix idx) args) (mkApps fn args) T) ->

    (* 23. cumul_cofix_case *)
    (forall Γ ip p mfix idx args narg fn brs T,
        typing Σ Γ (tCase ip p (mkApps (tCoFix mfix idx) args) brs) T ->
        unfold_cofix mfix idx = Some (narg, fn) ->
        P Γ (tCase ip p (mkApps (tCoFix mfix idx) args) brs)
               (tCase ip p (mkApps fn args) brs) T) ->

    (* 24. cumul_cofix_proj *)
    (forall Γ p mfix idx args narg fn T,
        typing Σ Γ (tProj p (mkApps (tCoFix mfix idx) args)) T ->
        unfold_cofix mfix idx = Some (narg, fn) ->
        P Γ (tProj p (mkApps (tCoFix mfix idx) args))
               (tProj p (mkApps fn args)) T) ->

    (* 25. cumul_delta *)
    (forall Γ c decl body (isdecl : declared_constant Σ c decl) u,
        typing Σ Γ (tConst c u) (decl.(cst_type)@[u]) ->
        decl.(cst_body) = Some body ->
        P Γ (tConst c u) (body@[u]) (decl.(cst_type)@[u])) ->

    (* 26. cumul_proj *)
    (forall Γ p args u arg T,
        typing Σ Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) T ->
        nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
        P Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) arg T) ->

    (* 27. cumul_PI *)
    (forall Γ t u A,
        typing Σ Γ t A ->
        typing Σ Γ u A ->
        is_irrelevant typing Σ Γ A ->
        P Γ t u A) ->

    (* 28. cumul_η_fun *)
    (forall Γ na t u A B,
        lift_typing typing Σ Γ (j_vass na A) ->
        typing Σ Γ t (tProd na A B) ->
        typing Σ Γ u (tProd na A B) ->
        convS (Γ ,, vass na A)
          (tApp (lift0 1 t) (tRel 0)) (tApp (lift0 1 u) (tRel 0)) B ->
        P (Γ ,, vass na A)
          (tApp (lift0 1 t) (tRel 0)) (tApp (lift0 1 u) (tRel 0)) B ->
        P Γ t u (tProd na A B)) ->

    (* 29. cumul_η_record *)
    (forall Γ t u p mdecl idecl cdecl pdecl univ args,
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        let ind := p.(proj_ind) in
        typing Σ Γ t (mkApps (tInd ind univ) args) ->
        typing Σ Γ u (mkApps (tInd ind univ) args) ->
        let nargs := mdecl.(ind_npars) in
        let build_record := tConstruct ind 0 univ in
        let get_proj x i _ := tProj (mkProjection ind nargs i) x in
        convS Γ
          (mkApps build_record (args ++ mapi (get_proj t) (idecl.(ind_projs))))
          (mkApps build_record (args ++ mapi (get_proj u) (idecl.(ind_projs))))
          (mkApps (tInd ind univ) args) ->
        P Γ
          (mkApps build_record (args ++ mapi (get_proj t) (idecl.(ind_projs))))
          (mkApps build_record (args ++ mapi (get_proj u) (idecl.(ind_projs))))
          (mkApps (tInd ind univ) args) ->
        P Γ t u (mkApps (tInd ind univ) args)) ->


    forall Γ t u A (Xlast : convS Γ t u A), P Γ t u A.
  Proof.
    intros Xtrans Xsym Xrefl Xcumul Xind Xconstruct Xsort Xconst Xapp Xlambda
           Xprod Xletin Xcase Xproj Xfix Xcofix Xbeta Xzeta Xrel Xiotarel
           Xiotairrel Xunfoldfix Xcofixcase Xcofixproj Xdelta Xprojc XPI
           Xetafun Xetarecord.
    assert (aux : forall Γ pb t u A,
               @cumulSpec0 cf typing Σ Γ pb t u A -> pb = Conv -> P Γ t u A).
    { apply (cumulSpec0_ind_all typing Σ
               (fun Γ pb t u A => pb = Conv -> P Γ t u A)).
      - intros Γ pb t u v A Hctx Htu IHtu Huv IHuv e; subst pb.
        exact (Xtrans Γ t u v A Hctx Htu (IHtu eq_refl) Huv (IHuv eq_refl)).
      - intros Γ pb t u A Htu IHtu e; subst pb.
        exact (Xsym Γ t u A Htu (IHtu eq_refl)).
      - intros Γ pb t A Ht e; subst pb. exact (Xrefl Γ t A Ht).
      - intros Γ pb t u A B s Htu IHtu HB HAB _ e; subst pb.
        (* This compatibility principle only asks for the derivation [HAB]. *)
        exact (Xcumul Γ t u A B s Htu (IHtu eq_refl) HB HAB).
      - intros Γ pb i u u' mdecl idecl
               Hwf Hdecl Hcons Hcons' Hui e; subst pb.
        exact (Xind Γ i u u' mdecl idecl Hwf Hdecl Hcons Hcons' Hui).
      - intros Γ pb i k u u' mdecl idecl cdecl
               Hwf Hdecl Hcons Hcons' Hui e; subst pb.
        exact (Xconstruct Γ i k u u' mdecl idecl cdecl
                 Hwf Hdecl Hcons Hcons' Hui).
      - intros Γ pb s s' Hwf Hws Hws' Hs e; subst pb.
        exact (Xsort Γ s s' Hwf Hws Hws' Hs).
      - intros Γ pb c decl u u' Hwf Hdecl Hcons Hcons' Hui e; subst pb.
        exact (Xconst Γ c decl u u' Hwf Hdecl Hcons Hcons' Hui).
      - intros Γ pb t t' u u' na A B s HProd Ht IHt Hu IHu e; subst pb.
        exact (Xapp Γ t t' u u' na A B s HProd
                 Ht (IHt eq_refl) Hu (IHu eq_refl)).
      - intros Γ pb na na' ty ty' codom s s2 t t' Hna Hj Hty IHty Hcod Ht IHt e;
          subst pb.
        exact (Xlambda Γ na na' ty ty' codom s s2 t t' Hna Hj
                 Hty (IHty eq_refl) Hcod Ht (IHt eq_refl)).
      - intros Γ pb na na' a a' b b' s1 s2 Hna Hj Ha IHa Hb IHb e; subst pb.
        exact (Xprod Γ na na' a a' b b' s1 s2 Hna Hj
                 Ha (IHa eq_refl) Hb (IHb eq_refl)).
      - intros Γ pb na na' t t' ty ty' codom s s2 u u' Hna Hj
               Ht IHt Hty IHty Hcod Hu IHu e.
        subst pb.
        exact (Xletin Γ na na' t t' ty ty' codom s s2 u u' Hna Hj
                 Ht (IHt eq_refl) Hty (IHty eq_refl) Hcod Hu (IHu eq_refl)).
      - intros Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
               predctx ptm predctx' ptm'
               Hdecl Hret Hside Hbrty Hret' Hside' Hbrty'
               Hp Hc IHc Hbrs e; subst pb.
        refine (Xcase Γ ci p p' pty ps ps' c c' brs brs' typs indices indices'
                  mdecl idecl Hdecl Hret Hside Hbrty Hret' Hside' Hbrty'
                  _ Hc (IHc eq_refl) _).
        { refine (cumul_predicate_impl Hp _).
          intros Δ x y B [h ih]. exact (h, ih eq_refl). }
        { refine (cumul_branches_impl Hbrs _).
          intros Δ x y B [h ih]. exact (h, ih eq_refl). }
      - intros Γ pb p c c' u mdecl idecl cdecl pdecl args s
               Hdecl Hnpars Hs Hc IHc e; subst pb.
        exact (Xproj Γ p c c' u mdecl idecl cdecl pdecl args s
                 Hdecl Hnpars Hs Hc (IHc eq_refl)).
      - intros Γ pb mfix mfix' idx decl Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
               Hwff Hwff' Hmfix e; subst pb.
        refine (Xfix Γ mfix mfix' idx decl Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
                  Hwff Hwff' _).
        refine (cumul_mfixpoint_impl Hmfix _).
        intros Δ x y B [h ih]. exact (h, ih eq_refl).
      - intros Γ pb mfix mfix' idx decl Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
               Hwff Hwff' Hmfix e; subst pb.
        refine (Xcofix Γ mfix mfix' idx decl Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2
                  Hbod2 Hwff Hwff' _).
        refine (cumul_mfixpoint_impl Hmfix _).
        intros Δ x y B [h ih]. exact (h, ih eq_refl).
      - intros Γ pb na A t a B sB Hj Hbod HB Ha e; subst pb.
        exact (Xbeta Γ na A t a B sB Hj Hbod HB Ha).
      - intros Γ pb na A t a B sB Hj Hbod HB e; subst pb.
        exact (Xzeta Γ na A t a B sB Hj Hbod HB).
      - intros Γ pb i body decl Hwf Hnth Hbody e; subst pb.
        exact (Xrel Γ i body decl Hwf Hnth Hbody).
      - intros Γ pb ci mdecl idecl c u args p ps brs br indices predctx ptm
               Hdecl Ht Hrel Hret Hside Hbrty Hbr Hlen e; subst pb.
        exact (Xiotarel Γ ci mdecl idecl c u args p ps brs br indices
                 Hdecl Ht Hrel Hret Hside Hbrty Hbr Hlen).
      - intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm
               Hdecl Helim Ht Hirr Hret Hside Hbrty Hcd Hbr cbty Hconv IHconv
               ci_br get_proj e.
        subst pb.
        exact (Xiotairrel Γ ci mdecl idecl cdecl indices c p ps brs br s
                 Hdecl Helim Ht Hirr Hret Hside Hbrty Hcd Hbr Hconv
                 (IHconv eq_refl)).
      - intros Γ pb mfix idx args narg fn arg Targ T
               Ht Hufix Hctor Hnth Harg Hrel e; subst pb.
        exact (Xunfoldfix Γ mfix idx args narg fn arg Targ T
                 Ht Hufix Hctor Hnth Harg Hrel).
      - intros Γ pb ip p mfix idx args narg fn brs T Ht Hucofix e; subst pb.
        exact (Xcofixcase Γ ip p mfix idx args narg fn brs T Ht Hucofix).
      - intros Γ pb p mfix idx args narg fn T Ht Hucofix e; subst pb.
        exact (Xcofixproj Γ p mfix idx args narg fn T Ht Hucofix).
      - intros Γ pb c decl body isdecl u Ht Hbody e; subst pb.
        exact (Xdelta Γ c decl body isdecl u Ht Hbody).
      - intros Γ pb p args u arg T Ht Hnth e; subst pb.
        exact (Xprojc Γ p args u arg T Ht Hnth).
      - intros Γ pb t u A Ht Hu Hirr e; subst pb.
        exact (XPI Γ t u A Ht Hu Hirr).
      - intros Γ pb na t u A B Hj Ht Hu Hrec IHrec e; subst pb.
        exact (Xetafun Γ na t u A B Hj Ht Hu Hrec (IHrec eq_refl)).
      - intros Γ pb t u p mdecl idecl cdecl pdecl univ args Hdecl ind Ht Hu
               nargs build_record get_proj Hrec IHrec e; subst pb.
        exact (Xetarecord Γ t u p mdecl idecl cdecl pdecl univ args Hdecl Ht Hu
                 Hrec (IHrec eq_refl)). }
    intros Γ t u A H. exact (aux Γ Conv t u A H eq_refl).
  Defined.

End ConvSpec0IndAll.

(* ========================================================================= *)
(* [cumulSpec0_rect] -- FULLY DEPENDENT motive.                               *)
(*                                                                            *)
(*   P : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Type             *)
(*                                                                            *)
(*  Trick that keeps this manageable: the motive is applied to the constructor *)
(*  application, which determines all five of [Γ pb t u A], so every           *)
(*  conclusion is written [P _ _ _ _ _ (<ctor> ...)].  No index expression is  *)
(*  ever repeated, and that repetition is what makes such a principle rot.     *)
(*                                                                            *)
(*  RECOMMENDATION: use [cumulSpec0_ind_all] unless you genuinely need to      *)
(*  compute over the derivation.  It costs you [All3_dep] /                    *)
(*  [cumul_predicate_dep] / [cumul_branches_dep] / [cumul_mfixpoint_dep] in    *)
(*  every statement, and projections ([.1], [.π1]) instead of pattern          *)
(*  matching in the nested premises.  For "cumulSpec0 ... -> X" goals -- what  *)
(*  this development wants -- the non-dependent motive above is enough.        *)
(* ========================================================================= *)

Section CumulSpec0Rect.
  Context {cf : checker_flags}.
  Context (typing : forall (Σ : global_env_ext) (Γ : context),
              term -> term -> Type).
  Context (Σ : global_env_ext).
  Context (P : forall Γ pb t u A, @cumulSpec0 cf typing Σ Γ pb t u A -> Type).

  Abbreviation cumulS Δ pb t u A := (@cumulSpec0 cf typing Σ Δ pb t u A).
  Abbreviation wfl Γ := (All_local_env (lift_typing1 (typing Σ)) Γ).
  (* the motive at [Conv], packaged for the [_dep] combinators *)
  Abbreviation PConv :=
    (fun Δ t u A (H : @cumulSpec0 cf typing Σ Δ Conv t u A) =>
       P Δ Conv t u A H).

  Lemma cumulSpec0_rect :

    (* 1. cumul_Trans *)
    (forall Γ pb t u v A (Hctx : is_closed_context Γ)
            (Htu : cumulS Γ pb t u A) (Huv : cumulS Γ pb u v A),
        P _ _ _ _ _ Htu -> P _ _ _ _ _ Huv ->
        P _ _ _ _ _ (@cumul_Trans cf typing Σ Γ pb t u v A Hctx Htu Huv)) ->

    (* 2. cumul_Sym *)
    (forall Γ pb t u A (Htu : cumulS Γ Conv t u A),
        P _ _ _ _ _ Htu ->
        P _ _ _ _ _ (@cumul_Sym cf typing Σ Γ pb t u A Htu)) ->

    (* 3. cumul_Refl *)
    (forall Γ pb t A (Ht : typing Σ Γ t A),
        P _ _ _ _ _ (@cumul_Refl cf typing Σ Γ pb t A Ht)) ->

    (* 4. cumul_Cumul *)
    (forall Γ pb t u A B s
            (Htu : cumulS Γ pb t u A)
            (HB : typing Σ Γ B (tSort s))
            (HAB : cumulS Γ Conv A B (tSort s)),
        P _ _ _ _ _ Htu -> P _ _ _ _ _ HAB ->
        P _ _ _ _ _ (@cumul_Cumul cf typing Σ Γ pb t u A B s Htu HB HAB)) ->

    (* 5. cumul_Ind *)
    (forall Γ pb i u u' mdecl idecl
            (Hwf : wfl Γ)
            (Hdecl : declared_inductive Σ i mdecl idecl)
            (Hcons : consistent_instance_ext Σ mdecl.(ind_universes) u)
            (Hcons' : consistent_instance_ext Σ mdecl.(ind_universes) u')
            (Hui : cmp_universe_instance (compare_universe Σ Conv) u u'),
        P _ _ _ _ _ (@cumul_Ind cf typing Σ Γ pb i u u'
                       mdecl idecl Hwf Hdecl Hcons Hcons' Hui)) ->

    (* 6. cumul_Construct *)
    (forall Γ pb i k u u' mdecl idecl cdecl
            (Hwf : wfl Γ)
            (Hdecl : declared_constructor Σ (i, k) mdecl idecl cdecl)
            (Hcons : consistent_instance_ext Σ mdecl.(ind_universes) u)
            (Hcons' : consistent_instance_ext Σ mdecl.(ind_universes) u')
            (Hui : cmp_universe_instance (compare_universe Σ Conv) u u'),
        P _ _ _ _ _ (@cumul_Construct cf typing Σ Γ pb i k u u'
                       mdecl idecl cdecl
                       Hwf Hdecl Hcons Hcons' Hui)) ->

    (* 7. cumul_Sort *)
    (forall Γ pb s s' (Hwf : wfl Γ)
            (Hws : wf_sort Σ s) (Hws' : wf_sort Σ s')
            (Hs : compare_sort Σ Conv s s'),
        P _ _ _ _ _ (@cumul_Sort cf typing Σ Γ pb s s' Hwf Hws Hws' Hs)) ->

    (* 8. cumul_Const *)
    (forall Γ pb c decl u u' (Hwf : wfl Γ)
            (Hdecl : declared_constant Σ c decl)
            (Hcons : consistent_instance_ext Σ decl.(cst_universes) u)
            (Hcons' : consistent_instance_ext Σ decl.(cst_universes) u')
            (Hui : cmp_universe_instance (compare_universe Σ Conv) u u'),
        P _ _ _ _ _ (@cumul_Const cf typing Σ Γ pb c decl u u'
                       Hwf Hdecl Hcons Hcons' Hui)) ->

    (* 9. cumul_App *)
    (forall Γ pb t t' u u' na A B s
            (HProd : typing Σ Γ (tProd na A B) (tSort s))
            (Ht : cumulS Γ pb t t' (tProd na A B))
            (Hu : cumulS Γ Conv u u' A),
        P _ _ _ _ _ Ht -> P _ _ _ _ _ Hu ->
        P _ _ _ _ _ (@cumul_App cf typing Σ Γ pb t t' u u' na A B s
                       HProd Ht Hu)) ->

    (* 10. cumul_Lambda *)
    (forall Γ pb na na' ty ty' codom s s2 t t'
            (Hna : eq_binder_annot na na')
            (Hj : lift_typing typing Σ Γ (j_vass_s na ty s))
            (Hty : cumulS Γ Conv ty ty' (tSort s))
            (Hcod : typing Σ (Γ ,, vass na ty) codom (tSort s2))
            (Ht : cumulS (Γ ,, vass na ty) Conv t t' codom),
        P _ _ _ _ _ Hty -> P _ _ _ _ _ Ht ->
        P _ _ _ _ _ (@cumul_Lambda cf typing Σ Γ pb na na' ty ty' codom s s2 t t'
                       Hna Hj Hty Hcod Ht)) ->

    (* 11. cumul_Prod *)
    (forall Γ pb na na' a a' b b' s1 s2
            (Hna : eq_binder_annot na na')
            (Hj : lift_typing typing Σ Γ (j_vass_s na a s1))
            (Ha : cumulS Γ Conv a a' (tSort s1))
            (Hb : cumulS (Γ ,, vass na a) pb b b' (tSort s2)),
        P _ _ _ _ _ Ha -> P _ _ _ _ _ Hb ->
        P _ _ _ _ _ (@cumul_Prod cf typing Σ Γ pb na na' a a' b b' s1 s2
                       Hna Hj Ha Hb)) ->

    (* 12. cumul_LetIn *)
    (forall Γ pb na na' t t' ty ty' codom s s2 u u'
            (Hna : eq_binder_annot na na')
            (Hj : lift_typing typing Σ Γ
                    (Judge (Some t) ty (Some s) (Some na.(binder_relevance))))
            (Ht : cumulS Γ Conv t t' ty)
            (Hty : cumulS Γ Conv ty ty' (tSort s))
            (Hcod : typing Σ (Γ ,, vdef na t ty) codom (tSort s2))
            (Hu : cumulS (Γ ,, vdef na t ty) Conv u u' codom),
        P _ _ _ _ _ Ht -> P _ _ _ _ _ Hty -> P _ _ _ _ _ Hu ->
        P _ _ _ _ _ (@cumul_LetIn cf typing Σ Γ pb na na' t t' ty ty' codom s s2
                       u u' Hna Hj Ht Hty Hcod Hu)) ->

    (* 13. cumul_Case *)
    (forall Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
        let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
        forall
          (Hdecl : declared_inductive Σ ci.(ci_ind) mdecl idecl)
          (Hret : typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps))
          (Hside : case_side_conditions
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl indices predctx)
          (Hbrty : case_branch_typing
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl ptm brs)
          (Hret' : typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps'))
          (Hside' : case_side_conditions
                      (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                      typing Σ Γ ci p' ps' mdecl idecl indices' predctx')
          (Hbrty' : case_branch_typing
                      (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                      typing Σ Γ ci p' ps' mdecl idecl ptm' brs')
          (Hp : cumul_predicate (fun Δ t u A => cumulS Δ Conv t u A)
                  (compare_universe Σ Conv) Γ p p' pty ps)
          (Hc : cumulS Γ Conv c c'
                  (mkApps (tInd ci.(ci_ind) p.(puinst))
                     (p.(pparams) ++ indices)))
          (Hbrs : cumul_branches (fun Δ t u A => cumulS Δ Conv t u A)
                    Γ p brs brs' typs),
        cumul_predicate_dep Hp PConv (fun _ _ _ => True) ->
        P _ _ _ _ _ Hc ->
        cumul_branches_dep Hbrs PConv ->
        P _ _ _ _ _ (@cumul_Case cf typing Σ Γ pb ci p p' pty ps ps' c c'
                       brs brs' typs indices indices' mdecl idecl
                       Hdecl Hret Hside Hbrty Hret' Hside' Hbrty'
                       Hp Hc Hbrs)) ->

    (* 14. cumul_Proj *)
    (forall Γ pb p c c' u mdecl idecl cdecl pdecl args s
            (Hdecl : declared_projection Σ p mdecl idecl cdecl pdecl)
            (Hnpars : #|args| = ind_npars mdecl)
            (Hs : typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
                    (tSort s))
            (Hc : cumulS Γ Conv c c' (mkApps (tInd p.(proj_ind) u) args)),
        P _ _ _ _ _ Hc ->
        P _ _ _ _ _ (@cumul_Proj cf typing Σ Γ pb p c c' u mdecl idecl cdecl
                       pdecl args s Hdecl Hnpars Hs Hc)) ->

    (* 15. cumul_Fix *)
    (forall Γ pb mfix mfix' idx decl
            (Hnth : nth_error mfix idx = Some decl)
            (Hwf : wfl Γ)
            (Hg : fix_guard Σ Γ mfix) (Hg' : fix_guard Σ Γ mfix')
            (Hty1 : All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix)
            (Hbod1 : All (on_def_body (lift_typing1 (typing Σ))
                            (fix_context mfix) Γ) mfix)
            (Hty2 : All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix')
            (Hbod2 : All (on_def_body (lift_typing1 (typing Σ))
                            (fix_context mfix') Γ) mfix')
            (Hwff : wf_fixpoint Σ mfix) (Hwff' : wf_fixpoint Σ mfix')
            (Hmfix : cumul_mfixpoint (fun Δ t u A => cumulS Δ Conv t u A)
                       Γ mfix mfix'),
        cumul_mfixpoint_dep Hmfix PConv ->
        P _ _ _ _ _ (@cumul_Fix cf typing Σ Γ pb mfix mfix' idx decl
                       Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2 Hwff Hwff'
                       Hmfix)) ->

    (* 16. cumul_CoFix *)
    (forall Γ pb mfix mfix' idx decl
            (Hnth : nth_error mfix idx = Some decl)
            (Hwf : wfl Γ)
            (Hg : cofix_guard Σ Γ mfix) (Hg' : cofix_guard Σ Γ mfix')
            (Hty1 : All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix)
            (Hbod1 : All (on_def_body (lift_typing1 (typing Σ))
                            (fix_context mfix) Γ) mfix)
            (Hty2 : All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix')
            (Hbod2 : All (on_def_body (lift_typing1 (typing Σ))
                            (fix_context mfix') Γ) mfix')
            (Hwff : wf_cofixpoint Σ mfix) (Hwff' : wf_cofixpoint Σ mfix')
            (Hmfix : cumul_mfixpoint (fun Δ t u A => cumulS Δ Conv t u A)
                       Γ mfix mfix'),
        cumul_mfixpoint_dep Hmfix PConv ->
        P _ _ _ _ _ (@cumul_CoFix cf typing Σ Γ pb mfix mfix' idx decl
                       Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2 Hwff Hwff'
                       Hmfix)) ->

    (* 17. cumul_beta *)
    (forall Γ pb na A t a B sB
            (Hj : lift_typing typing Σ Γ (j_vass na A))
            (Hbod : typing Σ (Γ ,, vass na A) t B)
            (HB : typing Σ (Γ ,, vass na A) B (tSort sB))
            (Ha : typing Σ Γ a A),
        P _ _ _ _ _ (@cumul_beta cf typing Σ Γ pb na A t a B sB Hj Hbod HB Ha)) ->

    (* 18. cumul_zeta *)
    (forall Γ pb na A t a B sB
            (Hj : lift_typing typing Σ Γ (j_vdef na a A))
            (Hbod : typing Σ (Γ ,, vdef na a A) t B)
            (HB : typing Σ (Γ ,, vdef na a A) B (tSort sB)),
        P _ _ _ _ _ (@cumul_zeta cf typing Σ Γ pb na A t a B sB Hj Hbod HB)) ->

    (* 19. cumul_rel *)
    (forall Γ pb i body decl (Hwf : wfl Γ)
            (Hnth : nth_error Γ i = Some decl)
            (Hbody : decl.(decl_body) = Some body),
        P _ _ _ _ _ (@cumul_rel cf typing Σ Γ pb i body decl
                       Hwf Hnth Hbody)) ->

    (* 20. cumul_iota_rel *)
    (forall Γ pb ci mdecl idecl c u args p ps brs br indices,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        forall
          (Hdecl : declared_inductive Σ ci.(ci_ind) mdecl idecl)
          (Ht : typing Σ Γ (mkApps (tConstruct ci.(ci_ind) c u) args)
                  (mkApps (tInd ci.(ci_ind) p.(puinst))
                     (p.(pparams) ++ indices)))
          (Hrel : is_relevant typing Σ Γ
                    (mkApps (tInd ci.(ci_ind) p.(puinst))
                       (p.(pparams) ++ indices)))
          (Hret : typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps))
          (Hside : case_side_conditions
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl indices predctx)
          (Hbrty : case_branch_typing
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl ptm brs)
          (Hbr : nth_error brs c = Some br)
          (Hlen : #|args| =
                    (ci.(ci_npar) + context_assumptions br.(bcontext))%nat),
        P _ _ _ _ _ (@cumul_iota_rel cf typing Σ Γ pb ci mdecl idecl c u args
                       p ps brs br indices Hdecl Ht Hrel Hret Hside Hbrty
                       Hbr Hlen)) ->

    (* 21. cumul_iota_irrel *)
    (forall Γ pb ci mdecl idecl cdecl indices c p ps brs br s,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        forall
          (Hdecl : declared_inductive Σ ci.(ci_ind) mdecl idecl)
          (Helim : forall s', is_allowed_elimination idecl.(ind_kelim) s')
          (Ht : typing Σ Γ c
                  (mkApps (tInd ci.(ci_ind) p.(puinst))
                     (p.(pparams) ++ indices)))
          (Hirr : is_irrelevant typing Σ Γ
                    (mkApps (tInd ci.(ci_ind) p.(puinst))
                       (p.(pparams) ++ indices)))
          (Hret : typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps))
          (Hside : case_side_conditions
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl indices predctx)
          (Hbrty : case_branch_typing
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl ptm brs)
          (Hcd : nth_error (idecl.(ind_ctors)) 0 = Some cdecl)
          (Hbr : nth_error brs 0 = Some br),
        let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
        forall
          (Hconv : cumulS (Γ ,,, cbty.1) Conv
                     (lift0 #|cbty.1| (mkApps ptm (indices ++ [c])))
                     cbty.2 (tSort s)),
        P _ _ _ _ _ Hconv ->
        P _ _ _ _ _ (@cumul_iota_irrel cf typing Σ Γ pb ci mdecl idecl cdecl
                       indices c p ps brs br s Hdecl Helim Ht Hirr Hret Hside Hbrty
                       Hcd Hbr Hconv)) ->

    (* 22. cumul_fix *)
    (forall Γ pb mfix idx args narg fn arg Targ T
            (Ht : typing Σ Γ (mkApps (tFix mfix idx) args) T)
            (Hufix : unfold_fix mfix idx = Some (narg, fn))
            (Hctor : is_constructor narg args = true)
            (Hnth : nth_error args narg = Some arg)
            (Harg : typing Σ Γ arg Targ)
            (Hrel : is_relevant typing Σ Γ Targ),
        P _ _ _ _ _ (@cumul_fix cf typing Σ Γ pb mfix idx args narg fn arg Targ T
                       Ht Hufix Hctor Hnth Harg Hrel)) ->

    (* 23. cumul_cofix_case *)
    (forall Γ pb ip p mfix idx args narg fn brs T
            (Ht : typing Σ Γ
                    (tCase ip p (mkApps (tCoFix mfix idx) args) brs) T)
            (Hucofix : unfold_cofix mfix idx = Some (narg, fn)),
        P _ _ _ _ _ (@cumul_cofix_case cf typing Σ Γ pb ip p mfix idx args
                       narg fn brs T Ht Hucofix)) ->

    (* 24. cumul_cofix_proj *)
    (forall Γ pb p mfix idx args narg fn T
            (Ht : typing Σ Γ (tProj p (mkApps (tCoFix mfix idx) args)) T)
            (Hucofix : unfold_cofix mfix idx = Some (narg, fn)),
        P _ _ _ _ _ (@cumul_cofix_proj cf typing Σ Γ pb p mfix idx args
                       narg fn T Ht Hucofix)) ->

    (* 25. cumul_delta *)
    (forall Γ pb c decl body (isdecl : declared_constant Σ c decl) u
            (Ht : typing Σ Γ (tConst c u) (decl.(cst_type)@[u]))
            (Hbody : decl.(cst_body) = Some body),
        P _ _ _ _ _ (@cumul_delta cf typing Σ Γ pb c decl body isdecl u
                       Ht Hbody)) ->

    (* 26. cumul_proj *)
    (forall Γ pb p args u arg T
            (Ht : typing Σ Γ
                    (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) T)
            (Hnth : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg),
        P _ _ _ _ _ (@cumul_proj cf typing Σ Γ pb p args u arg T Ht Hnth)) ->

    (* 27. cumul_PI *)
    (forall Γ pb t u A (Ht : typing Σ Γ t A) (Hu : typing Σ Γ u A)
            (Hirr : is_irrelevant typing Σ Γ A),
        P _ _ _ _ _ (@cumul_PI cf typing Σ Γ pb t u A Ht Hu Hirr)) ->

    (* 28. cumul_η_fun *)
    (forall Γ pb na t u A B
            (Hj : lift_typing typing Σ Γ (j_vass na A))
            (Ht : typing Σ Γ t (tProd na A B))
            (Hu : typing Σ Γ u (tProd na A B))
            (Hrec : cumulS (Γ ,, vass na A) Conv
                      (tApp (lift0 1 t) (tRel 0))
                      (tApp (lift0 1 u) (tRel 0)) B),
        P _ _ _ _ _ Hrec ->
        P _ _ _ _ _ (@cumul_η_fun cf typing Σ Γ pb na t u A B
                       Hj Ht Hu Hrec)) ->

    (* 29. cumul_η_record *)
    (forall Γ pb t u p mdecl idecl cdecl pdecl univ args
            (Hdecl : declared_projection Σ p mdecl idecl cdecl pdecl),
        let ind := p.(proj_ind) in
        forall (Ht : typing Σ Γ t (mkApps (tInd ind univ) args))
               (Hu : typing Σ Γ u (mkApps (tInd ind univ) args)),
        let nargs := mdecl.(ind_npars) in
        let build_record := tConstruct ind 0 univ in
        let get_proj x i _ := tProj (mkProjection ind nargs i) x in
        forall
          (Hrec : cumulS Γ Conv
                    (mkApps build_record
                       (args ++ mapi (get_proj t) (idecl.(ind_projs))))
                    (mkApps build_record
                       (args ++ mapi (get_proj u) (idecl.(ind_projs))))
                    (mkApps (tInd ind univ) args)),
        P _ _ _ _ _ Hrec ->
        P _ _ _ _ _ (@cumul_η_record cf typing Σ Γ pb t u p mdecl idecl cdecl
                       pdecl univ args Hdecl Ht Hu Hrec)) ->

    forall Γ pb t u A (Xlast : cumulS Γ pb t u A), P Γ pb t u A Xlast.
  Proof.
    intros Xtrans Xsym Xrefl Xcumul Xind Xconstruct Xsort Xconst Xapp Xlambda
           Xprod Xletin Xcase Xproj Xfix Xcofix Xbeta Xzeta Xrel Xiotarel
           Xiotairrel Xunfoldfix Xcofixcase Xcofixproj Xdelta Xprojc XPI
           Xetafun Xetarecord.
    fix aux 6.
    intros Γ pb t u A Xlast.
    move aux at top.
    destruct Xlast as
      [ t u v A Hctx Htu Huv
      | t u A Htu
      | t A Ht
      | t u A B s Htu HB HAB
      | ind ui ui' mdecl idecl
          Hwf Hdecl Hcons Hcons' Hui
      | ind k ui ui' mdecl idecl cdecl
          Hwf Hdecl Hcons Hcons' Hui
      | s s' Hwf Hws Hws' Hs
      | kn cbody ui ui' Hwf Hdecl Hcons Hcons' Hui
      | t t' u u' na A B s HProd Ht Hu
      | na na' ty ty' codom s s2 t t' Hna Hj Hty Hcod Ht
      | na na' a a' b b' s1 s2 Hna Hj Ha Hb
      | na na' t t' ty ty' codom s s2 u u' Hna Hj Ht Hty Hcod Hu
      | ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
          predctx ptm predctx' ptm'
          Hdecl Hret Hside Hbrty Hret' Hside' Hbrty' Hp Hc Hbrs
      | pr c c' ui mdecl idecl cdecl pdecl args s Hdecl Hnpars Hs Hc
      | mfix mfix' idx d Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
          Hwff Hwff' Hmfix
      | mfix mfix' idx d Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
          Hwff Hwff' Hmfix
      | na A t a B sB Hj Hbod HB Ha
      | na A t a B sB Hj Hbod HB
      | n body d Hwf Hnth Hbody
      | ci mdecl idecl n ui args p ps brs br indices
          predctx ptm Hdecl Ht Hrel Hret Hside Hbrty Hbr Hlen
      | ci mdecl idecl cdecl indices c p ps brs br s
          predctx ptm Hdecl Helim Ht Hirr Hret Hside Hbrty Hcd Hbr cbty Hconv
          ci_br get_proj
      | mfix idx args narg fn arg Targ T Ht Hufix Hctor Hnth Harg Hrel
      | ip p mfix idx args narg fn brs T Ht Hucofix
      | pr mfix idx args narg fn T Ht Hucofix
      | kn d body isdecl ui Ht Hbody
      | pr args ui arg T Ht Hnth
      | t u A Ht Hu Hirr
      | na t u A B Hj Ht Hu Hrec
      | t u pr mdecl idecl cdecl pdecl univ args Hdecl
          ind Ht Hu nargs build_record get_proj Hrec
      ].

    (*  1 *) - exact (Xtrans Γ pb t u v A Hctx Htu Huv
                        (aux _ _ _ _ _ Htu) (aux _ _ _ _ _ Huv)).
    (*  2 *) - exact (Xsym Γ pb t u A Htu (aux _ _ _ _ _ Htu)).
    (*  3 *) - exact (Xrefl Γ pb t A Ht).
    (*  4 *) - exact (Xcumul Γ pb t u A B s Htu HB HAB
                        (aux _ _ _ _ _ Htu) (aux _ _ _ _ _ HAB)).
    (*  5 *) - exact (Xind Γ pb ind ui ui' mdecl idecl
                        Hwf Hdecl Hcons Hcons' Hui).
    (*  6 *) - exact (Xconstruct Γ pb ind k ui ui' mdecl idecl cdecl
                        Hwf Hdecl Hcons Hcons' Hui).
    (*  7 *) - exact (Xsort Γ pb s s' Hwf Hws Hws' Hs).
    (*  8 *) - exact (Xconst Γ pb kn cbody ui ui' Hwf Hdecl Hcons Hcons' Hui).
    (*  9 *) - exact (Xapp Γ pb t t' u u' na A B s HProd Ht Hu
                        (aux _ _ _ _ _ Ht) (aux _ _ _ _ _ Hu)).
    (* 10 *) - exact (Xlambda Γ pb na na' ty ty' codom s s2 t t' Hna Hj Hty
                        Hcod Ht (aux _ _ _ _ _ Hty) (aux _ _ _ _ _ Ht)).
    (* 11 *) - exact (Xprod Γ pb na na' a a' b b' s1 s2 Hna Hj Ha Hb
                        (aux _ _ _ _ _ Ha) (aux _ _ _ _ _ Hb)).
    (* 12 *) - exact (Xletin Γ pb na na' t t' ty ty' codom s s2 u u' Hna Hj
                        Ht Hty Hcod Hu (aux _ _ _ _ _ Ht) (aux _ _ _ _ _ Hty)
                        (aux _ _ _ _ _ Hu)).
    (* 13 *) - refine (Xcase Γ pb ci p p' pty ps ps' c c' brs brs' typs indices
                         indices' mdecl idecl Hdecl Hret Hside Hbrty
                         Hret' Hside' Hbrty' Hp Hc Hbrs
                         _ (aux _ _ _ _ _ Hc) _).
               { (* cumul_predicate_dep *)
                 clear -Hp aux.
                 unfold cumul_predicate_dep.
                 destruct Hp as [Hparams [Huniv [Heqctx Hpret]]]. cbn.
                 refine (_ , (_ , aux _ _ _ _ _ Hpret)).
                 { clear -Hparams aux.
                   revert Hparams.
                   set (l1 := p.(pparams)). set (l2 := p'.(pparams)).
                   clearbody l1 l2.
                   revert l1 l2 pty.
                   fix aux' 4. intros ? ? ? Hparams.
                   destruct Hparams as [|x y z l l' l'' r rs].
                   { exact All3_dep_nil. }
                   { exact (All3_dep_cons (aux _ _ _ _ _ r)
                              (aux' _ _ _ rs)). } }
                 { apply Forall2_dep_from_nth_error. intros. exact I. } }
               { (* cumul_branches_dep *)
                 clear -Hbrs aux.
                 unfold cumul_branches_dep, cumul_branches in *.
                 revert brs brs' typs Hbrs.
                 fix aux' 4. intros brs brs' typs Hbrs.
                 destruct Hbrs as [|x y z l l' l'' r rs].
                 { exact All3_dep_nil. }
                 { refine (All3_dep_cons _ (aux' _ _ _ rs)).
                   unfold cumul_branch_dep.
                   destruct r as [Heqctx Hbody]. cbn.
                   exact (aux _ _ _ _ _ Hbody). } }
    (* 14 *) - exact (Xproj Γ pb pr c c' ui mdecl idecl cdecl pdecl args s
                        Hdecl Hnpars Hs Hc (aux _ _ _ _ _ Hc)).
    (* 15 *) - refine (Xfix Γ pb mfix mfix' idx d Hnth Hwf Hg Hg'
                         Hty1 Hbod1 Hty2 Hbod2 Hwff Hwff' Hmfix _).
               clear -Hmfix aux.
               unfold cumul_mfixpoint_dep, cumul_mfixpoint in *.
               set (Δ := fix_context mfix) in *. clearbody Δ.
               revert mfix mfix' Hmfix.
               fix aux' 3. intros mfix mfix' Hmfix.
               destruct Hmfix as [|x y l l' r rs].
               { exact All2_dep_nil. }
               { refine (All2_dep_cons _ (aux' _ _ rs)).
                 destruct r as [s [Hty [Hbody [Hrarg Hname]]]]. cbn.
                 exact (aux _ _ _ _ _ Hty , aux _ _ _ _ _ Hbody). }
    (* 16 *) - refine (Xcofix Γ pb mfix mfix' idx d Hnth Hwf Hg Hg'
                         Hty1 Hbod1 Hty2 Hbod2 Hwff Hwff' Hmfix _).
               clear -Hmfix aux.
               unfold cumul_mfixpoint_dep, cumul_mfixpoint in *.
               set (Δ := fix_context mfix) in *. clearbody Δ.
               revert mfix mfix' Hmfix.
               fix aux' 3. intros mfix mfix' Hmfix.
               destruct Hmfix as [|x y l l' r rs].
               { exact All2_dep_nil. }
               { refine (All2_dep_cons _ (aux' _ _ rs)).
                 destruct r as [s [Hty [Hbody [Hrarg Hname]]]]. cbn.
                 exact (aux _ _ _ _ _ Hty , aux _ _ _ _ _ Hbody). }
    (* 17 *) - exact (Xbeta Γ pb na A t a B sB Hj Hbod HB Ha).
    (* 18 *) - exact (Xzeta Γ pb na A t a B sB Hj Hbod HB).
    (* 19 *) - exact (Xrel Γ pb n body d Hwf Hnth Hbody).
    (* 20 *) - exact (Xiotarel Γ pb ci mdecl idecl n ui args p ps brs br
                        indices Hdecl Ht Hrel Hret Hside Hbrty Hbr Hlen).
    (* 21 *) - exact (Xiotairrel Γ pb ci mdecl idecl cdecl indices c p ps brs
                        br s Hdecl Helim Ht Hirr Hret Hside Hbrty Hcd Hbr
                        Hconv (aux _ _ _ _ _ Hconv)).
    (* 22 *) - exact (Xunfoldfix Γ pb mfix idx args narg fn arg Targ T
                        Ht Hufix Hctor Hnth Harg Hrel).
    (* 23 *) - exact (Xcofixcase Γ pb ip p mfix idx args narg fn brs T
                        Ht Hucofix).
    (* 24 *) - exact (Xcofixproj Γ pb pr mfix idx args narg fn T Ht Hucofix).
    (* 25 *) - exact (Xdelta Γ pb kn d body isdecl ui Ht Hbody).
    (* 26 *) - exact (Xprojc Γ pb pr args ui arg T Ht Hnth).
    (* 27 *) - exact (XPI Γ pb t u A Ht Hu Hirr).
    (* 28 *) - exact (Xetafun Γ pb na t u A B Hj Ht Hu Hrec
                        (aux _ _ _ _ _ Hrec)).
    (* 29 *) - exact (Xetarecord Γ pb t u pr mdecl idecl cdecl pdecl univ args
                        Hdecl Ht Hu Hrec (aux _ _ _ _ _ Hrec)).
  Defined.

End CumulSpec0Rect.

Definition cumulSpec0_rec {cf : checker_flags} typing Σ
  (P : forall Γ pb t u A, @cumulSpec0 cf typing Σ Γ pb t u A -> Set)
  := @cumulSpec0_rect cf typing Σ P.

Definition cumulSpec0_ind {cf : checker_flags} typing Σ
  (P : forall Γ pb t u A, @cumulSpec0 cf typing Σ Γ pb t u A -> Prop)
  := @cumulSpec0_rect cf typing Σ P.

(* The three principles are registered, so that plain [induction H] on a
   [cumulSpec0] hypothesis resolves to [cumulSpec0_ind] properly rather than
   through the by-name eliminator lookup deprecated in Rocq 9.2 (which warns
   "Found unregistered eliminator ... Use \"Register Scheme\" with it instead"
   at every call site).  Registration does not disturb [induction] /
   [destruct]: both produce the same 29 goals with the same hypotheses.
   Note that [induction H using (cumulSpec0_ind_all typing Σ P)] does NOT work
   ("Cannot recognize an induction scheme"), exactly as for [typing_ind_env];
   use [revert ...; apply (cumulSpec0_ind_all typing Σ P)] instead. *)
Register Scheme cumulSpec0_rect as rect_dep for cumulSpec0.
Register Scheme cumulSpec0_ind  as ind_dep  for cumulSpec0.
Register Scheme cumulSpec0_rec  as rec_dep  for cumulSpec0.

(** Both legacy problem tags express conversion. Universe comparison and
    changes of the assigned type require [Conv] in either mode. *)
Lemma cumulSpec0_change_pb {cf : checker_flags} typing (Σ : global_env_ext) :
  forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A ->
  forall pb', cumulSpec0 typing Σ Γ pb' t u A.
Proof.
  fix IH 6. intros Γ pb t u A c pb'.
  destruct c;
    [ eapply cumul_Trans | eapply cumul_Sym | eapply cumul_Refl | eapply cumul_Cumul
    | eapply cumul_Ind | eapply cumul_Construct | eapply cumul_Sort | eapply cumul_Const
    | eapply cumul_App | eapply cumul_Lambda | eapply cumul_Prod | eapply cumul_LetIn
    | eapply cumul_Case | eapply cumul_Proj | eapply cumul_Fix | eapply cumul_CoFix
    | eapply cumul_beta | eapply cumul_zeta | eapply cumul_rel | eapply cumul_iota_rel
    | eapply cumul_iota_irrel | eapply cumul_fix | eapply cumul_cofix_case
    | eapply cumul_cofix_proj | eapply cumul_delta | eapply cumul_proj | eapply cumul_PI
    | eapply cumul_η_fun | eapply cumul_η_record ]; eauto.
Qed.
