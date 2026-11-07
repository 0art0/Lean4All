(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import CRelationClasses.
From Equations.Type Require Import Relation Relation_Properties.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars.

From MetaRocq.PCUIC Require Export PCUICGuard.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(** The two-sided [ctx_inst]: two argument lists walk the SAME telescope, and
    each pair is compared AT THE TYPE THAT TELESCOPE PRESCRIBES, the left-hand
    arguments being substituted into what is left of it, exactly as [ctx_inst]
    types one list. *)
Inductive cumul_ctx_inst (cumul : context -> term -> term -> term -> Type)
    (Γ : context) : list term -> list term -> context -> Type :=
| cumul_ctx_inst_nil : cumul_ctx_inst cumul Γ [] [] []
| cumul_ctx_inst_ass na s t i i' inst inst' Δ :
    cumul Γ i i' t ->
    cumul_ctx_inst cumul Γ inst inst' (subst_telescope [i] 0 Δ) ->
    cumul_ctx_inst cumul Γ (i :: inst) (i' :: inst') (vass na s t :: Δ)
| cumul_ctx_inst_def na s b t inst inst' Δ :
    cumul_ctx_inst cumul Γ inst inst' (subst_telescope [b] 0 Δ) ->
    cumul_ctx_inst cumul Γ inst inst' (vdef na s b t :: Δ).
From MetaRocq.Utils Require Import MRNoConfusion.

Derive Signature NoConfusion for cumul_ctx_inst.
Scheme All for cumul_ctx_inst.

Inductive cumul_ctx_inst_dep {cumul : context -> term -> term -> term -> Type}
    {Γ : context} (cumul' : forall Γ t u A, cumul Γ t u A -> Type)
  : forall inst inst' Δ, cumul_ctx_inst cumul Γ inst inst' Δ -> Type :=
| cumul_ctx_inst_dep_nil :
    cumul_ctx_inst_dep cumul' [] [] [] (cumul_ctx_inst_nil cumul Γ)
| cumul_ctx_inst_dep_ass na s t i i' inst inst' Δ r c :
    cumul' Γ i i' t r ->
    cumul_ctx_inst_dep cumul' inst inst' (subst_telescope [i] 0 Δ) c ->
    cumul_ctx_inst_dep cumul' (i :: inst) (i' :: inst') (vass na s t :: Δ)
      (cumul_ctx_inst_ass cumul Γ na s t i i' inst inst' Δ r c)
| cumul_ctx_inst_dep_def na s b t inst inst' Δ c :
    cumul_ctx_inst_dep cumul' inst inst' (subst_telescope [b] 0 Δ) c ->
    cumul_ctx_inst_dep cumul' inst inst' (vdef na s b t :: Δ)
      (cumul_ctx_inst_def cumul Γ na s b t inst inst' Δ c).

(** The ambient context is fixed along the walk, so it may be changed at the
    same time as the relation. *)
Lemma cumul_ctx_inst_impl {cumul cumul' Γ Γ' inst inst' Δ} :
  cumul_ctx_inst cumul Γ inst inst' Δ ->
  (forall t u A, cumul Γ t u A -> cumul' Γ' t u A) ->
  cumul_ctx_inst cumul' Γ' inst inst' Δ.
Proof.
  induction 1 as [|na s t i i' inst inst' Δ r c ih|na s b t inst inst' Δ c ih];
    intro h; econstructor; eauto.
Defined.

(** Inversion on the left-hand list.  The walk consumes one argument per
    assumption and none per let, so the two lists always end together, and a
    non-empty left list exposes the head of the right one. *)
Lemma cumul_ctx_inst_nil_inv {cumul Γ inst inst' Δ} :
  cumul_ctx_inst cumul Γ inst inst' Δ -> inst = [] -> inst' = [].
Proof.
  induction 1 as [|na s t i i' inst inst' Δ r c ih|na s b t inst inst' Δ c ih];
    intro e; [reflexivity|discriminate e|exact (ih e)].
Qed.

(** Forgetting the telescope: what a consumer that only needs the two lists
    related, pointwise and at some type, reads off the walk. *)
Lemma cumul_ctx_inst_All2 {cumul Γ inst inst' Δ} :
  cumul_ctx_inst cumul Γ inst inst' Δ ->
  All2 (fun t u => ∑ A, cumul Γ t u A) inst inst'.
Proof.
  induction 1 as [|na s t i i' inst inst' Δ r c ih|na s b t inst inst' Δ c ih];
    [constructor|constructor; [exists t; exact r|exact ih]|exact ih].
Qed.

(** A walk consumes one argument per assumption, exactly as [ctx_inst] does. *)
Lemma cumul_ctx_inst_length {cumul Γ inst inst' Δ} :
  cumul_ctx_inst cumul Γ inst inst' Δ -> #|inst| = context_assumptions Δ.
Proof.
  induction 1 as [|na s t i i' inst inst' Δ r c ih|na s b t inst inst' Δ c ih];
    cbn; auto; rewrite ih; unfold subst_telescope; now len.
Qed.

Lemma cumul_ctx_inst_all_impl {cumul Γ inst inst' Δ}
  {PR : forall Γ t u A, cumul Γ t u A -> Type}
  {Q : context -> term -> term -> term -> Type}
  {a : cumul_ctx_inst cumul Γ inst inst' Δ} :
  cumul_ctx_inst_all _ PR _ _ _ _ a ->
  (forall t u A r, PR Γ t u A r -> Q Γ t u A) ->
  cumul_ctx_inst Q Γ inst inst' Δ.
Proof. intros h H. induction h; constructor; eauto. Qed.

(** ** Comparing an application SPINE against a declared telescope

  A spine is a list of ANNOTATIONS, and an annotation is one application node's
  worth of duplicated data. Comparing only the arguments would not do: an
  annotation's domain is the declared type instantiated by the arguments taken
  so far, and its codomain the residual product, so the two sides of a
  conversion hold genuinely different terms there, convertible but not equal.
  The walk therefore compares each annotation field by field, exactly as the
  single-node congruence [cumul_App] does, and the declared telescope fixes the
  domain sort and the type the argument is compared at. The NAME is compared
  with [eq_binder_annot], again as in [cumul_App]: the telescope's declaration
  gives the left annotation's name, and the right one need only agree on the
  relevance. A let declaration consumes no annotation, as in [app_spine_tel].

  No rule of [cumulSpec0] uses this any more: an inductive type, a constructor
  and a projection's parameters are saturated nodes whose arguments are plain
  terms, so the congruences compare them with [cumul_ctx_inst], and the one
  remaining spine, the application of the case motive, is COMPUTED from the
  predicate context by [app_spine] rather than stored. It is kept for the
  consumers that compare a [mkApps] of real application nodes. *)
Inductive cumul_spine_inst (cumul : context -> term -> term -> term -> Type)
    (Γ : context) : list app_annot -> list app_annot -> context -> Type :=
| cumul_spine_inst_nil : cumul_spine_inst cumul Γ [] [] []
| cumul_spine_inst_ass na na' sd scod ty dom dom' cod cod' arg arg' sp sp' Δ :
    eq_binder_annot na na' ->
    cumul Γ dom dom' (tSort sd) ->
    cumul (Γ ,, vass na sd dom) cod cod' (tSort scod) ->
    cumul Γ arg arg' ty ->
    cumul_spine_inst cumul Γ sp sp' (subst_telescope [arg] 0 Δ) ->
    cumul_spine_inst cumul Γ
      (mk_app_annot na sd scod dom cod arg :: sp)
      (mk_app_annot na' sd scod dom' cod' arg' :: sp')
      (vass na sd ty :: Δ)
| cumul_spine_inst_def na sd b ty sp sp' Δ :
    cumul_spine_inst cumul Γ sp sp' (subst_telescope [b] 0 Δ) ->
    cumul_spine_inst cumul Γ sp sp' (vdef na sd b ty :: Δ).
(* [NoConfusion] is not derived: the assumption constructor has thirteen
   arguments and deriving it is very slow, and nothing here needs it. *)
Derive Signature for cumul_spine_inst.
Scheme All for cumul_spine_inst.

Inductive cumul_spine_inst_dep {cumul : context -> term -> term -> term -> Type}
    {Γ : context} (cumul' : forall Γ t u A, cumul Γ t u A -> Type)
  : forall sp sp' Δ, cumul_spine_inst cumul Γ sp sp' Δ -> Type :=
| cumul_spine_inst_dep_nil :
    cumul_spine_inst_dep cumul' [] [] [] (cumul_spine_inst_nil cumul Γ)
| cumul_spine_inst_dep_ass na na' sd scod ty dom dom' cod cod' arg arg' sp sp' Δ
    eqna rd rc ra c :
    cumul' Γ dom dom' (tSort sd) rd ->
    cumul' (Γ ,, vass na sd dom) cod cod' (tSort scod) rc ->
    cumul' Γ arg arg' ty ra ->
    cumul_spine_inst_dep cumul' sp sp' (subst_telescope [arg] 0 Δ) c ->
    cumul_spine_inst_dep cumul'
      (mk_app_annot na sd scod dom cod arg :: sp)
      (mk_app_annot na' sd scod dom' cod' arg' :: sp')
      (vass na sd ty :: Δ)
      (cumul_spine_inst_ass cumul Γ na na' sd scod ty dom dom' cod cod' arg arg'
         sp sp' Δ eqna rd rc ra c)
| cumul_spine_inst_dep_def na sd b ty sp sp' Δ c :
    cumul_spine_inst_dep cumul' sp sp' (subst_telescope [b] 0 Δ) c ->
    cumul_spine_inst_dep cumul' sp sp' (vdef na sd b ty :: Δ)
      (cumul_spine_inst_def cumul Γ na sd b ty sp sp' Δ c).

Lemma cumul_spine_inst_impl {cumul cumul' Γ sp sp' Δ} :
  cumul_spine_inst cumul Γ sp sp' Δ ->
  (forall Ξ t u A, cumul Ξ t u A -> cumul' Ξ t u A) ->
  cumul_spine_inst cumul' Γ sp sp' Δ.
Proof.
  induction 1; intro h; econstructor; eauto.
Defined.

(** Forgetting the telescope: the two spines related annotation by annotation,
    which is what a consumer that does not need the declaration reads off. *)
Lemma cumul_spine_inst_All2 {cumul Γ sp sp' Δ} :
  cumul_spine_inst cumul Γ sp sp' Δ ->
  All2 (fun a a' =>
          eq_binder_annot a.(aa_name) a'.(aa_name) ×
          (a.(aa_sdom) = a'.(aa_sdom)) ×
          (a.(aa_scod) = a'.(aa_scod)) ×
          cumul Γ a.(aa_dom) a'.(aa_dom) (tSort a.(aa_sdom)) ×
          (∑ A, cumul Γ a.(aa_arg) a'.(aa_arg) A)) sp sp'.
Proof.
  induction 1; [constructor| |assumption].
  constructor; [|assumption].
  cbn. repeat split; eauto.
Qed.

Lemma cumul_spine_inst_all_impl {cumul Γ sp sp' Δ}
  {PR : forall Γ t u A, cumul Γ t u A -> Type}
  {Q : context -> term -> term -> term -> Type}
  {a : cumul_spine_inst cumul Γ sp sp' Δ} :
  cumul_spine_inst_all _ PR _ _ _ _ a ->
  (forall Ξ t u A r, PR Ξ t u A r -> Q Ξ t u A) ->
  cumul_spine_inst Q Γ sp sp' Δ.
Proof. intros h H. induction h; econstructor; eauto. Qed.

Definition cumul_predicate (cumul : context -> term -> term -> term -> Type) cumul_universe Γ p p' ptel ps :=
  (* Indices are explicit arguments of the eliminator, just like parameters.
     Comparing only parameters permits changing the scrutinee's family.  Both
     blocks are compared along the DECLARED telescope [ptel], which
     [cumul_Case] fixes to the inductive's parameters and indices at the
     predicate's own instance: comparing them at a free list of types would
     leave the comparison unrelated to the declaration, and relating the two
     afterwards would need uniqueness of types.

     The two blocks are lists of PLAIN terms, because the scrutinee's type is
     the fully applied node [tInd ci.(ci_ind) puinst (pparams ++ pindices)] and
     not a [mkApps] of an annotated spine, so this is [cumul_ctx_inst] and not
     [cumul_spine_inst]. *)
  cumul_ctx_inst cumul Γ (p.(pparams) ++ p.(pindices))
    (p'.(pparams) ++ p'.(pindices)) ptel ×
  Box (cmp_universe_instance cumul_universe p.(puinst) p'.(puinst)) ×
  eq_context_upto_names p.(pcontext) p'.(pcontext) ×
  cumul (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort ps).

Definition cumul_predicate_dep
  {cumul : context -> term -> term -> term -> Type}
  {cumul_universe : Universe.t -> Universe.t -> Prop}
  {Γ p p' ptel ps}
  (H : cumul_predicate cumul cumul_universe Γ p p' ptel ps)
  (cumul' : forall Γ t u A, cumul Γ t u A -> Type)
  (cumul_universe' : forall x y, cumul_universe x y -> Prop)
  : Type :=
  cumul_ctx_inst_dep cumul' _ _ _ H.1
  × (Box (cmp_universe_instance_dep cumul_universe cumul_universe' (unbox H.2.1))
     × (cumul' _ _ _ _ H.2.2.2)).
(* Projections rather than [let '(...) := H in ...] so that the definition
   still computes on a non-constructor [H]. *)

Lemma cumul_predicate_impl {cumul cumul' cumul_universe Γ p p' ptel ps} :
  cumul_predicate cumul cumul_universe Γ p p' ptel ps ->
  (forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A) ->
  cumul_predicate cumul' cumul_universe Γ p p' ptel ps.
Proof.
  unfold cumul_predicate.
  intros [Hpars [Huniv [Hctx Hret]]] h.
  exact (cumul_ctx_inst_impl Hpars (fun t u A r => h Γ t u A r) ,
         (Huniv , (Hctx , h _ _ _ _ Hret))).
Defined.

Definition cumul_branch (cumul_term : context -> term -> term -> term -> Type) Γ p br br' ty :=
  eq_context_upto_names br.(bcontext) br'.(bcontext) ×
  cumul_term (Γ ,,, inst_case_branch_context p br) br.(bbody) br'.(bbody) ty.

Definition cumul_branches cumul_term Γ p brs brs' typs := All3 (cumul_branch cumul_term Γ p) brs brs' typs.

(** A [def] records the sort of its type, so the two types are compared at
    the sort the LEFT definition carries.  That sort is COMPARED rather than
    shared, as [cumul_Case] compares a predicate's: a block's typing is
    guarded, so it cannot first be brought to the other annotation the way an
    abstraction is by [cumul_η_fun].  See [TO_REVIEW.md]. *)
Definition cumul_mfixpoint (cumul_term : context -> term -> term -> term -> Type)
    (cmp_sort : sort -> sort -> Prop)
    Γ (mfix mfix' : mfixpoint) :=
  All2 (fun d d' =>
    cumul_term Γ d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    cumul_term (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype)) ×
    Box (d.(rarg) = d'.(rarg)) ×
    Box (eq_binder_annot d.(dname) d'.(dname)) ×
    Box (cmp_sort d.(dsort) d'.(dsort))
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
  {cumul_term : context -> term -> term -> term -> Type} {cmp_sort}
  {Γ mfix mfix'}
  (H : cumul_mfixpoint cumul_term cmp_sort Γ mfix mfix')
  (cumul_term' : forall Γ t u A, cumul_term Γ t u A -> Type)
  : Type :=
  All2_dep (fun d d' Hd =>
      (cumul_term' Γ d.(dtype) d'.(dtype) (tSort d.(dsort)) Hd.1)
    × (cumul_term' (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody)
         (lift0 #|fix_context mfix| d.(dtype)) (Hd.2).1)) H.

Lemma cumul_branches_impl {cumul cumul' Γ p brs brs' typs} :
  cumul_branches cumul Γ p brs brs' typs ->
  (forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A) ->
  cumul_branches cumul' Γ p brs brs' typs.
Proof.
  unfold cumul_branches, cumul_branch.
  intros H h. refine (All3_impl H _).
  intros x y z [hctx hbod]. exact (hctx , h _ _ _ _ hbod).
Defined.

Lemma cumul_mfixpoint_impl {cumul cumul' cmp_sort Γ mfix mfix'} :
  cumul_mfixpoint cumul cmp_sort Γ mfix mfix' ->
  (forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A) ->
  cumul_mfixpoint cumul' cmp_sort Γ mfix mfix'.
Proof.
  unfold cumul_mfixpoint.
  intros H h. refine (All2_impl H _).
  intros x y [hty [hbod [hrarg [hname hsort]]]].
  exact (h _ _ _ _ hty , (h _ _ _ _ hbod , (hrarg , (hname , hsort)))).
Defined.

(** ** Lifted annotations of a match and of a block (TO_REVIEW note 37)

    The predicate of a match whose return is lifted from its sort to [s'].
    Every other field is shared, so the predicate context is too. *)
Definition lift_predicate (p : predicate term) (s' : sort) : predicate term :=
  {| pparams := p.(pparams); pindices := p.(pindices); psort := s';
     puinst := p.(puinst); pcontext := p.(pcontext);
     preturn := tUp p.(psort) s' p.(preturn) |}.

(** Two blocks with the same names, recursive arguments and bodies, whose
    types on the RIGHT are lifts of those on the LEFT: each right type is
    compared with the lift of the left one, at the right sort.  A lift at the
    root of a block's type is not typable ([wf_fixpoint] decomposes it), which
    is why the comparison is a conversion and not a stored lift. *)
Definition cumul_mfixpoint_up (cumul_term : context -> term -> term -> term -> Type)
    (le_sort : sort -> sort -> Prop)
    Γ (mfix mfix' : mfixpoint) :=
  All2 (fun d d' =>
    cumul_term Γ d'.(dtype) (tUp d.(dsort) d'.(dsort) d.(dtype)) (tSort d'.(dsort)) ×
    Box (d.(dbody) = d'.(dbody)) ×
    Box (d.(rarg) = d'.(rarg)) ×
    Box (d.(dname) = d'.(dname)) ×
    Box (le_sort d.(dsort) d'.(dsort))
  ) mfix mfix'.

Definition cumul_mfixpoint_up_dep
  {cumul_term : context -> term -> term -> term -> Type} {le_sort}
  {Γ mfix mfix'}
  (H : cumul_mfixpoint_up cumul_term le_sort Γ mfix mfix')
  (cumul_term' : forall Γ t u A, cumul_term Γ t u A -> Type)
  : Type :=
  All2_dep (fun d d' Hd =>
      cumul_term' Γ d'.(dtype) (tUp d.(dsort) d'.(dsort) d.(dtype)) (tSort d'.(dsort)) Hd.1) H.

Lemma cumul_mfixpoint_up_impl {cumul cumul' le_sort Γ mfix mfix'} :
  cumul_mfixpoint_up cumul le_sort Γ mfix mfix' ->
  (forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A) ->
  cumul_mfixpoint_up cumul' le_sort Γ mfix mfix'.
Proof.
  unfold cumul_mfixpoint_up.
  intros H h. refine (All2_impl H _).
  intros x y [hty rest].
  exact (h _ _ _ _ hty , rest).
Defined.

(** ** Primitive values

    The typing premises of a primitive value and the type it is given are
    shared by the typing rule [type_Prim] and the congruence [cumul_Prim], so
    they are stated here, below both relations. *)

Variant primitive_typing_hyps `{checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  Σ Γ : prim_val -> Type :=
| prim_int_hyps i : primitive_typing_hyps typing Σ Γ (primInt; primIntModel i)
| prim_float_hyps f : primitive_typing_hyps typing Σ Γ (primFloat; primFloatModel f)
| prim_string_hyps s : primitive_typing_hyps typing Σ Γ (primString; primStringModel s)
| prim_array_hyps a
  (wfl : wf_universe Σ a.(array_universe))
  (hty : typing Σ Γ a.(array_type) (tSort (sType a.(array_universe))))
  (hdef : typing Σ Γ a.(array_default) a.(array_type))
  (hvalue : All (fun x => typing Σ Γ x a.(array_type)) a.(array_value)) :
  primitive_typing_hyps typing Σ Γ (primArray; primArrayModel a).
Derive Signature for primitive_typing_hyps.

Equations prim_type (p : prim_val) (cst : kername) : term :=
prim_type (primInt; _) cst := tConst cst [];
prim_type (primFloat; _) cst := tConst cst [];
prim_type (primString; _) cst := tConst cst [];
(* [primitive_invariants] fixes the array constant's type to
   [tImpl (Sort.super s) (Sort.super s) (tSort s) (tSort s)] at [s := sType u],
   so the application node records that product's domain and codomain, which do
   not depend on the bound variable. *)
prim_type (primArray; primArrayModel a) cst :=
  let s := sType a.(array_universe) in
  tApp {| binder_name := nAnon; binder_relevance := rel_of_Type |}
    (Sort.super s) (Sort.super s) (tSort s) (tSort s)
    (tConst cst [a.(array_universe)]) a.(array_type).
Transparent prim_type.

(** The congruence on primitive values, each component compared at its own
    type: an array's element type at its sort, its default and its elements at
    that element type.  [Re] compares the array universes. *)
Inductive cumul_prims (cumul : context -> term -> term -> term -> Type)
  (Re : Universe.t -> Universe.t -> Prop) (Γ : context)
  : prim_val -> prim_val -> Type :=
| cumul_prims_int i :
    cumul_prims cumul Re Γ (primInt; primIntModel i) (primInt; primIntModel i)
| cumul_prims_float f :
    cumul_prims cumul Re Γ (primFloat; primFloatModel f) (primFloat; primFloatModel f)
| cumul_prims_string s :
    cumul_prims cumul Re Γ (primString; primStringModel s) (primString; primStringModel s)
| cumul_prims_array a a' :
    Re a.(array_universe) a'.(array_universe) ->
    cumul Γ a.(array_type) a'.(array_type) (tSort (sType a.(array_universe))) ->
    cumul Γ a.(array_default) a'.(array_default) a.(array_type) ->
    All2 (fun x y => cumul Γ x y a.(array_type)) a.(array_value) a'.(array_value) ->
    cumul_prims cumul Re Γ (primArray; primArrayModel a) (primArray; primArrayModel a').
Derive Signature for cumul_prims.

Lemma cumul_prims_impl {cumul cumul' Re Γ p p'} :
  cumul_prims cumul Re Γ p p' ->
  (forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A) ->
  cumul_prims cumul' Re Γ p p'.
Proof.
  intros H h. destruct H as [i|f|s|a a' hu hty hdef hvals].
  - exact (cumul_prims_int _ _ _ i).
  - exact (cumul_prims_float _ _ _ f).
  - exact (cumul_prims_string _ _ _ s).
  - exact (cumul_prims_array _ _ _ a a' hu (h _ _ _ _ hty) (h _ _ _ _ hdef)
             (All2_impl hvals (fun x y hx => h _ _ _ _ hx))).
Defined.

Definition cumul_prims_dep
  {cumul : context -> term -> term -> term -> Type} {Re Γ p p'}
  (H : cumul_prims cumul Re Γ p p')
  (cumul' : forall Γ t u A, cumul Γ t u A -> Type) : Type :=
  match H with
  | cumul_prims_int _ | cumul_prims_float _ | cumul_prims_string _ => unit
  | cumul_prims_array a a' _ hty hdef hvals =>
      cumul' _ _ _ _ hty × cumul' _ _ _ _ hdef
      × All2_dep (fun x y hx => cumul' _ _ _ _ hx) hvals
  end.

Reserved Notation " Σ ;;; Γ ⊢ t ≤s[ pb ] u : A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ≤s[ pb ]  u : A ").

Definition cumul_Ind_univ {cf} (Σ : global_env_ext) pb i napp :=
  cmp_global_instance Σ (compare_universe Σ) pb (IndRef i) napp.

Definition cumul_Construct_univ {cf} (Σ : global_env_ext) pb  i k napp :=
  cmp_global_instance Σ (compare_universe Σ) pb (ConstructRef i k) napp.

Definition is_relevant (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type) 
  (Σ : global_env_ext) Γ A :=
  ∑ s, typing Σ Γ A (tSort s) * Box (isSortRel s Relevant).

Definition is_irrelevant (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type) 
  (Σ : global_env_ext) Γ A :=
  ∑ s, typing Σ Γ A (tSort s) * Box (isSortRel s Irrelevant).

(** [bctx] stores the uninstantiated branch context; indices refer to the
   instantiated [ctx]. Emit one projection per assumption, skipping lets.
   Expand lets in each field type before substituting the preceding
   projections. *)
Fixpoint make_projections ci (c : term) (pparams pindices : list term) puinst
    (pcontext : context) (bctx ctx ctx_args : context) :=
  match ctx_args with
  | [] => []
  | d :: ctx_args =>
    let proj_list := make_projections ci c pparams pindices puinst pcontext bctx ctx ctx_args in
    match d.(decl_body) with
    | Some _ => proj_list
    | None =>
      (* Lift the ambient result type under [pcontext] to obtain a constant
         motive at the correct binder depth. *)
      let Tsubst := lift0 #|pcontext|
                      (subst0 proj_list (expand_lets ctx_args d.(decl_type))) in
      (* The predicate of a projection returns the field's type, so the sort the
         node records is the one the field's declaration records: neither
         expanding the lets of the field's context nor substituting the earlier
         projections nor lifting changes the sort of a type. *)
      tCase ci (mk_predicate pparams pindices d.(decl_sort) puinst pcontext Tsubst) c
        [mk_branch bctx (tRel (#|ctx| - (S #|ctx_args|)))] :: proj_list
    end
  end.

Lemma make_projections_length ci c pparams pindices puinst pcontext bctx ctx ctx_args :
  #|make_projections ci c pparams pindices puinst pcontext bctx ctx ctx_args| =
  context_assumptions ctx_args.
Proof.
  induction ctx_args as [|[na [b|] ty ds] ctx_args ih]; cbn; auto.
  all: now rewrite ih.
Qed.

(** [ctx] only ever enters [make_projections] through its length, in the de
    Bruijn index of the branch body, so a context of the same length may be put
    in its place.  Both the renaming and the instantiation commutation lemmas
    need this to bring the [ctx] and [ctx_args] arguments back in step. *)
Lemma make_projections_ctx_length ci c pparams pindices puinst pcontext bctx ctx ctx' ctx_args :
  #|ctx| = #|ctx'| ->
  make_projections ci c pparams pindices puinst pcontext bctx ctx ctx_args =
  make_projections ci c pparams pindices puinst pcontext bctx ctx' ctx_args.
Proof.
  intros h. induction ctx_args as [|[na [b|] ty ds] ctx_args ih]; cbn.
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
  let get_proj y := List.rev (make_projections ci_br y p.(pparams) p.(pindices) p.(puinst)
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

(** Building the walk from a one-sided [ctx_inst]: a producer that has the
    arguments typed along the telescope and, per argument, a comparison of its
    two images, gets the two-sided walk over the transported telescope. The
    three equations are the ones [ctx_inst_conj_map] takes. *)
Lemma cumul_ctx_inst_of_ctx_inst {P : context -> term -> term -> Type}
    {Q : context -> term -> term -> term -> Type} {Γ Γ' args Ξ}
    {f g : term -> term} {H H1 : context -> context} :
  ctx_inst P Γ args Ξ ->
  (forall t T, P Γ t T -> Q Γ' (f t) (g t) (f T)) ->
  H [] = [] ->
  (forall d Ξ', H (d :: Ξ') = map_decl f d :: H1 Ξ') ->
  (forall a Ξ', H (subst_telescope [a] 0 Ξ') = subst_telescope [f a] 0 (H1 Ξ')) ->
  cumul_ctx_inst Q Γ' (map f args) (map g args) (H Ξ).
Proof.
  intros X impl hnil hcons hsub.
  induction X as [|na s t i inst Ξ' Hty X ih|na s b t inst Ξ' X ih].
  - rewrite hnil. constructor.
  - rewrite hcons. cbn. constructor; [exact (impl _ _ Hty)|].
    rewrite <- hsub. exact ih.
  - rewrite hcons. cbn. constructor. rewrite <- hsub. exact ih.
Qed.


(* ---------------------------------------------------------------------- *)
(* Defined here rather than in PCUICTyping.v: the typed cumulativity        *)
(* rules below must mirror the premises of the corresponding typing         *)
(* rules, and this file is imported *by* PCUICTyping.v, so these            *)
(* definitions have to precede it.                                          *)
(* ---------------------------------------------------------------------- *)

Definition destInd (t : term) :=
  match t with
  | tInd ind u _ => Some (ind, u)
  | _ => None
  end.

(** The lifts at the head of a type.  A lift only records that a code is used
    at a larger sort, so the checks of recursive definitions read a type
    through them: the whole type of a definition, which a raised block
    ([up_def]) lifts at its root, then [check_one_fix] the type of the
    recursive argument and [check_one_cofix] the conclusion (TO_REVIEW
    note 37). *)
Fixpoint strip_up (t : term) : term :=
  match t with
  | tUp _ _ A => strip_up A
  | _ => t
  end.

(** The telescope of a type read through the lifts at every position, as its
    erasure shows it (TO_REVIEW note 57): a lift inside the telescope, like
    one at the root, only records that a code is used at a larger sort. *)
Fixpoint decompose_prod_assum_up (Γ : context) (t : term) : context * term :=
  match t with
  | tUp _ _ A => decompose_prod_assum_up Γ A
  | tProd n sA _ A B => decompose_prod_assum_up (Γ ,, vass n sA A) B
  | tLetIn na sB b bty b' _ => decompose_prod_assum_up (Γ ,, vdef na sB b bty) b'
  | _ => (Γ, t)
  end.

Lemma decompose_prod_assum_up_ctx ctx t : decompose_prod_assum_up ctx t =
  let (ctx', t') := decompose_prod_assum_up [] t in
  (ctx ,,, ctx', t').
Proof.
  induction t in ctx |- *; simpl; auto.
  - simpl. rewrite IHt2.
    rewrite (IHt2 ([] ,, vass _ _ _)).
    destruct (decompose_prod_assum_up [] t2). simpl.
    unfold snoc. now rewrite app_context_assoc.
  - simpl. rewrite IHt3.
    rewrite (IHt3 ([] ,, vdef _ _ _ _)).
    destruct (decompose_prod_assum_up [] t3). simpl.
    unfold snoc. now rewrite app_context_assoc.
Qed.

Lemma strip_up_idem t : strip_up (strip_up t) = strip_up t.
Proof. induction t; cbn; auto. Qed.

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
  | Some (InductiveDecl mib) =>
      (* Recursive definitions also require a completed block. In particular,
         an unfinished arity must not acquire an eliminator through [tFix]. *)
      ReflectEq.eqb mib.(ind_finite) r &&
      forallb (fun idecl => is_allowed_ind_elimination idecl.(ind_kelim) sSProp)
        mib.(ind_bodies)
  | _ => false
  end.

(** A record with definitional eta: one constructor, no indices, and every
    field exposed as a projection.  These are the first and fourth conditions
    [on_projections] records, stated so that they hold of a constructor with
    NO fields too, which is eta for unit.  Eta and the restrictions on
    matching and on recursion are all keyed on this, since those restrictions
    exist for the sake of eta.  See [TO_REVIEW.md] for the ruling and for the
    one divergence from Lean it leaves open. *)
Definition eta_record (idecl : one_inductive_body) : bool :=
  match idecl.(ind_ctors), idecl.(ind_indices) with
  | [cdecl], [] =>
      Nat.eqb #|idecl.(ind_projs)| (context_assumptions cdecl.(cstr_args))
  | _, _ => false
  end.

(** No body of the block is such a record.  A match or a fixpoint on one is
    ruled out: record eta makes it convertible to the same computation on the
    constructor, and a weak head machine that does not eta expand a stuck
    scrutinee could not see that conversion.  See [case_side_conditions]. *)
Definition check_no_projections
  (lookup: kername -> option global_decl) ind :=
  match lookup ind with
  | Some (InductiveDecl mib) =>
      forallb (fun idecl => negb (eta_record idecl)) mib.(ind_bodies)
  | _ => false
  end.

Definition check_one_fix (d : def sort term) :=
  let '{| dname := na;
         dtype := ty;
         dbody := b;
         rarg := arg |} := d in
  (* The lifts are stripped along the telescope: raising a definition
     ([up_def]) lifts its whole type, and a codomain may be lifted too. *)
  let '(ctx, ty) := decompose_prod_assum_up [] ty in
  match nth_error (List.rev (smash_context [] ctx)) arg with
  | Some argd =>
    (* An inductive type is a fully applied NODE, so this is a match on the
       argument's type and no longer a decomposition of an application.  The
       lifts at its head are stripped too. *)
    match destInd (strip_up argd.(decl_type)) with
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

Definition check_one_cofix (d : def sort term) :=
  let '{| dname := na;
         dtype := ty;
         dbody := b;
         rarg := arg |} := d in
  let '(ctx, ty) := decompose_prod_assum_up [] ty in
  (* As in [check_one_fix]: the root lifts are stripped, and the conclusion is a node, so it is matched, once
     the lifts at its head are stripped. *)
  match destInd (strip_up ty) with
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

(** ** The arguments of a saturated node, and the type it gets

    A [tInd] and a [tConstruct] node are FULLY APPLIED, and the declaration is
    what supplies the telescope their arguments instantiate.  That is why those
    arguments carry no annotation: the telescope, and hence the type of the
    node, is a function of the node, which is all the annotation was for.  The
    typing rules therefore ask for a [ctx_inst] against the telescopes below,
    and the congruences of [cumulSpec0] compare two argument lists against the
    same one with [cumul_ctx_inst].

    Both are written as CONTEXTS, innermost declaration first, and the walking
    relations take [List.rev] of them, exactly as [ctx_inst] is used elsewhere. *)

(** The arguments of [tInd ind u args] are the parameters and the indices. *)
Definition ind_telescope mdecl (idecl : one_inductive_body) u : context :=
  subst_instance u (mdecl.(ind_params) ,,, idecl.(ind_indices) : context).

(** The arguments of [tConstruct ind k u args] are the parameters and the
    constructor's own arguments.  Nothing substitutes the block's inductives
    away: a constructor argument NAMES them, and by the time a constructor node
    is typed its block is declared.  [ind] stays in the interface, although the
    body no longer reads it, because every rule and lemma that speaks of a
    constructor's telescope has it at hand, exactly as [type_of_constructor]
    keeps it. *)
Definition cstr_telescope (ind : inductive) mdecl (cdecl : constructor_body) u
    : context :=
  subst_instance u mdecl.(ind_params) ,,, subst_instance u cdecl.(cstr_args).

(** The indices of the type of [tConstruct ind k u args]: the declared indices
    at [u], under the substitution the arguments make.  That substitution is a
    FUNCTION of the arguments, which is what unicity of typing needs, and it is
    the one [expand_lets] already expresses: a let of the telescope consumes no
    argument and contributes its own body, so the lets are expanded first and
    the [context_assumptions] many arguments are then substituted in reverse.
    [case_branch_type_gen] computes a branch's indices the same way, over the
    parameters alone, which is the same walk stopped one telescope earlier. *)
Definition cstr_node_indices ind mdecl cdecl u (args : list term) : list term :=
  map (fun t => subst0 (List.rev args)
                  (expand_lets (cstr_telescope ind mdecl cdecl u) t))
      (subst_instance u cdecl.(cstr_indices)).

(** The type of [tConstruct ind k u args]: the declared conclusion, whose
    parameters are the arguments that instantiated [ind_params] and whose
    indices are the above.  It is spelled out rather than obtained by
    substituting into [cstr_concl], so that the instance is syntactically [u]
    and not [subst_instance u (abstract_ind_instance mdecl)]. *)
Definition cstr_node_type ind mdecl cdecl u (args : list term) : term :=
  tInd ind u
    (firstn (context_assumptions mdecl.(ind_params)) args
     ++ cstr_node_indices ind mdecl cdecl u args).

Variant case_side_conditions `{checker_flags} wf_local_fun typing Σ Γ ci p ps mdecl idecl indices predctx :=
| case_side_info
    (eq_npars : mdecl.(ind_npars) = ci.(ci_npar))
    (wf_pred : wf_predicate mdecl idecl p)
    (cons : consistent_instance_ext Σ (ind_universes mdecl) p.(puinst))
    (wf_pctx : wf_local_fun Σ (Γ ,,, predctx))
    (* The predicate context is fixed, it is only used as a cache for information from the
      global environment *)
    (conv_pctx : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl))
    (allowed_elim : is_allowed_ind_elimination idecl.(ind_kelim) ps)
    (elim_relevance : isSortRel ps ci.(ci_relevance))
    (ind_inst : ctx_inst (typing Σ) Γ (p.(pparams) ++ indices)
                         (List.rev (ind_telescope mdecl idecl p.(puinst))))
    (not_cofinite : isCoFinite mdecl.(ind_finite) = false)
    (* No match on a record.  Record eta relates [x] to the constructor
       applied to its projections, so a match on a stuck [x] is convertible
       to its branch instantiated with those projections, which weak head
       reduction does not compute.  The branch on the projections is always
       available instead, and for a record with no fields the branch takes
       no arguments, so its body is. *)
    (no_eta : eta_record idecl = false)
    (* The indices are part of the syntax of the match, as for Lean's
       recursors, and they are the ones the scrutinee is typed at. *)
    (indices_eq : p.(pindices) = indices)
    (* The predicate's sort is likewise on the node, so [type_Case] quantifies
       nothing it speaks about. *)
    (sort_eq : p.(psort) = ps).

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

(** ** The type of a match, and the eta expansion of a record

    Both are applications with no declaration to store them in, so their
    annotations are COMPUTED by [app_spine] from the telescope they walk. *)

(** The motive of a match abstracts the return type over the predicate context,
    so its type is [it_mkProd_or_LetIn predctx (Sort.super p.(psort)) (tSort
    p.(psort))]: the predicate's own sort is on the node, which is why nothing
    here is quantified. *)
Definition case_motive (predctx : context) (p : predicate term) : term :=
  it_mkLambda_or_LetIn predctx (tSort p.(psort)) (Sort.super p.(psort)) p.(preturn).

(** The type of [tCase ci p c brs]: the motive applied to the indices and the
    scrutinee.  [case_branch_type_gen] computes the same spine for the same
    application under a branch's binders. *)
Definition case_type (predctx : context) (p : predicate term)
    (indices : list term) (c : term) : term :=
  mkApps (case_motive predctx p)
    (app_spine predctx (Sort.super p.(psort)) (tSort p.(psort))
       (indices ++ [c])).

(** The eta expansion of a record value [x] whose type is
    [tInd ind u params]: the record's constructor, FULLY APPLIED to those
    parameters and to the projections of [x].  Each projection node records the
    instance, the parameters and the sort of its instantiated type, and
    substituting the instance is what turns a declared [proj_sort] into that
    sort. *)
Definition record_projections ind mdecl (idecl : one_inductive_body) u
    (params : list term) (x : term) : list term :=
  mapi (fun i pdecl =>
          tProj (mkProjection ind mdecl.(ind_npars) i) u params
            (subst_instance u pdecl.(proj_sort)) x)
       idecl.(ind_projs).

(** [cdecl] is no longer read: the expansion is a constructor node, so nothing
    has to be said about the shape of the constructor's type.  It stays in the
    interface because [cumul_η_record] has it from [declared_constructor].
    With no projections at all this is the constructor applied to the
    parameters alone, which is the right expansion for a record with no
    fields. *)
Definition record_eta ind mdecl idecl (cdecl : constructor_body) u
    (params : list term) (x : term) : term :=
  tConstruct ind 0 u (params ++ record_projections ind mdecl idecl u params x).

(** * Definition of cumulativity and conversion relations *)
Local Unset Elimination Schemes.

Inductive cumulSpec0 {cf : checker_flags} {gc : GuardChecker} 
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

(* Close conversion under a change of type, matching [type_Conv]. *)
| cumul_Cumul : forall t u A B s,
    Σ ;;; Γ ⊢ t ≤s[pb] u : A ->
    typing Σ Γ B (tSort s) ->
    Σ ;;; Γ ⊢ A ≤s[Conv] B : tSort s ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : B

(* Conversion rules. The legacy [pb] index is retained for API compatibility;
   all universe comparisons use equality, including at [Cumul]. *)

(* An inductive type and a constructor are FULLY APPLIED, so their congruences
   compare the arguments too, and they compare them along the telescope the
   declaration gives, which is the very telescope [type_Ind] and
   [type_Construct] instantiate.  That is [cumul_ctx_inst]: the arguments are
   plain terms, each pair compared at the type the telescope prescribes once the
   preceding LEFT arguments are substituted into it, as everywhere in this
   relation, which is indexed by one type.  Inductive cumulativity is excluded,
   so the instances are compared pointwise at [Conv]. *)
| cumul_Ind : forall i u u' args args' mdecl idecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cumul_ctx_inst (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) Γ args args'
      (List.rev (ind_telescope mdecl idecl u)) ->
    (* The node is saturated, so its type is the SORT of the inductive and not
       its arity: nothing applies it any further. *)
    Σ ;;; Γ ⊢ tInd i u args ≤s[pb] tInd i u' args' : tSort (idecl.(ind_sort)@[u])

| cumul_Construct : forall i k u u' args args' mdecl idecl cdecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cumul_ctx_inst (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) Γ args args'
      (List.rev (cstr_telescope i mdecl cdecl u)) ->
    (* The type is the declared conclusion under the substitution the LEFT
       node's arguments make, as for every type this relation is indexed by. *)
    Σ ;;; Γ ⊢ tConstruct i k u args ≤s[pb] tConstruct i k u' args'
         : cstr_node_type i mdecl cdecl u args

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

(* An annotated node's extra fields are DUPLICATED data, so each congruence
   compares them, and it compares them at the very types [type_*] gives them.
   That kills the paranoid premises: a conversion at [tSort s] types both its
   sides at [s], so the conversion that compares a duplicated field is also the
   premise that used to have to be assumed. A stored SORT is compared with
   [compare_sort], not shared: it is duplicated data like any other
   annotation, and a universe instance moves it, so two nodes at equal
   universes carry sorts that are equal and not identical. The conclusion is
   still indexed by ONE type, the one the LEFT node's annotations build, and
   the right node is retyped at it by the rule's conversion boundary.
   [All_decls_alpha_pb] compares a declaration's sort for the same reason.

   A binder ANNOTATION is not shared anywhere: every rule that pairs two
   nodes carrying one compares it with [eq_binder_annot], which is equality
   of the relevance alone.  A name is not data the judgement reads, and
   nothing in the tree can tell two nodes apart by it: [All_decls_alpha_pb]
   relates two declarations whose names only agree that far, and so does
   [eq_term]. Forcing the two names to be identical would make the
   congruence stricter than the relation it is a congruence for. *)
| cumul_App : forall na na' t t' u u' A A' B B' sA sA' sB sB',
    (* Mirrors type_App, which replaced [Σ ;;; Γ |- tProd na A B : tSort s] by
       the two premises it is built from. Here those two become conversions. *)
    eq_binder_annot na na' ->
    (* The right node's sorts are only EQUAL to the left node's, so retyping
       it sorts [A'] and [B'] at ITS annotations, and [cumul_Sort] asks for
       them to be well formed: an equal sort may still mention a level the
       environment does not declare.  [cumul_Sort] carries the same two
       premises for its own two sorts. *)
    compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
    compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
    (* The binder's judgement, as [cumul_Prod] and [cumul_Lambda] carry it.
       [type_App] does not need the binder's RELEVANCE, which is why the typing
       rule has no such premise; but this congruence has to sort the RIGHT
       node's product [tProd na' sA sB A' B'] by [type_Prod] in order to retype
       the right-hand head at it, and [type_Prod] does need it.  It cannot be
       read back off the context either, since [wf_local] stores a
       declaration's sort existentially.  Without this premise the case would
       have to sort the left product by the typing boundary and invert it. *)
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    Σ ;;; Γ ⊢ A ≤s[Conv] A' : tSort sA ->
    Σ ;;; Γ ,, vass na sA A ⊢ B ≤s[Conv] B' : tSort sB ->
    Σ ;;; Γ ⊢ t ≤s[pb] t' : tProd na sA sB A B ->
    Σ ;;; Γ ⊢ u ≤s[Conv] u' : A ->
    Σ ;;; Γ ⊢ tApp na sA sB A B t u ≤s[pb] tApp na' sA' sB' A' B' t' u' : B{0 := u}

| cumul_Lambda : forall na na' ty ty' codom codom' s s' s2 s2' t t',
    eq_binder_annot na na' ->
    compare_sort Σ Conv s s' -> wf_sort Σ s' ->
    compare_sort Σ Conv s2 s2' -> wf_sort Σ s2' ->
    (* mirrors type_Lambda; needed to build wf_local for Γ ,, vass na s ty.
       Sort-pinned at the same [s] as the premise below, as in cumul_Prod. *)
    lift_typing typing Σ Γ (j_vass_s na ty s) ->
    Σ ;;; Γ ⊢ ty ≤s[Conv] ty' : tSort s ->
    (* The codomain is now ON the node, so sorting it is a conversion: that
       both compares the duplicated field and supplies the product sort needed
       to type the right-hand lambda at the left-hand product type. *)
    Σ ;;; Γ ,, vass na s ty ⊢ codom ≤s[Conv] codom' : tSort s2 ->
    Σ ;;; Γ ,, vass na s ty ⊢ t ≤s[Conv] t' : codom ->
    Σ ;;; Γ ⊢ tLambda na s s2 ty codom t ≤s[pb] tLambda na' s' s2' ty' codom' t'
        : tProd na s s2 ty codom

| cumul_Prod : forall na na' a a' b b' s1 s1' s2 s2',
    eq_binder_annot na na' ->
    compare_sort Σ Conv s1 s1' -> wf_sort Σ s1' ->
    compare_sort Σ Conv s2 s2' -> wf_sort Σ s2' ->
    (* mirrors type_Prod: pins isSortRel s1 na.(binder_relevance) *)
    lift_typing typing Σ Γ (j_vass_s na a s1) ->
    Σ ;;; Γ ⊢ a ≤s[Conv] a' : tSort s1 ->
    Σ ;;; Γ ,, vass na s1 a ⊢ b ≤s[pb] b' : tSort s2 ->
    Σ ;;; Γ ⊢ tProd na s1 s2 a b ≤s[pb] tProd na' s1' s2' a' b'
        : tSort (Sort.sort_of_product s1 s2)

| cumul_LetIn : forall na na' t t' ty ty' codom codom' s s' s2 u u',
    eq_binder_annot na na' ->
    compare_sort Σ Conv s s' -> wf_sort Σ s' ->
    (* mirrors type_LetIn; needed to build wf_local for Γ ,, vdef na s t ty.
       Sort-pinned at the same [s] as the premise below (there is no j_vdef_s,
       hence the explicit Judge). *)
    lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
    Σ ;;; Γ ⊢ t ≤s[Conv] t' : ty ->
    Σ ;;; Γ ⊢ ty ≤s[Conv] ty' : tSort s ->
    (* As at [cumul_Lambda]: the type of the let's body is on the node. *)
    Σ ;;; Γ ,, vdef na s t ty ⊢ codom ≤s[Conv] codom' : tSort s2 ->
    Σ ;;; Γ ,, vdef na s t ty ⊢ u ≤s[Conv] u' : codom ->
    (* type_LetIn types a let by its ZETA REDUCT, so this conclusion does too. *)
    Σ ;;; Γ ⊢ tLetIn na s t ty u codom ≤s[pb] tLetIn na' s' t' ty' u' codom'
        : codom{0 := t}

| cumul_Case : forall ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
    let ptm' := case_motive predctx' p' in
    (* mirrors type_Case: without these, mdecl/idecl -- hence predctx, ptm and
       the type in the conclusion -- are arbitrary, and brs is never typed. *)
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    (* The motive and application annotations store this sort on each side.
       Comparing the return terms does not itself compare these annotations. *)
    compare_sort Σ Conv ps ps' ->
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p ps mdecl idecl ptm brs ->
    typing Σ Γ (case_type predctx p indices c) (tSort ps) ->
    (* The right predicate's side conditions and branch typings let the
       presupposition proof rebuild [type_Case] on that side. Scrutinee
       retyping and conversion of the result type remain separate
       obligations. *)
    typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps') ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
    (* The explicit arguments are compared along the DECLARED telescope, at
       the predicate's own instance, which is the same walk the side
       conditions' [ctx_inst] makes. *)
    cumul_predicate (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A)
      (compare_universe Σ Conv) Γ p p'
      (List.rev (ind_telescope mdecl idecl p.(puinst))) ps ->
    Σ ;;; Γ ⊢ c ≤s[Conv] c' : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
    cumul_branches (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) Γ p brs brs' typs ->
    (* Dependent motives make the right case's type depend simultaneously on
       the right predicate, indices and scrutinee.  Carry the endpoint at the
       common result type, as the cofix-case rule does for its reduct. *)
    typing Σ Γ (tCase ci p' c' brs') (case_type predctx p indices c) ->
    Σ ;;; Γ ⊢ tCase ci p c brs ≤s[pb] tCase ci p' c' brs' : case_type predctx p indices c

| cumul_Proj : forall p c c' u u' mdecl idecl cdecl pdecl args args' s s',
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    compare_sort Σ Conv s s' -> wf_sort Σ s' ->
    (* The scrutinee's universe INSTANCE is on the node, so it is duplicated
       data like the sorts and the parameters, and it is compared.  Each side's
       consistency is carried, as [cumul_Ind] and [cumul_Const] carry it and
       for the same reason: an instance comparison gives declaredness of
       neither side, and retyping the right node reaches its scrutinee's type
       by [cumul_Ind], which asks for both. *)
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    #|args| = ind_npars mdecl ->
    (* Sorting the instantiated projection type supports substitution
       congruence and the final [type_Conv] on the right-hand projection. *)
    typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ->
    (* The parameters are ON the node, so they are duplicated data: the two
       lists are walked along the inductive's declared parameters, at the
       instance the node records.  They are plain terms, since they are the
       arguments of the fully applied [tInd] the scrutinee's type is. *)
    cumul_ctx_inst (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) Γ args args'
      (List.rev (subst_instance u (ind_params mdecl : context))) ->
    Σ ;;; Γ ⊢ c ≤s[Conv] c' : tInd p.(proj_ind) u args ->
    compare_sort Σ Conv (subst_instance_sort u pdecl.(proj_sort)) s ->
    Σ ;;; Γ ⊢ tProj p u args s c ≤s[pb] tProj p u' args' s' c'
        : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]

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
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A )
      (compare_sort Σ Conv) Γ mfix mfix' ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix') ->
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
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A)
      (compare_sort Σ Conv) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tCoFix mfix idx ≤s[pb] tCoFix mfix' idx : decl.(dtype)

(* The congruence on primitive values.  Both values are typed, as in every
   other congruence, and the conclusion is indexed by the left value's type. *)
| cumul_Prim : forall p p' prim_ty cdecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
    declared_constant Σ prim_ty cdecl ->
    primitive_invariants (prim_val_tag p) cdecl ->
    primitive_typing_hyps typing Σ Γ p ->
    primitive_typing_hyps typing Σ Γ p' ->
    cumul_prims (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) (compare_universe Σ Conv) Γ p p' ->
    Σ ;;; Γ ⊢ tPrim p ≤s[pb] tPrim p' : prim_type p prim_ty

(** Reductions *)

(** Beta red *)
| cumul_beta : forall na A t a B sA sB na' A' B' sA' sB',
    (* Mirrors type_Lambda and type_App on the redex: both the lambda and the
       application node record the domain, its sort, the codomain and its sort,
       and all four premises below are premises of those two rules. *)
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
    typing Σ (Γ ,, vass na sA A) t B ->
    typing Σ Γ a A ->
    (* The lambda need only have the node's stored product as a type; its own
       annotations may differ from the node's, e.g. by lift placement. *)
    typing Σ Γ (tLambda na' sA' sB' A' B' t) (tProd na sA sB A B) ->
    Σ ;;; Γ ⊢ tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a ≤s[pb] t {0 := a}
        : B {0 := a}

(** Let *)
| cumul_zeta : forall na A t a B sA sB,
    (* mirrors type_LetIn: the definition [a] must be in scope in the body's
       context, so this is j_vdef/vdef, not j_vass/vass (which was a verbatim
       copy of cumul_beta's premises).  [sA] is the sort of the let's TYPE,
       which the node records; the sort of the body's type is not on the node,
       so it stays quantified. *)
    lift_typing typing Σ Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
    typing Σ (Γ ,, vdef na sA a A) t B ->
    (* As at [cumul_beta]: the sort of the body's type, which is what
       [type_LetIn] plus one [type_Conv] needs to retype the redex. *)
    typing Σ (Γ ,, vdef na sA a A) B (tSort sB) ->
    Σ ;;; Γ ⊢ tLetIn na sA a A t B ≤s[pb] t {0 := a} : B {0 := a}

| cumul_rel i body decl :
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    nth_error Γ i = Some decl ->
    decl.(decl_body) = Some body ->
    Σ ;;; Γ ⊢ tRel i ≤s[pb] lift0 (S i) body : lift0 (S i) decl.(decl_type)

(** iota red for relevant types *)
| cumul_iota_rel : forall ci mdecl idecl cdecl c u args p ps brs br indices,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    (* The branch is instantiated at the predicate's universe instance.
       Compare it with the constructor's stored instance before identifying
       the constructor in the branch result with the actual scrutinee. *)
    cmp_universe_instance (compare_universe Σ Conv) u p.(puinst) ->
    (* The DECLARED relevance, beside the relevance of the scrutinee's type
       below.  [is_relevant] gives a sort the type inhabits; recovering the
       declaration's own sort from it needs the arity spine, which is not
       available this early.  Both reduction machines carry the declared
       relevance already, and having it here also makes this rule and
       [cumul_iota_irrel] syntactically exclusive. *)
    idecl.(ind_relevance) = Relevant ->
    typing Σ Γ (tConstruct ci.(ci_ind) c u args)
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    is_relevant typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    (* The reduct substitutes the constructor's arguments into the branch, and a
       branch is typed at the PREDICATE's instance and parameters.  The
       scrutinee's typing supplies the walk over those arguments only at the
       node's OWN instance [u], and relating the two is injectivity of a [tInd]
       node, which is Property 1.  So the walk at the predicate's instance is a
       premise here, exactly as [case_side_conditions] carries [ind_inst] for
       the predicate's own arguments, and so is the equation saying that the
       constructor node's declared type at that instance IS the type the
       scrutinee is used at: that equation is what splits [args] into the
       predicate's parameters and pins the indices the motive is applied to.
       Together they are what makes this rule's conversion boundary provable without
       normalization. *)
    nth_error idecl.(ind_ctors) c = Some cdecl ->
    ctx_inst (typing Σ) Γ args
      (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
    cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
      = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
    (* mirrors type_Case: the branches were otherwise never typed *)
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ) typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ) typing Σ Γ ci p ps mdecl idecl ptm brs ->
    typing Σ Γ (case_type predctx p indices (tConstruct ci.(ci_ind) c u args)) (tSort ps) ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    (* The constructor is a NODE, so its arguments are read off the scrutinee
       instead of decomposing a spine, and [iota_red] takes them as they are. *)
    Σ ;;; Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) c u args) brs
        ≤s[pb] iota_red ci.(ci_npar) p args br
      : case_type predctx p indices (tConstruct ci.(ci_ind) c u args)

(** iota red for irrelevant types *)
(** following the paper https://nantes-universite.hal.science/hal-05688985/ *)
(** we just check that the return type of the match and the type of the (unique) branch coincide *)
| cumul_iota_irrel : forall ci mdecl idecl cdecl indices c p ps brs br s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    (* The declared relevance fixes the inductive's sort to [sSProp]. *)
    idecl.(ind_relevance) = Irrelevant ->
    (* Require singleton elimination into every sort: [make_projections]
       matches on the scrutinee at each constructor field's type. Irrelevance
       of the scrutinee alone does not permit these eliminations. *)
    (forall s', is_allowed_ind_elimination idecl.(ind_kelim) s') ->
    (* This reconstruction uses irrelevant projections for every field.
       Index-determined data fields permit large elimination, but are not
       reconstructed by this reduction rule. *)
    constructor_fields_are_proofs cdecl = true ->
    typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    is_irrelevant typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    (* mirrors type_Case, as for cumul_iota_rel *)
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ) typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ) typing Σ Γ ci p ps mdecl idecl ptm brs ->
    typing Σ Γ (case_type predctx p indices c) (tSort ps) ->
    nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    (* The reduction guard compares the return and branch types at [Conv],
       independently of the conclusion's comparison mode. *)
    Σ ;;; Γ ,,, cbty.1 ⊢ lift0 #|cbty.1| (case_type predctx p indices c)
        ≤s[Conv] cbty.2 : tSort s ->
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    (* Emit one projection per assumption, including in contexts with lets.
       Reverse the projections from context order to constructor-argument
       order because [iota_red] reverses its input before substitution. *)
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices) p.(puinst)
                        p.(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1
                        cbty.1) in
    (* 0, not ci_npar: [get_proj c] is the branch's arguments alone, with no
       parameters in front to skip, unlike cumul_iota_rel's [args]. *)
    Σ ;;; Γ ⊢ tCase ci p c brs ≤s[pb] iota_red 0 p (get_proj c) br
      : case_type predctx p indices c

(** Fix unfolding, with guard *)
| cumul_fix : forall mfix idx args narg fn arg Targ T,
    (* Unfold only when the structural argument's type is relevant; the
       result type of the fixpoint application does not determine whether
       recursion may proceed. *)
    typing Σ Γ (mkApps (tFix mfix idx) args) T ->
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg (map aa_arg args) = true ->
    nth_error args narg = Some arg ->
    typing Σ Γ arg.(aa_arg) Targ ->
    is_relevant typing Σ Γ Targ ->
    Σ ;;; Γ ⊢ mkApps (tFix mfix idx) args ≤s[pb] mkApps fn args : T

(* Case analysis forbids CoFinite scrutinees, while cofixpoints return
   CoFinite families. Thus there is no cofix-case reduction rule. *)

(** CoFix-proj unfolding *)
(* The projection node's own annotations are untouched by the unfolding: the
   cofixpoint and its unfolding have the same type, so the scrutinee's
   parameters and the sort of the projected type are the same on both sides. *)
| cumul_cofix_proj : forall p u pars s mfix idx args narg fn T,
    typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
    typing Σ Γ (tProj p u pars s (mkApps fn args)) T ->
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ ⊢ tProj p u pars s (mkApps (tCoFix mfix idx) args)
        ≤s[pb] tProj p u pars s (mkApps fn args) : T

(** Constant unfolding *)
| cumul_delta : forall c decl body (isdecl : declared_constant Σ c decl) u,
    typing Σ Γ (tConst c u) (decl.(cst_type)@[u]) ->
    decl.(cst_body) = Some body ->
    Σ ;;; Γ ⊢ tConst c u ≤s[pb] body@[u] : decl.(cst_type)@[u]

(** Proj *)
(* [u] is the instance the projection node records and [u'] the one the
   constructor carries; the scrutinee is typed at the former through a
   conversion, so the two need not be syntactically equal. *)
| cumul_proj : forall p u pars s mdecl idecl cdecl pdecl args u' arg T,
    typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
    typing Σ Γ arg T ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    (* As at [cumul_iota_rel].  The projected field's type is read off the
       PROJECTION node's instance and parameters, while the scrutinee's typing
       supplies the constructor's walk at its own instance [u'].  The walk at
       [u], and the equation that the node's declared type is the scrutinee's
       type, therefore stand in for injectivity. *)
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    ctx_inst (typing Σ) Γ args
      (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
    cstr_node_type p.(proj_ind) mdecl cdecl u args = tInd p.(proj_ind) u pars ->
    Σ ;;; Γ ⊢ tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)
        ≤s[pb] arg : T

(** Lean's quotient reductions.  [Quot.lift f h (Quot.mk r a) args ⇝ f a args]
    and [Quot.ind h (Quot.mk r a) args ⇝ h a args].  The redex is an
    application spine whose head is the constant the environment declares
    with the kind [QuotLift] (resp. [QuotInd]); the kind, not the name, keys
    the rule, and the declaration is a premise because the conclusion mentions
    it.  As at [cumul_fix] the redex is typed as a whole, and as at
    [cumul_proj] so is the reduct: the reduct's annotation on [a] is only
    constrained to carry [a], and its typing at the same type stands in for
    the injectivity that reading the spine's instantiated schema would need.
    The six (resp. five) leading nodes are the schema's binders; the node of
    [Quot.mk r a] must be a spine with that head and three nodes.  As at
    [cumul_fix] the node that is matched must be relevant: an irrelevant
    [Quot.mk r a] is convertible to any other proof of its type, so the
    reduction would not be stable under conversion of the redex, and the
    normal forms would have no way to decide it; this restricts Lean, whose
    [Quot] in [Prop] reduces too.  At [Quot.lift] the stored codomain sort of
    the node [a] of [Quot.mk r a] must not be propositional: a model that reads the
    annotations without the injectivity of products, the set model of
    [setmodel/], interprets a node whose stored codomain is propositional as a
    proof, and would lose [a].  Lean ignores annotations, and this restricts it
    only on ill-annotated spines. *)
| cumul_quot_lift : forall lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T,
    declared_constant Σ lift decl ->
    decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' ->
    decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
    fa.(aa_arg) = m3.(aa_arg) ->
    Sort.is_propositional m3.(aa_scod) = false ->
    typing Σ Γ n6.(aa_arg) Tq ->
    is_relevant typing Σ Γ Tq ->
    typing Σ Γ (mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) T ->
    typing Σ Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
    Σ ;;; Γ ⊢ mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)
        ≤s[pb] mkApps n4.(aa_arg) (fa :: args) : T

| cumul_quot_ind : forall ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T,
    declared_constant Σ ind decl ->
    decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' ->
    decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
    fa.(aa_arg) = m3.(aa_arg) ->
    typing Σ Γ n5.(aa_arg) Tq ->
    is_relevant typing Σ Γ Tq ->
    typing Σ Γ (mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args)) T ->
    typing Σ Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
    Σ ;;; Γ ⊢ mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args)
        ≤s[pb] mkApps n4.(aa_arg) (fa :: args) : T

(** Proof Irrelveance *)
| cumul_PI : forall t u A,
    typing Σ Γ t A ->
    typing Σ Γ u A ->
    is_irrelevant typing Σ Γ A ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : A

(** η for functions *)
| cumul_η_fun : forall na t u A B sA sB,
    (* logrel-mltt's η-eq carries the domain judgement `Γ ⊢ F`; recovering it
       from the tProd typing below would need inversion.  The codomain's sort is
       on the product node, so sorting the codomain is a premise here too. *)
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
    typing Σ Γ t (tProd na sA sB A B) ->
    typing Σ Γ u (tProd na sA sB A B) ->
    (* Under the binder the product's domain and codomain are lifted, and the
       application node records them: [(lift 1 1 B){0 := tRel 0}] is [B], which
       is the type the two applications are compared at. *)
    Σ ;;; Γ ,, vass na sA A
      ⊢ tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)
      ≤s[Conv] tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0) : B ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : tProd na sA sB A B

(** η for records *)
| cumul_η_record : forall t u ind mdecl idecl cdecl univ args,
    (* Keyed on the inductive being a record, not on a projection existing,
       so that a record with NO fields is covered: eta for unit. *)
    declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
    eta_record idecl = true ->
    typing Σ Γ t (tInd ind univ args) ->
    typing Σ Γ u (tInd ind univ args) ->
    (* Each eta expansion is a constructor NODE: the record's constructor
       applied to the parameters of the scrutinee's type and to the projections
       of the side it expands, with nothing left to apply. *)
    Σ ;;; Γ ⊢ record_eta ind mdecl idecl cdecl univ args t
         ≤s[Conv] record_eta ind mdecl idecl cdecl univ args u
         : tInd ind univ args ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : tInd ind univ args

(** Explicit universe lifts (TO_REVIEW 1.12).  They come last so that proofs
    by induction keep their case order. *)

(* Mirrors of [type_Raise] and [type_Lower], as [cumul_Cumul] mirrors
   [type_Conv]. *)
| cumul_Raise : forall t u A s s',
    Σ ;;; Γ ⊢ t ≤s[pb] u : A ->
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : tUp s s' A

| cumul_Lower : forall t u A s s',
    Σ ;;; Γ ⊢ t ≤s[pb] u : tUp s s' A ->
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : A

(* Congruence; the sorts are duplicated data, compared as in [cumul_Prod].
   The right node's [leq_sort] is carried, as [cumul_Const] carries
   [consistent_instance_ext]. *)
| cumul_Up : forall A A' s s' t t',
    wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ t -> wf_sort Σ t' ->
    compare_sort Σ Conv s t -> compare_sort Σ Conv s' t' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    leq_sort (global_ext_constraints Σ) t t' ->
    Σ ;;; Γ ⊢ A ≤s[Conv] A' : tSort s ->
    Σ ;;; Γ ⊢ tUp s s' A ≤s[pb] tUp t t' A' : tSort s'

(* A lift between equal sorts is the identity. *)
| cumul_up_refl : forall A s s',
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' -> compare_sort Σ Conv s s' ->
    Σ ;;; Γ ⊢ tUp s s' A ≤s[pb] A : tSort s'

(* Lifts compose. *)
| cumul_up_up : forall A s s' s'',
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' -> wf_sort Σ s'' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    leq_sort (global_ext_constraints Σ) s' s'' ->
    Σ ;;; Γ ⊢ tUp s' s'' (tUp s s' A) ≤s[pb] tUp s s'' A : tSort s''

(* A lift on a product goes into the codomain only. *)
| cumul_up_Prod : forall na A B sA sB s',
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA sB) s' ->
    Σ ;;; Γ ⊢ tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B)
        ≤s[pb] tProd na sA s' A (tUp sB s' B) : tSort s'

(* A lift on a product domain moves to the root of the code (Assaf, "A
   Calculus of Constructions with Explicit Subtyping", TYPES 2014, reflecting
   equality: [Π x : ↑A. B ≡ ↑(Π x : A. B)]).  The codomain is typed in both
   binder contexts. *)
| cumul_up_dom : forall na A B s1 s1' s2,
    lift_typing typing Σ Γ (j_vass_s na A s1) ->
    typing Σ (Γ ,, vass na s1 A) B (tSort s2) ->
    typing Σ (Γ ,, vass na s1' (tUp s1 s1' A)) B (tSort s2) ->
    wf_sort Σ s1' -> wf_sort Σ (Sort.sort_of_product s1' s2) ->
    leq_sort (global_ext_constraints Σ) s1 s1' ->
    Σ ;;; Γ ⊢ tProd na s1' s2 (tUp s1 s1' A) B
        ≤s[pb] tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 A B)
        : tSort (Sort.sort_of_product s1' s2)


(* A lift on the return of a match moves out of the match (TO_REVIEW note
   37): the match whose predicate returns [tUp s s' P] at [psort = s'] is
   convertible with the match returning [P] at [s], at any type both have.
   The branches are the same terms. *)
| cumul_case_up : forall ci p c brs s' T,
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) p.(psort) s' ->
    typing Σ Γ (tCase ci (lift_predicate p s') c brs) T ->
    typing Σ Γ (tCase ci p c brs) T ->
    Σ ;;; Γ ⊢ tCase ci (lift_predicate p s') c brs ≤s[pb] tCase ci p c brs : T

(* The same for the types of a block (TO_REVIEW note 37): a block whose types
   are convertible with lifts of the types of another block with the same
   bodies is convertible with it, at any type both have. *)
| cumul_fix_up : forall mfix mfix' idx T,
    typing Σ Γ (tFix mfix' idx) T ->
    typing Σ Γ (tFix mfix idx) T ->
    cumul_mfixpoint_up (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A)
      (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tFix mfix' idx ≤s[pb] tFix mfix idx : T

| cumul_cofix_up : forall mfix mfix' idx T,
    typing Σ Γ (tCoFix mfix' idx) T ->
    typing Σ Γ (tCoFix mfix idx) T ->
    cumul_mfixpoint_up (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A)
      (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tCoFix mfix' idx ≤s[pb] tCoFix mfix idx : T

where " Σ ;;; Γ ⊢ t ≤s[ pb ] u : A" := (@cumulSpec0 _ _ _ Σ Γ pb t u A) : type_scope.
Derive Signature for cumulSpec0.

Definition convSpec `{checker_flags} {gc : GuardChecker} typing (Σ : global_env_ext) Γ := cumulSpec0 typing Σ Γ Conv.
Definition cumulSpec `{checker_flags} {gc : GuardChecker} typing (Σ : global_env_ext) Γ := cumulSpec0 typing Σ Γ Conv.

Include PCUICConversion.

Module PCUICConversionParSpec <: EnvironmentTyping.ConversionParSig PCUICTerm PCUICEnvironment PCUICTermUtils PCUICEnvTyping.
  Definition guard_checker := GuardChecker.
  Definition cumul_gen := @cumulSpec0.
End PCUICConversionParSpec.


(** A typed context relation compares the two declarations' recorded sorts,
    and it compares them with the same [compare_sort] the congruences use. *)
Abbreviation cmp_decl_sort := (fun (Σ : global_env_ext) => compare_sort Σ Conv) (only parsing).

Notation " Σ ⊢ Γ ≤s[ pb ] Δ " := (@cumul_pb_context _ cmp_decl_sort pb Σ Γ Δ) (at level 50, Γ, Δ at next level) : type_scope.
Notation " Σ ⊢ Γ ≤s Δ " := (@cumul_pb_context _ cmp_decl_sort Cumul Σ Γ Δ) (at level 50, Γ, Δ at next level) : type_scope.
Notation " Σ ⊢ Γ =s Δ " := (@cumul_pb_context _ cmp_decl_sort Conv Σ Γ Δ) (at level 50, Γ, Δ at next level) : type_scope.

Lemma cumul_spec_refl {cf:checker_flags} {gc : GuardChecker} typing Σ Γ pb t T : typing Σ Γ t T -> cumulSpec0 typing Σ Γ pb t t T.
Proof. intro; constructor 3; eauto. Qed.

(* [cumulSpec0_ind_all] supplies each direct recursive premise with its
   induction hypothesis and pairs them under nested relations. Constructor
   hypotheses follow declaration order. Use [convSpec0_ind_all] for [Conv]
   and [cumulSpec0_rect] when the motive depends on the derivation. *)

Section CumulSpec0IndAll.
  Context {cf : checker_flags} {gc : GuardChecker}.
  Context (typing : forall (Σ : global_env_ext) (Γ : context),
              term -> term -> Type).
  Context (Σ : global_env_ext).
  Context (P : context -> conv_pb -> term -> term -> term -> Type).

  (* [cumulS] : the relation itself.  [cumulP pb] : the conjoined relation,
     of type [context -> term -> term -> term -> Type], as expected by
     [cumul_predicate] / [cumul_branches] / [cumul_mfixpoint]. *)
  Abbreviation cumulS Δ pb t u A := (@cumulSpec0 cf gc typing Σ Δ pb t u A).
  Abbreviation cumulP pb :=
    (fun Δ t u A => ((@cumulSpec0 cf gc typing Σ Δ pb t u A) × (P Δ pb t u A))%type).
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
    (forall Γ pb i u u' args args' mdecl idecl,
        wfl Γ ->
        declared_inductive Σ i mdecl idecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        cumul_ctx_inst (cumulP Conv) Γ args args'
          (List.rev (ind_telescope mdecl idecl u)) ->
        P Γ pb (tInd i u args) (tInd i u' args')
               (tSort (idecl.(ind_sort)@[u]))) ->

    (* 6. cumul_Construct *)
    (forall Γ pb i k u u' args args' mdecl idecl cdecl,
        wfl Γ ->
        declared_constructor Σ (i, k) mdecl idecl cdecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        cumul_ctx_inst (cumulP Conv) Γ args args'
          (List.rev (cstr_telescope i mdecl cdecl u)) ->
        P Γ pb (tConstruct i k u args) (tConstruct i k u' args')
               (cstr_node_type i mdecl cdecl u args)) ->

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
    (forall Γ pb na na' t t' u u' A A' B B' sA sA' sB sB',
        eq_binder_annot na na' ->
        compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
        compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
        lift_typing typing Σ Γ (j_vass_s na A sA) ->
        cumulS Γ Conv A A' (tSort sA) -> P Γ Conv A A' (tSort sA) ->
        cumulS (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
        P (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
        cumulS Γ pb t t' (tProd na sA sB A B) ->
        P Γ pb t t' (tProd na sA sB A B) ->
        cumulS Γ Conv u u' A -> P Γ Conv u u' A ->
        P Γ pb (tApp na sA sB A B t u) (tApp na' sA' sB' A' B' t' u') (B {0 := u})) ->

    (* 10. cumul_Lambda *)
    (forall Γ pb na na' ty ty' codom codom' s s' s2 s2' t t',
        eq_binder_annot na na' ->
        compare_sort Σ Conv s s' -> wf_sort Σ s' ->
        compare_sort Σ Conv s2 s2' -> wf_sort Σ s2' ->
        lift_typing typing Σ Γ (j_vass_s na ty s) ->
        cumulS Γ Conv ty ty' (tSort s) -> P Γ Conv ty ty' (tSort s) ->
        cumulS (Γ ,, vass na s ty) Conv codom codom' (tSort s2) ->
        P (Γ ,, vass na s ty) Conv codom codom' (tSort s2) ->
        cumulS (Γ ,, vass na s ty) Conv t t' codom ->
        P (Γ ,, vass na s ty) Conv t t' codom ->
        P Γ pb (tLambda na s s2 ty codom t) (tLambda na' s' s2' ty' codom' t')
               (tProd na s s2 ty codom)) ->

    (* 11. cumul_Prod *)
    (forall Γ pb na na' a a' b b' s1 s1' s2 s2',
        eq_binder_annot na na' ->
        compare_sort Σ Conv s1 s1' -> wf_sort Σ s1' ->
        compare_sort Σ Conv s2 s2' -> wf_sort Σ s2' ->
        lift_typing typing Σ Γ (j_vass_s na a s1) ->
        cumulS Γ Conv a a' (tSort s1) -> P Γ Conv a a' (tSort s1) ->
        cumulS (Γ ,, vass na s1 a) pb b b' (tSort s2) ->
        P (Γ ,, vass na s1 a) pb b b' (tSort s2) ->
        P Γ pb (tProd na s1 s2 a b) (tProd na' s1' s2' a' b')
               (tSort (Sort.sort_of_product s1 s2))) ->

    (* 12. cumul_LetIn *)
    (forall Γ pb na na' t t' ty ty' codom codom' s s' s2 u u',
        eq_binder_annot na na' -> compare_sort Σ Conv s s' -> wf_sort Σ s' ->
        lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
        cumulS Γ Conv t t' ty -> P Γ Conv t t' ty ->
        cumulS Γ Conv ty ty' (tSort s) -> P Γ Conv ty ty' (tSort s) ->
        cumulS (Γ ,, vdef na s t ty) Conv codom codom' (tSort s2) ->
        P (Γ ,, vdef na s t ty) Conv codom codom' (tSort s2) ->
        cumulS (Γ ,, vdef na s t ty) Conv u u' codom ->
        P (Γ ,, vdef na s t ty) Conv u u' codom ->
        P Γ pb (tLetIn na s t ty u codom) (tLetIn na' s' t' ty' u' codom')
               (codom {0 := t})) ->

    (* 13. cumul_Case *)
    (forall Γ pb ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
        let ptm' := case_motive predctx' p' in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        compare_sort Σ Conv ps ps' ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        typing Σ Γ (case_type predctx p indices c) (tSort ps) ->
        typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps') ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
        cumul_predicate (cumulP Conv) (compare_universe Σ Conv) Γ p p'
          (List.rev (ind_telescope mdecl idecl p.(puinst))) ps ->
        cumulS Γ Conv c c'
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        P Γ Conv c c'
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        cumul_branches (cumulP Conv) Γ p brs brs' typs ->
        typing Σ Γ (tCase ci p' c' brs') (case_type predctx p indices c) ->
        P Γ pb (tCase ci p c brs) (tCase ci p' c' brs')
               (case_type predctx p indices c)) ->

    (* 14. cumul_Proj *)
    (forall Γ pb p c c' u u' mdecl idecl cdecl pdecl args args' s s',
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        compare_sort Σ Conv s s' -> wf_sort Σ s' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        #|args| = ind_npars mdecl ->
        typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
          (tSort s) ->
        cumul_ctx_inst (cumulP Conv) Γ args args'
          (List.rev (subst_instance u (ind_params mdecl : context))) ->
        cumulS Γ Conv c c' (tInd p.(proj_ind) u args) ->
        P Γ Conv c c' (tInd p.(proj_ind) u args) ->
        compare_sort Σ Conv (subst_instance_sort u pdecl.(proj_sort)) s ->
        P Γ pb (tProj p u args s c) (tProj p u' args' s' c')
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
        cumul_mfixpoint (cumulP Conv) (compare_sort Σ Conv) Γ mfix mfix' ->
        All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
        All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix') ->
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
        cumul_mfixpoint (cumulP Conv) (compare_sort Σ Conv) Γ mfix mfix' ->
        P Γ pb (tCoFix mfix idx) (tCoFix mfix' idx) decl.(dtype)) ->

    (* 16b. cumul_Prim *)
    (forall Γ pb p p' prim_ty cdecl,
        wfl Γ ->
        primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
        declared_constant Σ prim_ty cdecl ->
        primitive_invariants (prim_val_tag p) cdecl ->
        primitive_typing_hyps typing Σ Γ p ->
        primitive_typing_hyps typing Σ Γ p' ->
        cumul_prims (cumulP Conv) (compare_universe Σ Conv) Γ p p' ->
        P Γ pb (tPrim p) (tPrim p') (prim_type p prim_ty)) ->

    (* 17. cumul_beta *)
    (forall Γ pb na A t a B sA sB na' A' B' sA' sB',
        lift_typing typing Σ Γ (j_vass_s na A sA) ->
        typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
        typing Σ (Γ ,, vass na sA A) t B ->
        typing Σ Γ a A ->
        typing Σ Γ (tLambda na' sA' sB' A' B' t) (tProd na sA sB A B) ->
        P Γ pb (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a)
               (t {0 := a}) (B {0 := a})) ->

    (* 18. cumul_zeta *)
    (forall Γ pb na A t a B sA sB,
        lift_typing typing Σ Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
        typing Σ (Γ ,, vdef na sA a A) t B ->
        typing Σ (Γ ,, vdef na sA a A) B (tSort sB) ->
        P Γ pb (tLetIn na sA a A t B) (t {0 := a}) (B {0 := a})) ->

    (* 19. cumul_rel *)
    (forall Γ pb i body decl,
        wfl Γ ->
        nth_error Γ i = Some decl ->
        decl.(decl_body) = Some body ->
        P Γ pb (tRel i) (lift0 (S i) body) (lift0 (S i) decl.(decl_type))) ->

    (* 20. cumul_iota_rel *)
    (forall Γ pb ci mdecl idecl cdecl c u args p ps brs br indices,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        cmp_universe_instance (compare_universe Σ Conv) u p.(puinst) ->
        idecl.(ind_relevance) = Relevant ->
        typing Σ Γ (tConstruct ci.(ci_ind) c u args)
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        is_relevant typing Σ Γ
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        nth_error idecl.(ind_ctors) c = Some cdecl ->
        ctx_inst (typing Σ) Γ args
          (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
        cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
          = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        typing Σ Γ
          (case_type predctx p indices (tConstruct ci.(ci_ind) c u args))
          (tSort ps) ->
        nth_error brs c = Some br ->
        #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
        P Γ pb (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
               (iota_red ci.(ci_npar) p args br)
               (case_type predctx p indices
                  (tConstruct ci.(ci_ind) c u args))) ->

    (* 21. cumul_iota_irrel *)
    (forall Γ pb ci mdecl idecl cdecl indices c p ps brs br s,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        idecl.(ind_relevance) = Irrelevant ->
        (forall s', is_allowed_ind_elimination idecl.(ind_kelim) s') ->
        constructor_fields_are_proofs cdecl = true ->
        typing Σ Γ c
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        is_irrelevant typing Σ Γ
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        typing Σ Γ (case_type predctx p indices c) (tSort ps) ->
        nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
        nth_error brs 0 = Some br ->
        let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
        cumulS (Γ ,,, cbty.1) Conv
          (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
        P (Γ ,,, cbty.1) Conv
          (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
        let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
        let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices)
                            p.(puinst) p.(pcontext)
                            (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                            cbty.1 cbty.1) in
        P Γ pb (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
               (case_type predctx p indices c)) ->

    (* 22. cumul_fix *)
    (forall Γ pb mfix idx args narg fn arg Targ T,
        typing Σ Γ (mkApps (tFix mfix idx) args) T ->
        unfold_fix mfix idx = Some (narg, fn) ->
        is_constructor narg (map aa_arg args) = true ->
        nth_error args narg = Some arg ->
        typing Σ Γ arg.(aa_arg) Targ ->
        is_relevant typing Σ Γ Targ ->
        P Γ pb (mkApps (tFix mfix idx) args) (mkApps fn args) T) ->

    (* 23. cumul_cofix_proj *)
    (forall Γ pb p u pars s mfix idx args narg fn T,
        typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
        typing Σ Γ (tProj p u pars s (mkApps fn args)) T ->
        unfold_cofix mfix idx = Some (narg, fn) ->
        P Γ pb (tProj p u pars s (mkApps (tCoFix mfix idx) args))
               (tProj p u pars s (mkApps fn args)) T) ->

    (* 24. cumul_delta *)
    (forall Γ pb c decl body (isdecl : declared_constant Σ c decl) u,
        typing Σ Γ (tConst c u) (decl.(cst_type)@[u]) ->
        decl.(cst_body) = Some body ->
        P Γ pb (tConst c u) (body@[u]) (decl.(cst_type)@[u])) ->

    (* 25. cumul_proj *)
    (forall Γ pb p u pars s mdecl idecl cdecl pdecl args u' arg T,
        typing Σ Γ (tProj p u pars s
                      (tConstruct p.(proj_ind) 0 u' args)) T ->
        typing Σ Γ arg T ->
        nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        ctx_inst (typing Σ) Γ args
          (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
        cstr_node_type p.(proj_ind) mdecl cdecl u args
          = tInd p.(proj_ind) u pars ->
        P Γ pb (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args))
               arg T) ->

    (* 26. cumul_quot_lift *)
    (forall Γ pb lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T,
        declared_constant Σ lift decl ->
        decl.(cst_quot) = Some QuotLift ->
        declared_constant Σ mk decl' ->
        decl'.(cst_quot) = Some QuotMk ->
        n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
        fa.(aa_arg) = m3.(aa_arg) ->
        Sort.is_propositional m3.(aa_scod) = false ->
        typing Σ Γ n6.(aa_arg) Tq ->
        is_relevant typing Σ Γ Tq ->
        typing Σ Γ (mkApps (tConst lift u)
                      (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) T ->
        typing Σ Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
        P Γ pb (mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args))
               (mkApps n4.(aa_arg) (fa :: args)) T) ->

    (* 27. cumul_quot_ind *)
    (forall Γ pb ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T,
        declared_constant Σ ind decl ->
        decl.(cst_quot) = Some QuotInd ->
        declared_constant Σ mk decl' ->
        decl'.(cst_quot) = Some QuotMk ->
        n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
        fa.(aa_arg) = m3.(aa_arg) ->
        typing Σ Γ n5.(aa_arg) Tq ->
        is_relevant typing Σ Γ Tq ->
        typing Σ Γ (mkApps (tConst ind u)
                      (n1 :: n2 :: n3 :: n4 :: n5 :: args)) T ->
        typing Σ Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
        P Γ pb (mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args))
               (mkApps n4.(aa_arg) (fa :: args)) T) ->

    (* 28. cumul_PI *)
    (forall Γ pb t u A,
        typing Σ Γ t A ->
        typing Σ Γ u A ->
        is_irrelevant typing Σ Γ A ->
        P Γ pb t u A) ->

    (* 29. cumul_η_fun *)
    (forall Γ pb na t u A B sA sB,
        lift_typing typing Σ Γ (j_vass_s na A sA) ->
        typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
        typing Σ Γ t (tProd na sA sB A B) ->
        typing Σ Γ u (tProd na sA sB A B) ->
        cumulS (Γ ,, vass na sA A) Conv
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
        P (Γ ,, vass na sA A) Conv
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
        P Γ pb t u (tProd na sA sB A B)) ->

    (* 30. cumul_η_record *)
    (forall Γ pb t u ind mdecl idecl cdecl univ args,
        declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
        eta_record idecl = true ->
        typing Σ Γ t (tInd ind univ args) ->
        typing Σ Γ u (tInd ind univ args) ->
        cumulS Γ Conv (record_eta ind mdecl idecl cdecl univ args t)
                      (record_eta ind mdecl idecl cdecl univ args u)
                      (tInd ind univ args) ->
        P Γ Conv (record_eta ind mdecl idecl cdecl univ args t)
                 (record_eta ind mdecl idecl cdecl univ args u)
                 (tInd ind univ args) ->
        P Γ pb t u (tInd ind univ args)) ->

    (* 31. cumul_Raise *)
    (forall Γ pb t u A s s',
        cumulS Γ pb t u A -> P Γ pb t u A ->
        typing Σ Γ A (tSort s) -> wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        P Γ pb t u (tUp s s' A)) ->

    (* 32. cumul_Lower *)
    (forall Γ pb t u A s s',
        cumulS Γ pb t u (tUp s s' A) -> P Γ pb t u (tUp s s' A) ->
        typing Σ Γ A (tSort s) -> wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        P Γ pb t u A) ->

    (* 33. cumul_Up *)
    (forall Γ pb A A' s s' t t',
        wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ t -> wf_sort Σ t' ->
        compare_sort Σ Conv s t -> compare_sort Σ Conv s' t' ->
        leq_sort (global_ext_constraints Σ) s s' -> leq_sort (global_ext_constraints Σ) t t' ->
        cumulS Γ Conv A A' (tSort s) -> P Γ Conv A A' (tSort s) ->
        P Γ pb (tUp s s' A) (tUp t t' A') (tSort s')) ->

    (* 34. cumul_up_refl *)
    (forall Γ pb A s s',
        typing Σ Γ A (tSort s) -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
        P Γ pb (tUp s s' A) A (tSort s')) ->

    (* 35. cumul_up_up *)
    (forall Γ pb A s s' s'',
        typing Σ Γ A (tSort s) -> wf_sort Σ s' -> wf_sort Σ s'' ->
        leq_sort (global_ext_constraints Σ) s s' -> leq_sort (global_ext_constraints Σ) s' s'' ->
        P Γ pb (tUp s' s'' (tUp s s' A)) (tUp s s'' A) (tSort s'')) ->

    (* 36. cumul_up_Prod *)
    (forall Γ pb na A B sA sB s',
        lift_typing typing Σ Γ (j_vass_s na A sA) ->
        typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
        wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA sB) s' ->
        P Γ pb (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B))
          (tProd na sA s' A (tUp sB s' B)) (tSort s')) ->

    (* 37. cumul_up_dom *)
    (forall Γ pb na A B s1 s1' s2,
        lift_typing typing Σ Γ (j_vass_s na A s1) ->
        typing Σ (Γ ,, vass na s1 A) B (tSort s2) ->
        typing Σ (Γ ,, vass na s1' (tUp s1 s1' A)) B (tSort s2) ->
        wf_sort Σ s1' -> wf_sort Σ (Sort.sort_of_product s1' s2) ->
        leq_sort (global_ext_constraints Σ) s1 s1' ->
        P Γ pb (tProd na s1' s2 (tUp s1 s1' A) B)
          (tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 A B))
          (tSort (Sort.sort_of_product s1' s2))) ->

    (* 38. cumul_case_up *)
    (forall Γ pb ci p c brs s' T,
        wf_sort Σ s' ->
        leq_sort (global_ext_constraints Σ) p.(psort) s' ->
        typing Σ Γ (tCase ci (lift_predicate p s') c brs) T ->
        typing Σ Γ (tCase ci p c brs) T ->
        P Γ pb (tCase ci (lift_predicate p s') c brs) (tCase ci p c brs) T) ->

    (* 39. cumul_fix_up *)
    (forall Γ pb mfix mfix' idx T,
        typing Σ Γ (tFix mfix' idx) T ->
        typing Σ Γ (tFix mfix idx) T ->
        cumul_mfixpoint_up (cumulP Conv) (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
        P Γ pb (tFix mfix' idx) (tFix mfix idx) T) ->

    (* 40. cumul_cofix_up *)
    (forall Γ pb mfix mfix' idx T,
        typing Σ Γ (tCoFix mfix' idx) T ->
        typing Σ Γ (tCoFix mfix idx) T ->
        cumul_mfixpoint_up (cumulP Conv) (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
        P Γ pb (tCoFix mfix' idx) (tCoFix mfix idx) T) ->

    forall Γ pb t u A (Xlast : cumulS Γ pb t u A), P Γ pb t u A.
  Proof.
    intros Xtrans Xsym Xrefl Xcumul Xind Xconstruct Xsort Xconst Xapp Xlambda
           Xprod Xletin Xcase Xproj Xfix Xcofix Xprim Xbeta Xzeta Xrel Xiotarel
           Xiotairrel Xunfoldfix Xcofixproj Xdelta Xprojc Xquotlift Xquotind XPI
           Xetafun Xetarecord Xraise Xlower Xup Xuprefl Xupup Xupprod Xupdom
           Xcaseup Xfixup Xcofixup.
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
      | ind ui ui' args args' mdecl idecl
          Hwf Hdecl Hcons Hcons' Hui Hargs                      (*  5 Ind     *)
      | ind k ui ui' args args' mdecl idecl cdecl
          Hwf Hdecl Hcons Hcons' Hui Hargs                      (*  6 Constr  *)
      | s s' Hwf Hws Hws' Hs                                    (*  7 Sort    *)
      | kn cbody ui ui' Hwf Hdecl Hcons Hcons' Hui              (*  8 Const   *)
      | na na' t t' u u' A A' B B' sA sA' sB sB'
          Hna HsA HwA HsB HwB Hj HA HB Ht Hu                    (*  9 App     *)
      | na na' ty ty' codom codom' s s' s2 s2' t t'
          Hna Hs Hw Hs2 Hw2 Hj Hty Hcod Ht                      (* 10 Lambda  *)
      | na na' a a' b b' s1 s1' s2 s2'
          Hna Hs1 Hw1 Hs2 Hw2 Hj Ha Hb                          (* 11 Prod    *)
      | na na' t t' ty ty' codom codom' s s' s2 u u'
          Hna Hs Hw Hj Ht Hty Hcod Hu                           (* 12 LetIn   *)
      | ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
          predctx ptm predctx' ptm'
          Hdecl Hsort Hret Hside Hbrty Hres Hret' Hside' Hbrty' Hp Hc Hbrs Hright
                                                                (* 13 Case    *)
      | pr c c' ui ui' mdecl idecl cdecl pdecl args args' s s'
          Hdecl Hss Hws Hui Hcu Hcu' Hnpars Hs Hargs Hc Hsort   (* 14 Proj    *)
      | mfix mfix' idx d Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
          Hwff Hwff' Hmfix Hob Hob'                             (* 15 Fix     *)
      | mfix mfix' idx d Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
          Hwff Hwff' Hmfix                                      (* 16 CoFix   *)
      | p p' prim_ty cdecl Hwf Hprim Hdecl Hinv Hhyps Hhyps' Hps  (* 16b Prim   *)
      | na A t a B sA sB Hj HB Hbod Ha                          (* 17 beta    *)
      | na A t a B sA sB Hj Hbod HB                             (* 18 zeta    *)
      | n body d Hwf Hnth Hbody                                 (* 19 rel     *)
      | ci mdecl idecl cdecl n ui args p ps brs br indices
          predctx ptm Hdecl Hui Hindrel Ht Hrel Hcd Hcargs Hnode
          Hret Hside Hbrty Hbr Hlen                             (* 20 iota_rel*)
      | ci mdecl idecl cdecl indices c p ps brs br s
          predctx ptm Hdecl Hindrel Helim Hfields Ht Hirr Hret Hside Hbrty Hcd Hbr
          cbty Hconv
          ci_br get_proj                                   (* 21 iota_irr*)
      | mfix idx args narg fn arg Targ T
          Ht Hufix Hctor Hnth Harg Hrel                         (* 22 fix     *)
      | pr ui pars sp mfix idx args narg fn T Ht Hred Hucofix   (* 23 cof_proj*)
      | kn d body isdecl ui Ht Hbody                            (* 24 delta   *)
      | pr ui pars sp mdecl idecl cdecl pdecl args ui' arg T
          Ht Harg Hnth Hdecl Hcargs Hnode                       (* 25 proj    *)
      | lift ui d mk ui' d' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
          Hlift Hkind Hmk Hmkkind Hnode Hfa Hm3 Hq Hrel Ht Hu        (* 26 q_lift  *)
      | ind ui d mk ui' d' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
          Hind Hkind Hmk Hmkkind Hnode Hfa Hq Hrel Ht Hu         (* 27 q_ind   *)
      | t u A Ht Hu Hirr                                        (* 28 PI      *)
      | na t u A B sA sB Hj HB Ht Hu Hrec                       (* 29 eta_fun *)
      | t u ind mdecl idecl cdecl univ args Hdecl
          Heta Ht Hu Hrec                                       (* 30 eta_rec *)
      | t u A s s' Htu HA Hws' Hle                              (* 31 Raise   *)
      | t u A s s' Htu HA Hws' Hle                              (* 32 Lower   *)
      | A A' s s' t t' Hws Hws' Hwt Hwt' Hst Hst' Hle Hle' HAA  (* 33 Up      *)
      | A s s' HA Hws' Hss'                                     (* 34 up_refl *)
      | A s s' s'' HA Hws' Hws'' Hle Hle'                       (* 35 up_up   *)
      | na A B sA sB s' Hj HB Hws' Hle                          (* 36 up_Prod *)
      | na A B s1 s1' s2 Hj HB HB' Hw Hw' Hl                    (* 37 up_dom  *)
      | ci p c brs s' T Hw Hl Ht Hu                            (* 38 case_up *)
      | mfix mfix' idx T Ht Hu Hmfix                            (* 39 fix_up *)
      | mfix mfix' idx T Ht Hu Hmfix                            (* 40 cofix_up *)
      ].

    (*  1 *) - exact (Xtrans Γ pb t u v A Hctx
                        Htu (aux _ _ _ _ _ Htu) Huv (aux _ _ _ _ _ Huv)).
    (*  2 *) - exact (Xsym Γ pb t u A Htu (aux _ _ _ _ _ Htu)).
    (*  3 *) - exact (Xrefl Γ pb t A Ht).
    (*  4 *) - exact (Xcumul Γ pb t u A B s Htu (aux _ _ _ _ _ Htu) HB
                        HAB (aux _ _ _ _ _ HAB)).
    (* The two saturated nodes carry a walk over their arguments, rebuilt at the
       conjoined relation by the same inner [fix] as the case predicate's and
       the projection's below. *)
    (*  5 *) - refine (Xind Γ pb ind ui ui' args args' mdecl idecl
                        Hwf Hdecl Hcons Hcons' Hui _).
               { clear -Hargs aux. revert Hargs.
                 set (tel := List.rev (ind_telescope mdecl idecl ui)).
                 clearbody tel. revert args args' tel.
                 fix aux' 4. intros ? ? ? Hargs.
                 destruct Hargs as [|na sd ty a a' inst inst' Δ r cc
                                   |na sd b ty inst inst' Δ cc].
                 { exact (cumul_ctx_inst_nil _ _). }
                 { exact (cumul_ctx_inst_ass _ _ na sd ty a a' inst inst' _
                            (r, aux _ _ _ _ _ r) (aux' _ _ _ cc)). }
                 { exact (cumul_ctx_inst_def _ _ na sd b ty inst inst' _
                            (aux' _ _ _ cc)). } }
    (*  6 *) - refine (Xconstruct Γ pb ind k ui ui' args args' mdecl idecl cdecl
                        Hwf Hdecl Hcons Hcons' Hui _).
               { clear -Hargs aux. revert Hargs.
                 set (tel := List.rev (cstr_telescope ind mdecl cdecl ui)).
                 clearbody tel. revert args args' tel.
                 fix aux' 4. intros ? ? ? Hargs.
                 destruct Hargs as [|na sd ty a a' inst inst' Δ r cc
                                   |na sd b ty inst inst' Δ cc].
                 { exact (cumul_ctx_inst_nil _ _). }
                 { exact (cumul_ctx_inst_ass _ _ na sd ty a a' inst inst' _
                            (r, aux _ _ _ _ _ r) (aux' _ _ _ cc)). }
                 { exact (cumul_ctx_inst_def _ _ na sd b ty inst inst' _
                            (aux' _ _ _ cc)). } }
    (*  7 *) - exact (Xsort Γ pb s s' Hwf Hws Hws' Hs).
    (*  8 *) - exact (Xconst Γ pb kn cbody ui ui' Hwf Hdecl Hcons Hcons' Hui).
    (*  9 *) - exact (Xapp Γ pb na na' t t' u u' A A' B B' sA sA' sB sB'
                        Hna HsA HwA HsB HwB Hj
                        HA (aux _ _ _ _ _ HA) HB (aux _ _ _ _ _ HB)
                        Ht (aux _ _ _ _ _ Ht) Hu (aux _ _ _ _ _ Hu)).
    (* 10 *) - exact (Xlambda Γ pb na na' ty ty' codom codom' s s' s2 s2' t t'
                        Hna Hs Hw Hs2 Hw2 Hj
                        Hty (aux _ _ _ _ _ Hty) Hcod (aux _ _ _ _ _ Hcod)
                        Ht (aux _ _ _ _ _ Ht)).
    (* 11 *) - exact (Xprod Γ pb na na' a a' b b' s1 s1' s2 s2' Hna Hs1 Hw1 Hs2 Hw2 Hj
                        Ha (aux _ _ _ _ _ Ha) Hb (aux _ _ _ _ _ Hb)).
    (* 12 *) - exact (Xletin Γ pb na na' t t' ty ty' codom codom' s s' s2 u u'
                        Hna Hs Hw Hj Ht (aux _ _ _ _ _ Ht) Hty (aux _ _ _ _ _ Hty)
                        Hcod (aux _ _ _ _ _ Hcod) Hu (aux _ _ _ _ _ Hu)).
    (* 13 *) - refine (Xcase Γ pb ci p p' ps ps' c c' brs brs' typs indices
                         indices' mdecl idecl Hdecl Hsort Hret Hside Hbrty
                         Hres Hret' Hside' Hbrty'
                         _ Hc (aux _ _ _ _ _ Hc) _ Hright).
               { (* cumul_predicate at the conjoined relation *)
                 clear -Hp aux.
                 unfold cumul_predicate in *.
                 destruct Hp as [Hparams [Huniv [Heqctx Hret]]].
                 refine (_ , (Huniv , (Heqctx , (Hret, aux _ _ _ _ _ Hret)))).
                 clear -Hparams aux.
                 revert Hparams.
                 set (l1 := p.(pparams) ++ p.(pindices)).
                 set (l2 := p'.(pparams) ++ p'.(pindices)).
                 set (tel := List.rev (ind_telescope mdecl idecl p.(puinst))).
                 clearbody l1 l2 tel.
                 revert l1 l2 tel.
                 fix aux' 4. intros ? ? ? Hparams.
                 destruct Hparams as [|na sd ty a a' inst inst' Δ r cc
                                      |na sd b ty inst inst' Δ cc].
                 { exact (cumul_ctx_inst_nil _ _). }
                 { exact (cumul_ctx_inst_ass _ _ na sd ty a a' inst inst' _
                            (r, aux _ _ _ _ _ r) (aux' _ _ _ cc)). }
                 { exact (cumul_ctx_inst_def _ _ na sd b ty inst inst' _
                            (aux' _ _ _ cc)). } }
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
    (* 14 *) - refine (Xproj Γ pb pr c c' ui ui' mdecl idecl cdecl pdecl args
                         args' s s' Hdecl Hss Hws Hui Hcu Hcu' Hnpars Hs _ Hc
                         (aux _ _ _ _ _ Hc) Hsort).
               { (* the parameter list at the conjoined relation *)
                 clear -Hargs aux.
                 revert Hargs.
                 set (tel := List.rev (subst_instance ui
                               (ind_params mdecl : context))).
                 clearbody tel. revert args args' tel.
                 fix aux' 4. intros ? ? ? Hargs.
                 destruct Hargs as [|na sd ty a a' inst inst' Δ r cc
                                    |na sd b ty inst inst' Δ cc].
                 { exact (cumul_ctx_inst_nil _ _). }
                 { exact (cumul_ctx_inst_ass _ _ na sd ty a a' inst inst' _
                            (r, aux _ _ _ _ _ r) (aux' _ _ _ cc)). }
                 { exact (cumul_ctx_inst_def _ _ na sd b ty inst inst' _
                            (aux' _ _ _ cc)). } }
    (* 15 *) - refine (Xfix Γ pb mfix mfix' idx d Hnth Hwf Hg Hg'
                         Hty1 Hbod1 Hty2 Hbod2 Hwff Hwff' _ Hob Hob').
               clear -Hmfix aux.
               unfold cumul_mfixpoint in *.
               set (Δ := fix_context mfix) in *. clearbody Δ.
               revert mfix mfix' Hmfix.
               fix aux' 3. intros mfix mfix' Hmfix.
               destruct Hmfix as [|x y l l' r rs].
               { exact All2_nil. }
               { refine (All2_cons _ (aux' _ _ rs)).
                 destruct r as [Hty [Hbody [Hrarg [Hname Hsort]]]].
                 exact ((Hty , aux _ _ _ _ _ Hty) ,
                        ((Hbody , aux _ _ _ _ _ Hbody) ,
                         (Hrarg , (Hname , Hsort)))). }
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
                 destruct r as [Hty [Hbody [Hrarg [Hname Hsort]]]].
                 exact ((Hty , aux _ _ _ _ _ Hty) ,
                        ((Hbody , aux _ _ _ _ _ Hbody) ,
                         (Hrarg , (Hname , Hsort)))). }
    (* 16b *) - refine (Xprim Γ pb p p' prim_ty cdecl Hwf Hprim Hdecl Hinv
                          Hhyps Hhyps' _).
               clear -Hps aux.
               destruct Hps as [i|f|s|a a' Hu Hty Hdef Hvals].
               { exact (cumul_prims_int _ _ _ i). }
               { exact (cumul_prims_float _ _ _ f). }
               { exact (cumul_prims_string _ _ _ s). }
               { refine (cumul_prims_array _ _ _ a a' Hu
                           (Hty , aux _ _ _ _ _ Hty) (Hdef , aux _ _ _ _ _ Hdef) _).
                 clear -Hvals aux. revert Hvals.
                 generalize a.(array_value) a'.(array_value).
                 fix aux' 3. intros l l' Hvals.
                 destruct Hvals as [|x y l l' r rs].
                 { exact All2_nil. }
                 { exact (All2_cons (r , aux _ _ _ _ _ r) (aux' _ _ rs)). } }
    (* 17 *) - eapply Xbeta; eassumption.
    (* 18 *) - exact (Xzeta Γ pb na A t a B sA sB Hj Hbod HB).
    (* 19 *) - exact (Xrel Γ pb n body d Hwf Hnth Hbody).
    (* 20 *) - exact (Xiotarel Γ pb ci mdecl idecl cdecl n ui args p ps brs br
                        indices Hdecl Hui Hindrel Ht Hrel Hcd Hcargs Hnode
                        Hret Hside Hbrty Hbr Hlen e).
    (* 21 *) - exact (Xiotairrel Γ pb ci mdecl idecl cdecl indices c p ps brs
                        br s Hdecl Hindrel Helim Hfields Ht Hirr Hret Hside Hbrty Hcd Hbr
                        cbty ci_br (aux _ _ _ _ _ ci_br)).
    (* 22 *) - exact (Xunfoldfix Γ pb mfix idx args narg fn arg Targ T
                        Ht Hufix Hctor Hnth Harg Hrel).
    (* 23 *) - exact (Xcofixproj Γ pb pr ui pars sp mfix idx args narg fn T
                        Ht Hred Hucofix).
    (* 24 *) - exact (Xdelta Γ pb kn d body isdecl ui Ht Hbody).
    (* 25 *) - exact (Xprojc Γ pb pr ui pars sp mdecl idecl cdecl pdecl args
                        ui' arg T Ht Harg Hnth Hdecl Hcargs Hnode).
    (* 26 *) - exact (Xquotlift Γ pb lift ui d mk ui' d' n1 n2 n3 n4 n5 n6 m1 m2 m3
                        fa args Tq T Hlift Hkind Hmk Hmkkind Hnode Hfa Hm3 Hq Hrel Ht Hu).
    (* 27 *) - exact (Xquotind Γ pb ind ui d mk ui' d' n1 n2 n3 n4 n5 m1 m2 m3
                        fa args Tq T Hind Hkind Hmk Hmkkind Hnode Hfa Hq Hrel Ht Hu).
    (* 28 *) - exact (XPI Γ pb t u A Ht Hu Hirr).
    (* 29 *) - exact (Xetafun Γ pb na t u A B sA sB Hj HB Ht Hu Hrec
                        (aux _ _ _ _ _ Hrec)).
    (* 30 *) - exact (Xetarecord Γ pb t u ind mdecl idecl cdecl univ args
                        Hdecl Heta Ht Hu Hrec (aux _ _ _ _ _ Hrec)).
    (* 31 *) - exact (Xraise Γ pb t u A s s' Htu (aux _ _ _ _ _ Htu) HA Hws' Hle).
    (* 32 *) - exact (Xlower Γ pb t u A s s' Htu (aux _ _ _ _ _ Htu) HA Hws' Hle).
    (* 33 *) - exact (Xup Γ pb A A' s s' t t' Hws Hws' Hwt Hwt' Hst Hst' Hle Hle'
                        HAA (aux _ _ _ _ _ HAA)).
    (* 34 *) - exact (Xuprefl Γ pb A s s' HA Hws' Hss').
    (* 35 *) - exact (Xupup Γ pb A s s' s'' HA Hws' Hws'' Hle Hle').
    (* 36 *) - exact (Xupprod Γ pb na A B sA sB s' Hj HB Hws' Hle).
    (* 37 *) - exact (Xupdom Γ pb na A B s1 s1' s2 Hj HB HB' Hw Hw' Hl).
    (* 38 *) - exact (Xcaseup Γ pb ci p c brs s' T Hw Hl Ht Hu).
    (* 39 *) - refine (Xfixup Γ pb mfix mfix' idx T Ht Hu _).
               clear -Hmfix aux.
               unfold cumul_mfixpoint_up in *.
               revert mfix mfix' Hmfix.
               fix aux' 3. intros mfix mfix' Hmfix.
               destruct Hmfix as [|x y l l' r rs].
               { exact All2_nil. }
               { refine (All2_cons _ (aux' _ _ rs)).
                 destruct r as [Hty rest].
                 exact ((Hty , aux _ _ _ _ _ Hty) , rest). }
    (* 40 *) - refine (Xcofixup Γ pb mfix mfix' idx T Ht Hu _).
               clear -Hmfix aux.
               unfold cumul_mfixpoint_up in *.
               revert mfix mfix' Hmfix.
               fix aux' 3. intros mfix mfix' Hmfix.
               destruct Hmfix as [|x y l l' r rs].
               { exact All2_nil. }
               { refine (All2_cons _ (aux' _ _ rs)).
                 destruct r as [Hty rest].
                 exact ((Hty , aux _ _ _ _ _ Hty) , rest). }
  Defined.

End CumulSpec0IndAll.

(* Specialize [cumulSpec0_ind_all] to [Conv] throughout, including universe
   side conditions. *)

Section ConvSpec0IndAll.
  Context {cf : checker_flags} {gc : GuardChecker}.
  Context (typing : forall (Σ : global_env_ext) (Γ : context),
              term -> term -> Type).
  Context (Σ : global_env_ext).
  Context (P : context -> term -> term -> term -> Type).

  Abbreviation convS Δ t u A := (@cumulSpec0 cf gc typing Σ Δ Conv t u A).
  Abbreviation convP :=
    (fun Δ t u A => ((@cumulSpec0 cf gc typing Σ Δ Conv t u A) × (P Δ t u A))%type).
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
    (* Keep the induction hypothesis for the type conversion as well as the
       term conversion: completeness needs both when changing the type. *)
    (forall Γ t u A B s,
        convS Γ t u A -> P Γ t u A ->
        typing Σ Γ B (tSort s) ->
        @cumulSpec0 cf gc typing Σ Γ Conv A B (tSort s) ->
        P Γ A B (tSort s) ->
        P Γ t u B) ->

    (* 5. cumul_Ind *)
    (forall Γ i u u' args args' mdecl idecl,
        wfl Γ ->
        declared_inductive Σ i mdecl idecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        cumul_ctx_inst convP Γ args args'
          (List.rev (ind_telescope mdecl idecl u)) ->
        P Γ (tInd i u args) (tInd i u' args') (tSort (idecl.(ind_sort)@[u]))) ->

    (* 6. cumul_Construct *)
    (forall Γ i k u u' args args' mdecl idecl cdecl,
        wfl Γ ->
        declared_constructor Σ (i, k) mdecl idecl cdecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        cumul_ctx_inst convP Γ args args'
          (List.rev (cstr_telescope i mdecl cdecl u)) ->
        P Γ (tConstruct i k u args) (tConstruct i k u' args')
            (cstr_node_type i mdecl cdecl u args)) ->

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
    (forall Γ na na' t t' u u' A A' B B' sA sA' sB sB',
        eq_binder_annot na na' ->
        compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
        compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
        lift_typing typing Σ Γ (j_vass_s na A sA) ->
        convS Γ A A' (tSort sA) -> P Γ A A' (tSort sA) ->
        convS (Γ ,, vass na sA A) B B' (tSort sB) ->
        P (Γ ,, vass na sA A) B B' (tSort sB) ->
        convS Γ t t' (tProd na sA sB A B) -> P Γ t t' (tProd na sA sB A B) ->
        convS Γ u u' A -> P Γ u u' A ->
        P Γ (tApp na sA sB A B t u) (tApp na' sA' sB' A' B' t' u') (B {0 := u})) ->

    (* 10. cumul_Lambda *)
    (forall Γ na na' ty ty' codom codom' s s' s2 s2' t t',
        eq_binder_annot na na' ->
        compare_sort Σ Conv s s' -> wf_sort Σ s' ->
        compare_sort Σ Conv s2 s2' -> wf_sort Σ s2' ->
        lift_typing typing Σ Γ (j_vass_s na ty s) ->
        convS Γ ty ty' (tSort s) -> P Γ ty ty' (tSort s) ->
        convS (Γ ,, vass na s ty) codom codom' (tSort s2) ->
        P (Γ ,, vass na s ty) codom codom' (tSort s2) ->
        convS (Γ ,, vass na s ty) t t' codom ->
        P (Γ ,, vass na s ty) t t' codom ->
        P Γ (tLambda na s s2 ty codom t) (tLambda na' s' s2' ty' codom' t')
            (tProd na s s2 ty codom)) ->

    (* 11. cumul_Prod *)
    (forall Γ na na' a a' b b' s1 s1' s2 s2',
        eq_binder_annot na na' ->
        compare_sort Σ Conv s1 s1' -> wf_sort Σ s1' ->
        compare_sort Σ Conv s2 s2' -> wf_sort Σ s2' ->
        lift_typing typing Σ Γ (j_vass_s na a s1) ->
        convS Γ a a' (tSort s1) -> P Γ a a' (tSort s1) ->
        convS (Γ ,, vass na s1 a) b b' (tSort s2) ->
        P (Γ ,, vass na s1 a) b b' (tSort s2) ->
        P Γ (tProd na s1 s2 a b) (tProd na' s1' s2' a' b')
               (tSort (Sort.sort_of_product s1 s2))) ->

    (* 12. cumul_LetIn *)
    (forall Γ na na' t t' ty ty' codom codom' s s' s2 u u',
        eq_binder_annot na na' -> compare_sort Σ Conv s s' -> wf_sort Σ s' ->
        lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
        convS Γ t t' ty -> P Γ t t' ty ->
        convS Γ ty ty' (tSort s) -> P Γ ty ty' (tSort s) ->
        convS (Γ ,, vdef na s t ty) codom codom' (tSort s2) ->
        P (Γ ,, vdef na s t ty) codom codom' (tSort s2) ->
        convS (Γ ,, vdef na s t ty) u u' codom ->
        P (Γ ,, vdef na s t ty) u u' codom ->
        P Γ (tLetIn na s t ty u codom) (tLetIn na' s' t' ty' u' codom')
               (codom {0 := t})) ->

    (* 13. cumul_Case *)
    (forall Γ ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
        let ptm' := case_motive predctx' p' in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        compare_sort Σ Conv ps ps' ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        typing Σ Γ (case_type predctx p indices c) (tSort ps) ->
        typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps') ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
        cumul_predicate convP (compare_universe Σ Conv) Γ p p'
          (List.rev (ind_telescope mdecl idecl p.(puinst))) ps ->
        convS Γ c c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        P Γ c c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        cumul_branches convP Γ p brs brs' typs ->
        typing Σ Γ (tCase ci p' c' brs') (case_type predctx p indices c) ->
        P Γ (tCase ci p c brs) (tCase ci p' c' brs')
               (case_type predctx p indices c)) ->

    (* 14. cumul_Proj *)
    (forall Γ p c c' u u' mdecl idecl cdecl pdecl args args' s s',
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        compare_sort Σ Conv s s' -> wf_sort Σ s' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        #|args| = ind_npars mdecl ->
        typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
          (tSort s) ->
        cumul_ctx_inst convP Γ args args'
          (List.rev (subst_instance u (ind_params mdecl : context))) ->
        convS Γ c c' (tInd p.(proj_ind) u args) ->
        P Γ c c' (tInd p.(proj_ind) u args) ->
        compare_sort Σ Conv (subst_instance_sort u pdecl.(proj_sort)) s ->
        P Γ (tProj p u args s c) (tProj p u' args' s' c')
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
        cumul_mfixpoint convP (compare_sort Σ Conv) Γ mfix mfix' ->
        All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
        All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix') ->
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
        cumul_mfixpoint convP (compare_sort Σ Conv) Γ mfix mfix' ->
        P Γ (tCoFix mfix idx) (tCoFix mfix' idx) decl.(dtype)) ->

    (* 16b. cumul_Prim *)
    (forall Γ p p' prim_ty cdecl,
        wfl Γ ->
        primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
        declared_constant Σ prim_ty cdecl ->
        primitive_invariants (prim_val_tag p) cdecl ->
        primitive_typing_hyps typing Σ Γ p ->
        primitive_typing_hyps typing Σ Γ p' ->
        cumul_prims convP (compare_universe Σ Conv) Γ p p' ->
        P Γ (tPrim p) (tPrim p') (prim_type p prim_ty)) ->

    (* 17. cumul_beta *)
    (forall Γ na A t a B sA sB na' A' B' sA' sB',
        lift_typing typing Σ Γ (j_vass_s na A sA) ->
        typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
        typing Σ (Γ ,, vass na sA A) t B ->
        typing Σ Γ a A ->
        typing Σ Γ (tLambda na' sA' sB' A' B' t) (tProd na sA sB A B) ->
        P Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a)
            (t {0 := a}) (B {0 := a})) ->

    (* 18. cumul_zeta *)
    (forall Γ na A t a B sA sB,
        lift_typing typing Σ Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
        typing Σ (Γ ,, vdef na sA a A) t B ->
        typing Σ (Γ ,, vdef na sA a A) B (tSort sB) ->
        P Γ (tLetIn na sA a A t B) (t {0 := a}) (B {0 := a})) ->

    (* 19. cumul_rel *)
    (forall Γ i body decl,
        wfl Γ ->
        nth_error Γ i = Some decl ->
        decl.(decl_body) = Some body ->
        P Γ (tRel i) (lift0 (S i) body) (lift0 (S i) decl.(decl_type))) ->

    (* 20. cumul_iota_rel *)
    (forall Γ ci mdecl idecl cdecl c u args p ps brs br indices,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        cmp_universe_instance (compare_universe Σ Conv) u p.(puinst) ->
        idecl.(ind_relevance) = Relevant ->
        typing Σ Γ (tConstruct ci.(ci_ind) c u args)
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        is_relevant typing Σ Γ
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        nth_error idecl.(ind_ctors) c = Some cdecl ->
        ctx_inst (typing Σ) Γ args
          (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
        cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
          = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        typing Σ Γ
          (case_type predctx p indices (tConstruct ci.(ci_ind) c u args))
          (tSort ps) ->
        nth_error brs c = Some br ->
        #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
        P Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
               (iota_red ci.(ci_npar) p args br)
               (case_type predctx p indices
                  (tConstruct ci.(ci_ind) c u args))) ->

    (* 21. cumul_iota_irrel *)
    (forall Γ ci mdecl idecl cdecl indices c p ps brs br s,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        idecl.(ind_relevance) = Irrelevant ->
        (forall s', is_allowed_ind_elimination idecl.(ind_kelim) s') ->
        constructor_fields_are_proofs cdecl = true ->
        typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        is_irrelevant typing Σ Γ
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing
          (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
          typing Σ Γ ci p ps mdecl idecl ptm brs ->
        typing Σ Γ (case_type predctx p indices c) (tSort ps) ->
        nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
        nth_error brs 0 = Some br ->
        let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
        convS (Γ ,,, cbty.1)
          (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
        P (Γ ,,, cbty.1)
          (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
        let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
        let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices)
                            p.(puinst) p.(pcontext)
                            (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                            cbty.1 cbty.1) in
        P Γ (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
               (case_type predctx p indices c)) ->

    (* 22. cumul_fix *)
    (forall Γ mfix idx args narg fn arg Targ T,
        typing Σ Γ (mkApps (tFix mfix idx) args) T ->
        unfold_fix mfix idx = Some (narg, fn) ->
        is_constructor narg (map aa_arg args) = true ->
        nth_error args narg = Some arg ->
        typing Σ Γ arg.(aa_arg) Targ ->
        is_relevant typing Σ Γ Targ ->
        P Γ (mkApps (tFix mfix idx) args) (mkApps fn args) T) ->

    (* 23. cumul_cofix_proj *)
    (forall Γ p u pars s mfix idx args narg fn T,
        typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
        typing Σ Γ (tProj p u pars s (mkApps fn args)) T ->
        unfold_cofix mfix idx = Some (narg, fn) ->
        P Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
               (tProj p u pars s (mkApps fn args)) T) ->

    (* 24. cumul_delta *)
    (forall Γ c decl body (isdecl : declared_constant Σ c decl) u,
        typing Σ Γ (tConst c u) (decl.(cst_type)@[u]) ->
        decl.(cst_body) = Some body ->
        P Γ (tConst c u) (body@[u]) (decl.(cst_type)@[u])) ->

    (* 25. cumul_proj *)
    (forall Γ p u pars s mdecl idecl cdecl pdecl args u' arg T,
        typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
        typing Σ Γ arg T ->
        nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        ctx_inst (typing Σ) Γ args
          (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
        cstr_node_type p.(proj_ind) mdecl cdecl u args
          = tInd p.(proj_ind) u pars ->
        P Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg T) ->

    (* 26. cumul_quot_lift *)
    (forall Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T,
        declared_constant Σ lift decl ->
        decl.(cst_quot) = Some QuotLift ->
        declared_constant Σ mk decl' ->
        decl'.(cst_quot) = Some QuotMk ->
        n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
        fa.(aa_arg) = m3.(aa_arg) ->
        Sort.is_propositional m3.(aa_scod) = false ->
        typing Σ Γ n6.(aa_arg) Tq ->
        is_relevant typing Σ Γ Tq ->
        typing Σ Γ (mkApps (tConst lift u)
                      (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) T ->
        typing Σ Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
        P Γ (mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args))
               (mkApps n4.(aa_arg) (fa :: args)) T) ->

    (* 27. cumul_quot_ind *)
    (forall Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T,
        declared_constant Σ ind decl ->
        decl.(cst_quot) = Some QuotInd ->
        declared_constant Σ mk decl' ->
        decl'.(cst_quot) = Some QuotMk ->
        n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
        fa.(aa_arg) = m3.(aa_arg) ->
        typing Σ Γ n5.(aa_arg) Tq ->
        is_relevant typing Σ Γ Tq ->
        typing Σ Γ (mkApps (tConst ind u)
                      (n1 :: n2 :: n3 :: n4 :: n5 :: args)) T ->
        typing Σ Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
        P Γ (mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args))
               (mkApps n4.(aa_arg) (fa :: args)) T) ->

    (* 28. cumul_PI *)
    (forall Γ t u A,
        typing Σ Γ t A ->
        typing Σ Γ u A ->
        is_irrelevant typing Σ Γ A ->
        P Γ t u A) ->

    (* 29. cumul_η_fun *)
    (forall Γ na t u A B sA sB,
        lift_typing typing Σ Γ (j_vass_s na A sA) ->
        typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
        typing Σ Γ t (tProd na sA sB A B) ->
        typing Σ Γ u (tProd na sA sB A B) ->
        convS (Γ ,, vass na sA A)
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
        P (Γ ,, vass na sA A)
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
        P Γ t u (tProd na sA sB A B)) ->

    (* 30. cumul_η_record *)
    (forall Γ t u ind mdecl idecl cdecl univ args,
        declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
        eta_record idecl = true ->
        typing Σ Γ t (tInd ind univ args) ->
        typing Σ Γ u (tInd ind univ args) ->
        convS Γ (record_eta ind mdecl idecl cdecl univ args t)
                (record_eta ind mdecl idecl cdecl univ args u)
                (tInd ind univ args) ->
        P Γ (record_eta ind mdecl idecl cdecl univ args t)
            (record_eta ind mdecl idecl cdecl univ args u)
            (tInd ind univ args) ->
        P Γ t u (tInd ind univ args)) ->


    (* 31. cumul_Raise *)
    (forall Γ t u A s s',
        convS Γ t u A -> P Γ t u A ->
        typing Σ Γ A (tSort s) -> wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        P Γ t u (tUp s s' A)) ->

    (* 32. cumul_Lower *)
    (forall Γ t u A s s',
        convS Γ t u (tUp s s' A) -> P Γ t u (tUp s s' A) ->
        typing Σ Γ A (tSort s) -> wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        P Γ t u A) ->

    (* 33. cumul_Up *)
    (forall Γ A A' s s' t t',
        wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ t -> wf_sort Σ t' ->
        compare_sort Σ Conv s t -> compare_sort Σ Conv s' t' ->
        leq_sort (global_ext_constraints Σ) s s' -> leq_sort (global_ext_constraints Σ) t t' ->
        convS Γ A A' (tSort s) -> P Γ A A' (tSort s) ->
        P Γ (tUp s s' A) (tUp t t' A') (tSort s')) ->

    (* 34. cumul_up_refl *)
    (forall Γ A s s',
        typing Σ Γ A (tSort s) -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
        P Γ (tUp s s' A) A (tSort s')) ->

    (* 35. cumul_up_up *)
    (forall Γ A s s' s'',
        typing Σ Γ A (tSort s) -> wf_sort Σ s' -> wf_sort Σ s'' ->
        leq_sort (global_ext_constraints Σ) s s' -> leq_sort (global_ext_constraints Σ) s' s'' ->
        P Γ (tUp s' s'' (tUp s s' A)) (tUp s s'' A) (tSort s'')) ->

    (* 36. cumul_up_Prod *)
    (forall Γ na A B sA sB s',
        lift_typing typing Σ Γ (j_vass_s na A sA) ->
        typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
        wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA sB) s' ->
        P Γ (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B))
          (tProd na sA s' A (tUp sB s' B)) (tSort s')) ->

    (* 37. cumul_up_dom *)
    (forall Γ na A B s1 s1' s2,
        lift_typing typing Σ Γ (j_vass_s na A s1) ->
        typing Σ (Γ ,, vass na s1 A) B (tSort s2) ->
        typing Σ (Γ ,, vass na s1' (tUp s1 s1' A)) B (tSort s2) ->
        wf_sort Σ s1' -> wf_sort Σ (Sort.sort_of_product s1' s2) ->
        leq_sort (global_ext_constraints Σ) s1 s1' ->
        P Γ (tProd na s1' s2 (tUp s1 s1' A) B)
          (tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 A B))
          (tSort (Sort.sort_of_product s1' s2))) ->

    (* 38. cumul_case_up *)
    (forall Γ ci p c brs s' T,
        wf_sort Σ s' ->
        leq_sort (global_ext_constraints Σ) p.(psort) s' ->
        typing Σ Γ (tCase ci (lift_predicate p s') c brs) T ->
        typing Σ Γ (tCase ci p c brs) T ->
        P Γ (tCase ci (lift_predicate p s') c brs) (tCase ci p c brs) T) ->

    (* 39. cumul_fix_up *)
    (forall Γ mfix mfix' idx T,
        typing Σ Γ (tFix mfix' idx) T ->
        typing Σ Γ (tFix mfix idx) T ->
        cumul_mfixpoint_up convP (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
        P Γ (tFix mfix' idx) (tFix mfix idx) T) ->

    (* 40. cumul_cofix_up *)
    (forall Γ mfix mfix' idx T,
        typing Σ Γ (tCoFix mfix' idx) T ->
        typing Σ Γ (tCoFix mfix idx) T ->
        cumul_mfixpoint_up convP (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
        P Γ (tCoFix mfix' idx) (tCoFix mfix idx) T) ->

    forall Γ t u A (Xlast : convS Γ t u A), P Γ t u A.
  Proof.
    intros Xtrans Xsym Xrefl Xcumul Xind Xconstruct Xsort Xconst Xapp Xlambda
           Xprod Xletin Xcase Xproj Xfix Xcofix Xprim Xbeta Xzeta Xrel Xiotarel
           Xiotairrel Xunfoldfix Xcofixproj Xdelta Xprojc Xquotlift Xquotind XPI
           Xetafun Xetarecord Xraise Xlower Xup Xuprefl Xupup Xupprod Xupdom
           Xcaseup Xfixup Xcofixup.
    assert (aux : forall Γ pb t u A,
               @cumulSpec0 cf gc typing Σ Γ pb t u A -> pb = Conv -> P Γ t u A).
    { apply (cumulSpec0_ind_all typing Σ
               (fun Γ pb t u A => pb = Conv -> P Γ t u A)).
      - intros Γ pb t u v A Hctx Htu IHtu Huv IHuv e; subst pb.
        exact (Xtrans Γ t u v A Hctx Htu (IHtu eq_refl) Huv (IHuv eq_refl)).
      - intros Γ pb t u A Htu IHtu e; subst pb.
        exact (Xsym Γ t u A Htu (IHtu eq_refl)).
      - intros Γ pb t A Ht e; subst pb. exact (Xrefl Γ t A Ht).
      - intros Γ pb t u A B s Htu IHtu HB HAB IHAB e; subst pb.
        exact (Xcumul Γ t u A B s Htu (IHtu eq_refl) HB HAB (IHAB eq_refl)).
      - intros Γ pb i u u' args args' mdecl idecl
               Hwf Hdecl Hcons Hcons' Hui Hargs e; subst pb.
        refine (Xind Γ i u u' args args' mdecl idecl
                  Hwf Hdecl Hcons Hcons' Hui _).
        refine (cumul_ctx_inst_impl Hargs _).
        intros x y B [h ih]. exact (h, ih eq_refl).
      - intros Γ pb i k u u' args args' mdecl idecl cdecl
               Hwf Hdecl Hcons Hcons' Hui Hargs e; subst pb.
        refine (Xconstruct Γ i k u u' args args' mdecl idecl cdecl
                  Hwf Hdecl Hcons Hcons' Hui _).
        refine (cumul_ctx_inst_impl Hargs _).
        intros x y B [h ih]. exact (h, ih eq_refl).
      - intros Γ pb s s' Hwf Hws Hws' Hs e; subst pb.
        exact (Xsort Γ s s' Hwf Hws Hws' Hs).
      - intros Γ pb c decl u u' Hwf Hdecl Hcons Hcons' Hui e; subst pb.
        exact (Xconst Γ c decl u u' Hwf Hdecl Hcons Hcons' Hui).
      - intros Γ pb na na' t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwA HsB HwB Hj
               HA IHA HB IHB Ht IHt Hu IHu e; subst pb.
        exact (Xapp Γ na na' t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwA HsB HwB Hj
                 HA (IHA eq_refl) HB (IHB eq_refl)
                 Ht (IHt eq_refl) Hu (IHu eq_refl)).
      - intros Γ pb na na' ty ty' codom codom' s s' s2 s2' t t' Hna Hs Hw Hs2 Hw2 Hj
               Hty IHty Hcod IHcod Ht IHt e.
        subst pb.
        exact (Xlambda Γ na na' ty ty' codom codom' s s' s2 s2' t t'
                 Hna Hs Hw Hs2 Hw2 Hj
                 Hty (IHty eq_refl) Hcod (IHcod eq_refl) Ht (IHt eq_refl)).
      - intros Γ pb na na' a a' b b' s1 s1' s2 s2' Hna Hs1 Hw1 Hs2 Hw2 Hj Ha IHa Hb IHb e.
        subst pb.
        exact (Xprod Γ na na' a a' b b' s1 s1' s2 s2' Hna Hs1 Hw1 Hs2 Hw2 Hj
                 Ha (IHa eq_refl) Hb (IHb eq_refl)).
      - intros Γ pb na na' t t' ty ty' codom codom' s s' s2 u u' Hna Hs Hw Hj
               Ht IHt Hty IHty Hcod IHcod Hu IHu e.
        subst pb.
        exact (Xletin Γ na na' t t' ty ty' codom codom' s s' s2 u u' Hna Hs Hw Hj
                 Ht (IHt eq_refl) Hty (IHty eq_refl) Hcod (IHcod eq_refl)
                 Hu (IHu eq_refl)).
      - intros Γ pb ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
               predctx ptm predctx' ptm'
               Hdecl Hsort Hret Hside Hbrty Hres Hret' Hside' Hbrty'
               Hp Hc IHc Hbrs Hright e; subst pb.
        refine (Xcase Γ ci p p' ps ps' c c' brs brs' typs indices indices'
                  mdecl idecl Hdecl Hsort Hret Hside Hbrty Hres Hret' Hside' Hbrty'
                  _ Hc (IHc eq_refl) _ Hright).
        { refine (cumul_predicate_impl Hp _).
          intros Δ x y B [h ih]. exact (h, ih eq_refl). }
        { refine (cumul_branches_impl Hbrs _).
          intros Δ x y B [h ih]. exact (h, ih eq_refl). }
      - intros Γ pb p c c' u u' mdecl idecl cdecl pdecl args args' s s'
               Hdecl Hss Hws Hui Hcu Hcu' Hnpars Hs Hargs Hc IHc Hsort e;
          subst pb.
        refine (Xproj Γ p c c' u u' mdecl idecl cdecl pdecl args args' s s'
                  Hdecl Hss Hws Hui Hcu Hcu' Hnpars Hs _ Hc (IHc eq_refl)
                  Hsort).
        refine (cumul_ctx_inst_impl Hargs _).
        intros x y B [h ih]. exact (h, ih eq_refl).
      - intros Γ pb mfix mfix' idx decl Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
               Hwff Hwff' Hmfix Hob Hob' e; subst pb.
        refine (Xfix Γ mfix mfix' idx decl Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
                  Hwff Hwff' _ Hob Hob').
        refine (cumul_mfixpoint_impl Hmfix _).
        intros Δ x y B [h ih]. exact (h, ih eq_refl).
      - intros Γ pb mfix mfix' idx decl Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
               Hwff Hwff' Hmfix e; subst pb.
        refine (Xcofix Γ mfix mfix' idx decl Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2
                  Hbod2 Hwff Hwff' _).
        refine (cumul_mfixpoint_impl Hmfix _).
        intros Δ x y B [h ih]. exact (h, ih eq_refl).
      - intros Γ pb p p' prim_ty cdecl Hwf Hprim Hdecl Hinv Hhyps Hhyps' Hps e;
          subst pb.
        refine (Xprim Γ p p' prim_ty cdecl Hwf Hprim Hdecl Hinv Hhyps Hhyps' _).
        refine (cumul_prims_impl Hps _).
        intros Δ x y B [h ih]. exact (h, ih eq_refl).
      - intros Γ pb na A t a B sA sB na' A' B' sA' sB' Hj HB Hbod Ha Hl e; subst pb.
        exact (Xbeta Γ na A t a B sA sB na' A' B' sA' sB' Hj HB Hbod Ha Hl).
      - intros Γ pb na A t a B sA sB Hj Hbod HB e; subst pb.
        exact (Xzeta Γ na A t a B sA sB Hj Hbod HB).
      - intros Γ pb i body decl Hwf Hnth Hbody e; subst pb.
        exact (Xrel Γ i body decl Hwf Hnth Hbody).
      - intros Γ pb ci mdecl idecl cdecl c u args p ps brs br indices predctx ptm
               Hdecl Hui Hindrel Ht Hrel Hcd Hcargs Hnode
               Hret Hside Hbrty Hres Hbr Hlen e; subst pb.
        exact (Xiotarel Γ ci mdecl idecl cdecl c u args p ps brs br indices
                 Hdecl Hui Hindrel Ht Hrel Hcd Hcargs Hnode
                 Hret Hside Hbrty Hres Hbr Hlen).
      - intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm
               Hdecl Hindrel Helim Hfields Ht Hirr Hret Hside Hbrty Hres Hcd Hbr cbty Hconv
               IHconv ci_br get_proj e.
        subst pb.
        exact (Xiotairrel Γ ci mdecl idecl cdecl indices c p ps brs br s
                 Hdecl Hindrel Helim Hfields Ht Hirr Hret Hside Hbrty Hres Hcd Hbr Hconv
                 (IHconv eq_refl)).
      - intros Γ pb mfix idx args narg fn arg Targ T
               Ht Hufix Hctor Hnth Harg Hrel e; subst pb.
        exact (Xunfoldfix Γ mfix idx args narg fn arg Targ T
                 Ht Hufix Hctor Hnth Harg Hrel).
      - intros Γ pb p u pars s mfix idx args narg fn T Ht Hred Hucofix e; subst pb.
        exact (Xcofixproj Γ p u pars s mfix idx args narg fn T Ht Hred Hucofix).
      - intros Γ pb c decl body isdecl u Ht Hbody e; subst pb.
        exact (Xdelta Γ c decl body isdecl u Ht Hbody).
      - intros Γ pb p u pars s mdecl idecl cdecl pdecl args u' arg T
               Ht Harg Hnth Hdecl Hcargs Hnode e; subst pb.
        exact (Xprojc Γ p u pars s mdecl idecl cdecl pdecl args u' arg T
                 Ht Harg Hnth Hdecl Hcargs Hnode).
      - intros Γ pb lift ui d mk ui' d' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
               Hlift Hkind Hmk Hmkkind Hnode Hfa Hm3 Hq Hrel Ht Hu e; subst pb.
        exact (Xquotlift Γ lift ui d mk ui' d' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
                 Hlift Hkind Hmk Hmkkind Hnode Hfa Hm3 Hq Hrel Ht Hu).
      - intros Γ pb ind ui d mk ui' d' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
               Hind Hkind Hmk Hmkkind Hnode Hfa Hq Hrel Ht Hu e; subst pb.
        exact (Xquotind Γ ind ui d mk ui' d' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
                 Hind Hkind Hmk Hmkkind Hnode Hfa Hq Hrel Ht Hu).
      - intros Γ pb t u A Ht Hu Hirr e; subst pb.
        exact (XPI Γ t u A Ht Hu Hirr).
      - intros Γ pb na t u A B sA sB Hj HB Ht Hu Hrec IHrec e; subst pb.
        exact (Xetafun Γ na t u A B sA sB Hj HB Ht Hu Hrec (IHrec eq_refl)).
      - intros Γ pb t u ind mdecl idecl cdecl univ args Hdecl Heta Ht Hu
               Hrec IHrec e; subst pb.
        exact (Xetarecord Γ t u ind mdecl idecl cdecl univ args Hdecl Heta Ht Hu
                 Hrec (IHrec eq_refl)).
      - intros Γ pb t u A s s' Htu IH HA Hw Hl e; subst pb.
        exact (Xraise Γ t u A s s' Htu (IH eq_refl) HA Hw Hl).
      - intros Γ pb t u A s s' Htu IH HA Hw Hl e; subst pb.
        exact (Xlower Γ t u A s s' Htu (IH eq_refl) HA Hw Hl).
      - intros Γ pb A A' s s' t t' H1 H2 H3 H4 H5 H6 H7 H8 HAA IH e; subst pb.
        exact (Xup Γ A A' s s' t t' H1 H2 H3 H4 H5 H6 H7 H8 HAA (IH eq_refl)).
      - intros Γ pb A s s' HA Hw Hs e; subst pb. exact (Xuprefl Γ A s s' HA Hw Hs).
      - intros Γ pb A s s' s'' HA Hw Hw' Hl Hl' e; subst pb.
        exact (Xupup Γ A s s' s'' HA Hw Hw' Hl Hl').
      - intros Γ pb na A B sA sB s' Hj HB Hw Hl e; subst pb.
        exact (Xupprod Γ na A B sA sB s' Hj HB Hw Hl).
      - intros Γ pb na A B s1 s1' s2 Hj HB HB' Hw Hw' Hl e; subst pb.
        exact (Xupdom Γ na A B s1 s1' s2 Hj HB HB' Hw Hw' Hl).
      - intros Γ pb ci p c brs s' T Hw Hl Ht Hu e; subst pb.
        exact (Xcaseup Γ ci p c brs s' T Hw Hl Ht Hu).
      - intros Γ pb mfix mfix' idx T Ht Hu Hmfix e; subst pb.
        refine (Xfixup Γ mfix mfix' idx T Ht Hu _).
        refine (cumul_mfixpoint_up_impl Hmfix _).
        intros Δ x y B [h ih]. exact (h, ih eq_refl).
      - intros Γ pb mfix mfix' idx T Ht Hu Hmfix e; subst pb.
        refine (Xcofixup Γ mfix mfix' idx T Ht Hu _).
        refine (cumul_mfixpoint_up_impl Hmfix _).
        intros Δ x y B [h ih]. exact (h, ih eq_refl).
      }
    intros Γ t u A H. exact (aux Γ Conv t u A H eq_refl).
  Defined.

End ConvSpec0IndAll.

(* The fully dependent eliminator applies its motive to each constructor
   application. Prefer [cumulSpec0_ind_all] when the result does not depend
   on the derivation itself. *)

Section CumulSpec0Rect.
  Context {cf : checker_flags} {gc : GuardChecker}.
  Context (typing : forall (Σ : global_env_ext) (Γ : context),
              term -> term -> Type).
  Context (Σ : global_env_ext).
  Context (P : forall Γ pb t u A, @cumulSpec0 cf gc typing Σ Γ pb t u A -> Type).

  Abbreviation cumulS Δ pb t u A := (@cumulSpec0 cf gc typing Σ Δ pb t u A).
  Abbreviation wfl Γ := (All_local_env (lift_typing1 (typing Σ)) Γ).
  (* the motive at [Conv], packaged for the [_dep] combinators *)
  Abbreviation PConv :=
    (fun Δ t u A (H : @cumulSpec0 cf gc typing Σ Δ Conv t u A) =>
       P Δ Conv t u A H).

  Lemma cumulSpec0_rect :

    (* 1. cumul_Trans *)
    (forall Γ pb t u v A (Hctx : is_closed_context Γ)
            (Htu : cumulS Γ pb t u A) (Huv : cumulS Γ pb u v A),
        P _ _ _ _ _ Htu -> P _ _ _ _ _ Huv ->
        P _ _ _ _ _ (@cumul_Trans cf gc typing Σ Γ pb t u v A Hctx Htu Huv)) ->

    (* 2. cumul_Sym *)
    (forall Γ pb t u A (Htu : cumulS Γ Conv t u A),
        P _ _ _ _ _ Htu ->
        P _ _ _ _ _ (@cumul_Sym cf gc typing Σ Γ pb t u A Htu)) ->

    (* 3. cumul_Refl *)
    (forall Γ pb t A (Ht : typing Σ Γ t A),
        P _ _ _ _ _ (@cumul_Refl cf gc typing Σ Γ pb t A Ht)) ->

    (* 4. cumul_Cumul *)
    (forall Γ pb t u A B s
            (Htu : cumulS Γ pb t u A)
            (HB : typing Σ Γ B (tSort s))
            (HAB : cumulS Γ Conv A B (tSort s)),
        P _ _ _ _ _ Htu -> P _ _ _ _ _ HAB ->
        P _ _ _ _ _ (@cumul_Cumul cf gc typing Σ Γ pb t u A B s Htu HB HAB)) ->

    (* 5. cumul_Ind *)
    (forall Γ pb i u u' args args' mdecl idecl
            (Hwf : wfl Γ)
            (Hdecl : declared_inductive Σ i mdecl idecl)
            (Hcons : consistent_instance_ext Σ mdecl.(ind_universes) u)
            (Hcons' : consistent_instance_ext Σ mdecl.(ind_universes) u')
            (Hui : cmp_universe_instance (compare_universe Σ Conv) u u')
            (Hargs : cumul_ctx_inst (fun Δ t u A => cumulS Δ Conv t u A)
                       Γ args args' (List.rev (ind_telescope mdecl idecl u))),
        cumul_ctx_inst_dep PConv _ _ _ Hargs ->
        P _ _ _ _ _ (@cumul_Ind cf gc typing Σ Γ pb i u u' args args'
                       mdecl idecl Hwf Hdecl Hcons Hcons' Hui Hargs)) ->

    (* 6. cumul_Construct *)
    (forall Γ pb i k u u' args args' mdecl idecl cdecl
            (Hwf : wfl Γ)
            (Hdecl : declared_constructor Σ (i, k) mdecl idecl cdecl)
            (Hcons : consistent_instance_ext Σ mdecl.(ind_universes) u)
            (Hcons' : consistent_instance_ext Σ mdecl.(ind_universes) u')
            (Hui : cmp_universe_instance (compare_universe Σ Conv) u u')
            (Hargs : cumul_ctx_inst (fun Δ t u A => cumulS Δ Conv t u A)
                       Γ args args'
                       (List.rev (cstr_telescope i mdecl cdecl u))),
        cumul_ctx_inst_dep PConv _ _ _ Hargs ->
        P _ _ _ _ _ (@cumul_Construct cf gc typing Σ Γ pb i k u u' args args'
                       mdecl idecl cdecl
                       Hwf Hdecl Hcons Hcons' Hui Hargs)) ->

    (* 7. cumul_Sort *)
    (forall Γ pb s s' (Hwf : wfl Γ)
            (Hws : wf_sort Σ s) (Hws' : wf_sort Σ s')
            (Hs : compare_sort Σ Conv s s'),
        P _ _ _ _ _ (@cumul_Sort cf gc typing Σ Γ pb s s' Hwf Hws Hws' Hs)) ->

    (* 8. cumul_Const *)
    (forall Γ pb c decl u u' (Hwf : wfl Γ)
            (Hdecl : declared_constant Σ c decl)
            (Hcons : consistent_instance_ext Σ decl.(cst_universes) u)
            (Hcons' : consistent_instance_ext Σ decl.(cst_universes) u')
            (Hui : cmp_universe_instance (compare_universe Σ Conv) u u'),
        P _ _ _ _ _ (@cumul_Const cf gc typing Σ Γ pb c decl u u'
                       Hwf Hdecl Hcons Hcons' Hui)) ->

    (* 9. cumul_App *)
    (forall Γ pb na na' t t' u u' A A' B B' sA sA' sB sB'
            (Hna : eq_binder_annot na na')
            (HsA : compare_sort Σ Conv sA sA') (HwA : wf_sort Σ sA')
            (HsB : compare_sort Σ Conv sB sB') (HwB : wf_sort Σ sB')
            (Hj : lift_typing typing Σ Γ (j_vass_s na A sA))
            (HA : cumulS Γ Conv A A' (tSort sA))
            (HB : cumulS (Γ ,, vass na sA A) Conv B B' (tSort sB))
            (Ht : cumulS Γ pb t t' (tProd na sA sB A B))
            (Hu : cumulS Γ Conv u u' A),
        P _ _ _ _ _ HA -> P _ _ _ _ _ HB ->
        P _ _ _ _ _ Ht -> P _ _ _ _ _ Hu ->
        P _ _ _ _ _ (@cumul_App cf gc typing Σ Γ pb na na' t t' u u' A A' B B'
                       sA sA' sB sB' Hna HsA HwA HsB HwB Hj HA HB Ht Hu)) ->

    (* 10. cumul_Lambda *)
    (forall Γ pb na na' ty ty' codom codom' s s' s2 s2' t t'
            (Hna : eq_binder_annot na na')
            (Hs : compare_sort Σ Conv s s') (Hw : wf_sort Σ s')
            (Hs2 : compare_sort Σ Conv s2 s2') (Hw2 : wf_sort Σ s2')
            (Hj : lift_typing typing Σ Γ (j_vass_s na ty s))
            (Hty : cumulS Γ Conv ty ty' (tSort s))
            (Hcod : cumulS (Γ ,, vass na s ty) Conv codom codom' (tSort s2))
            (Ht : cumulS (Γ ,, vass na s ty) Conv t t' codom),
        P _ _ _ _ _ Hty -> P _ _ _ _ _ Hcod -> P _ _ _ _ _ Ht ->
        P _ _ _ _ _ (@cumul_Lambda cf gc typing Σ Γ pb na na' ty ty' codom codom'
                       s s' s2 s2' t t' Hna Hs Hw Hs2 Hw2 Hj Hty Hcod Ht)) ->

    (* 11. cumul_Prod *)
    (forall Γ pb na na' a a' b b' s1 s1' s2 s2'
            (Hna : eq_binder_annot na na')
            (Hs1 : compare_sort Σ Conv s1 s1') (Hw1 : wf_sort Σ s1')
            (Hs2 : compare_sort Σ Conv s2 s2') (Hw2 : wf_sort Σ s2')
            (Hj : lift_typing typing Σ Γ (j_vass_s na a s1))
            (Ha : cumulS Γ Conv a a' (tSort s1))
            (Hb : cumulS (Γ ,, vass na s1 a) pb b b' (tSort s2)),
        P _ _ _ _ _ Ha -> P _ _ _ _ _ Hb ->
        P _ _ _ _ _ (@cumul_Prod cf gc typing Σ Γ pb na na' a a' b b' s1 s1' s2 s2'
                       Hna Hs1 Hw1 Hs2 Hw2 Hj Ha Hb)) ->

    (* 12. cumul_LetIn *)
    (forall Γ pb na na' t t' ty ty' codom codom' s s' s2 u u'
            (Hna : eq_binder_annot na na')
            (Hs : compare_sort Σ Conv s s') (Hw : wf_sort Σ s')
            (Hj : lift_typing typing Σ Γ
                    (Judge (Some t) ty (Some s) (Some na.(binder_relevance))))
            (Ht : cumulS Γ Conv t t' ty)
            (Hty : cumulS Γ Conv ty ty' (tSort s))
            (Hcod : cumulS (Γ ,, vdef na s t ty) Conv codom codom' (tSort s2))
            (Hu : cumulS (Γ ,, vdef na s t ty) Conv u u' codom),
        P _ _ _ _ _ Ht -> P _ _ _ _ _ Hty -> P _ _ _ _ _ Hcod ->
        P _ _ _ _ _ Hu ->
        P _ _ _ _ _ (@cumul_LetIn cf gc typing Σ Γ pb na na' t t' ty ty' codom
                       codom' s s' s2 u u' Hna Hs Hw Hj Ht Hty Hcod Hu)) ->

    (* 13. cumul_Case *)
    (forall Γ pb ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
        let ptm' := case_motive predctx' p' in
        forall
          (Hdecl : declared_inductive Σ ci.(ci_ind) mdecl idecl)
          (Hsort : compare_sort Σ Conv ps ps')
          (Hret : typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps))
          (Hside : case_side_conditions
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl indices predctx)
          (Hbrty : case_branch_typing
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl ptm brs)
          (Hres : typing Σ Γ (case_type predctx p indices c) (tSort ps))
          (Hret' : typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps'))
          (Hside' : case_side_conditions
                      (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                      typing Σ Γ ci p' ps' mdecl idecl indices' predctx')
          (Hbrty' : case_branch_typing
                      (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                      typing Σ Γ ci p' ps' mdecl idecl ptm' brs')
          (Hp : cumul_predicate (fun Δ t u A => cumulS Δ Conv t u A)
                  (compare_universe Σ Conv) Γ p p'
                  (List.rev (ind_telescope mdecl idecl p.(puinst))) ps)
          (Hc : cumulS Γ Conv c c'
                  (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
          (Hbrs : cumul_branches (fun Δ t u A => cumulS Δ Conv t u A)
                    Γ p brs brs' typs)
          (Hright : typing Σ Γ (tCase ci p' c' brs')
                    (case_type predctx p indices c)),
        cumul_predicate_dep Hp PConv (fun _ _ _ => True) ->
        P _ _ _ _ _ Hc ->
        cumul_branches_dep Hbrs PConv ->
        P _ _ _ _ _ (@cumul_Case cf gc typing Σ Γ pb ci p p' ps ps' c c'
                       brs brs' typs indices indices' mdecl idecl
                       Hdecl Hsort Hret Hside Hbrty Hres Hret' Hside' Hbrty'
                       Hp Hc Hbrs Hright)) ->

    (* 14. cumul_Proj *)
    (forall Γ pb p c c' u u' mdecl idecl cdecl pdecl args args' s s'
            (Hdecl : declared_projection Σ p mdecl idecl cdecl pdecl)
            (Hss : compare_sort Σ Conv s s') (Hws : wf_sort Σ s')
            (Hui : cmp_universe_instance (compare_universe Σ Conv) u u')
            (Hcu : consistent_instance_ext Σ mdecl.(ind_universes) u)
            (Hcu' : consistent_instance_ext Σ mdecl.(ind_universes) u')
            (Hnpars : #|args| = ind_npars mdecl)
            (Hs : typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
                    (tSort s))
            (Hargs : cumul_ctx_inst (fun Δ t u A => cumulS Δ Conv t u A)
                       Γ args args'
                       (List.rev (subst_instance u (ind_params mdecl : context))))
            (Hc : cumulS Γ Conv c c' (tInd p.(proj_ind) u args))
            (Hsort : compare_sort Σ Conv (subst_instance_sort u pdecl.(proj_sort)) s),
        cumul_ctx_inst_dep PConv _ _ _ Hargs ->
        P _ _ _ _ _ Hc ->
        P _ _ _ _ _ (@cumul_Proj cf gc typing Σ Γ pb p c c' u u' mdecl idecl cdecl
                       pdecl args args' s s' Hdecl Hss Hws Hui Hcu Hcu' Hnpars
                       Hs Hargs Hc Hsort)) ->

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
                       (compare_sort Σ Conv) Γ mfix mfix')
            (Hob : All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix))
            (Hob' : All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix')),
        cumul_mfixpoint_dep Hmfix PConv ->
        P _ _ _ _ _ (@cumul_Fix cf gc typing Σ Γ pb mfix mfix' idx decl
                       Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2 Hwff Hwff'
                       Hmfix Hob Hob')) ->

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
                       (compare_sort Σ Conv) Γ mfix mfix'),
        cumul_mfixpoint_dep Hmfix PConv ->
        P _ _ _ _ _ (@cumul_CoFix cf gc typing Σ Γ pb mfix mfix' idx decl
                       Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2 Hwff Hwff'
                       Hmfix)) ->

    (* 16b. cumul_Prim *)
    (forall Γ pb p p' prim_ty cdecl
            (Hwf : wfl Γ)
            (Hprim : primitive_constant Σ (prim_val_tag p) = Some prim_ty)
            (Hdecl : declared_constant Σ prim_ty cdecl)
            (Hinv : primitive_invariants (prim_val_tag p) cdecl)
            (Hhyps : primitive_typing_hyps typing Σ Γ p)
            (Hhyps' : primitive_typing_hyps typing Σ Γ p')
            (Hps : cumul_prims (fun Δ t u A => cumulS Δ Conv t u A)
                     (compare_universe Σ Conv) Γ p p'),
        cumul_prims_dep Hps PConv ->
        P _ _ _ _ _ (@cumul_Prim cf gc typing Σ Γ pb p p' prim_ty cdecl
                       Hwf Hprim Hdecl Hinv Hhyps Hhyps' Hps)) ->

    (* 17. cumul_beta *)
    (forall Γ pb na A t a B sA sB na' A' B' sA' sB'
            (Hj : lift_typing typing Σ Γ (j_vass_s na A sA))
            (HB : typing Σ (Γ ,, vass na sA A) B (tSort sB))
            (Hbod : typing Σ (Γ ,, vass na sA A) t B)
            (Ha : typing Σ Γ a A)
            (Hl : typing Σ Γ (tLambda na' sA' sB' A' B' t) (tProd na sA sB A B)),
        P _ _ _ _ _ (@cumul_beta cf gc typing Σ Γ pb na A t a B sA sB na' A' B' sA' sB'
                       Hj HB Hbod Ha Hl)) ->

    (* 18. cumul_zeta *)
    (forall Γ pb na A t a B sA sB
            (Hj : lift_typing typing Σ Γ
                    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))))
            (Hbod : typing Σ (Γ ,, vdef na sA a A) t B)
            (HB : typing Σ (Γ ,, vdef na sA a A) B (tSort sB)),
        P _ _ _ _ _ (@cumul_zeta cf gc typing Σ Γ pb na A t a B sA sB
                       Hj Hbod HB)) ->

    (* 19. cumul_rel *)
    (forall Γ pb i body decl (Hwf : wfl Γ)
            (Hnth : nth_error Γ i = Some decl)
            (Hbody : decl.(decl_body) = Some body),
        P _ _ _ _ _ (@cumul_rel cf gc typing Σ Γ pb i body decl
                       Hwf Hnth Hbody)) ->

    (* 20. cumul_iota_rel *)
    (forall Γ pb ci mdecl idecl cdecl c u args p ps brs br indices,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        forall
          (Hdecl : declared_inductive Σ ci.(ci_ind) mdecl idecl)
          (Hui : cmp_universe_instance (compare_universe Σ Conv) u p.(puinst))
          (Hindrel : idecl.(ind_relevance) = Relevant)
          (Ht : typing Σ Γ (tConstruct ci.(ci_ind) c u args)
                  (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
          (Hrel : is_relevant typing Σ Γ
                    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
          (Hcd : nth_error idecl.(ind_ctors) c = Some cdecl)
          (Hcargs : ctx_inst (typing Σ) Γ args
                      (List.rev
                         (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))))
          (Hnode : cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
                     = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices))
          (Hret : typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps))
          (Hside : case_side_conditions
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl indices predctx)
          (Hbrty : case_branch_typing
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl ptm brs)
          (Hres : typing Σ Γ
                    (case_type predctx p indices
                      (tConstruct ci.(ci_ind) c u args)) (tSort ps))
          (Hbr : nth_error brs c = Some br)
          (Hlen : #|args| =
                    (ci.(ci_npar) + context_assumptions br.(bcontext))%nat),
        P _ _ _ _ _ (@cumul_iota_rel cf gc typing Σ Γ pb ci mdecl idecl cdecl c u
                       args p ps brs br indices Hdecl Hui Hindrel Ht Hrel
                       Hcd Hcargs Hnode Hret Hside Hbrty Hres Hbr Hlen)) ->

    (* 21. cumul_iota_irrel *)
    (forall Γ pb ci mdecl idecl cdecl indices c p ps brs br s,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        forall
          (Hdecl : declared_inductive Σ ci.(ci_ind) mdecl idecl)
          (Hindrel : idecl.(ind_relevance) = Irrelevant)
          (Helim : forall s', is_allowed_ind_elimination idecl.(ind_kelim) s')
          (Hfields : constructor_fields_are_proofs cdecl = true)
          (Ht : typing Σ Γ c
                  (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
          (Hirr : is_irrelevant typing Σ Γ
                    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
          (Hret : typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps))
          (Hside : case_side_conditions
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl indices predctx)
          (Hbrty : case_branch_typing
                     (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                     typing Σ Γ ci p ps mdecl idecl ptm brs)
          (Hres : typing Σ Γ (case_type predctx p indices c) (tSort ps))
          (Hcd : nth_error (idecl.(ind_ctors)) 0 = Some cdecl)
          (Hbr : nth_error brs 0 = Some br),
        let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
        forall
          (Hconv : cumulS (Γ ,,, cbty.1) Conv
                     (lift0 #|cbty.1| (case_type predctx p indices c))
                     cbty.2 (tSort s)),
        P _ _ _ _ _ Hconv ->
        P _ _ _ _ _ (@cumul_iota_irrel cf gc typing Σ Γ pb ci mdecl idecl cdecl
                       indices c p ps brs br s Hdecl Hindrel Helim Hfields Ht Hirr Hret
                       Hside Hbrty Hres Hcd Hbr Hconv)) ->

    (* 22. cumul_fix *)
    (forall Γ pb mfix idx args narg fn arg Targ T
            (Ht : typing Σ Γ (mkApps (tFix mfix idx) args) T)
            (Hufix : unfold_fix mfix idx = Some (narg, fn))
            (Hctor : is_constructor narg (map aa_arg args) = true)
            (Hnth : nth_error args narg = Some arg)
            (Harg : typing Σ Γ arg.(aa_arg) Targ)
            (Hrel : is_relevant typing Σ Γ Targ),
        P _ _ _ _ _ (@cumul_fix cf gc typing Σ Γ pb mfix idx args narg fn arg Targ T
                       Ht Hufix Hctor Hnth Harg Hrel)) ->

    (* 23. cumul_cofix_proj *)
    (forall Γ pb p u pars s mfix idx args narg fn T
            (Ht : typing Σ Γ
                    (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T)
            (Hred : typing Σ Γ (tProj p u pars s (mkApps fn args)) T)
            (Hucofix : unfold_cofix mfix idx = Some (narg, fn)),
        P _ _ _ _ _ (@cumul_cofix_proj cf gc typing Σ Γ pb p u pars s mfix idx args
                       narg fn T Ht Hred Hucofix)) ->

    (* 24. cumul_delta *)
    (forall Γ pb c decl body (isdecl : declared_constant Σ c decl) u
            (Ht : typing Σ Γ (tConst c u) (decl.(cst_type)@[u]))
            (Hbody : decl.(cst_body) = Some body),
        P _ _ _ _ _ (@cumul_delta cf gc typing Σ Γ pb c decl body isdecl u
                       Ht Hbody)) ->

    (* 25. cumul_proj *)
    (forall Γ pb p u pars s mdecl idecl cdecl pdecl args u' arg T
            (Ht : typing Σ Γ
                    (tProj p u pars s
                       (tConstruct p.(proj_ind) 0 u' args)) T)
            (Harg : typing Σ Γ arg T)
            (Hnth : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg)
            (Hdecl : declared_projection Σ p mdecl idecl cdecl pdecl)
            (Hcargs : ctx_inst (typing Σ) Γ args
                        (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)))
            (Hnode : cstr_node_type p.(proj_ind) mdecl cdecl u args
                       = tInd p.(proj_ind) u pars),
        P _ _ _ _ _ (@cumul_proj cf gc typing Σ Γ pb p u pars s mdecl idecl cdecl
                       pdecl args u' arg T Ht Harg Hnth Hdecl Hcargs Hnode)) ->

    (* 26. cumul_quot_lift *)
    (forall Γ pb lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
            (Hlift : declared_constant Σ lift decl)
            (Hkind : decl.(cst_quot) = Some QuotLift)
            (Hmk : declared_constant Σ mk decl')
            (Hmkkind : decl'.(cst_quot) = Some QuotMk)
            (Hnode : n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3])
            (Hfa : fa.(aa_arg) = m3.(aa_arg))
            (Hm3 : Sort.is_propositional m3.(aa_scod) = false)
            (Hq : typing Σ Γ n6.(aa_arg) Tq)
            (Hrel : is_relevant typing Σ Γ Tq)
            (Ht : typing Σ Γ (mkApps (tConst lift u)
                                (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) T)
            (Hu : typing Σ Γ (mkApps n4.(aa_arg) (fa :: args)) T),
        P _ _ _ _ _ (@cumul_quot_lift cf gc typing Σ Γ pb lift u decl mk u' decl'
                       n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
                       Hlift Hkind Hmk Hmkkind Hnode Hfa Hm3 Hq Hrel Ht Hu)) ->

    (* 27. cumul_quot_ind *)
    (forall Γ pb ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
            (Hind : declared_constant Σ ind decl)
            (Hkind : decl.(cst_quot) = Some QuotInd)
            (Hmk : declared_constant Σ mk decl')
            (Hmkkind : decl'.(cst_quot) = Some QuotMk)
            (Hnode : n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3])
            (Hfa : fa.(aa_arg) = m3.(aa_arg))
            (Hq : typing Σ Γ n5.(aa_arg) Tq)
            (Hrel : is_relevant typing Σ Γ Tq)
            (Ht : typing Σ Γ (mkApps (tConst ind u)
                                (n1 :: n2 :: n3 :: n4 :: n5 :: args)) T)
            (Hu : typing Σ Γ (mkApps n4.(aa_arg) (fa :: args)) T),
        P _ _ _ _ _ (@cumul_quot_ind cf gc typing Σ Γ pb ind u decl mk u' decl'
                       n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
                       Hind Hkind Hmk Hmkkind Hnode Hfa Hq Hrel Ht Hu)) ->

    (* 28. cumul_PI *)
    (forall Γ pb t u A (Ht : typing Σ Γ t A) (Hu : typing Σ Γ u A)
            (Hirr : is_irrelevant typing Σ Γ A),
        P _ _ _ _ _ (@cumul_PI cf gc typing Σ Γ pb t u A Ht Hu Hirr)) ->

    (* 29. cumul_η_fun *)
    (forall Γ pb na t u A B sA sB
            (Hj : lift_typing typing Σ Γ (j_vass_s na A sA))
            (HB : typing Σ (Γ ,, vass na sA A) B (tSort sB))
            (Ht : typing Σ Γ t (tProd na sA sB A B))
            (Hu : typing Σ Γ u (tProd na sA sB A B))
            (Hrec : cumulS (Γ ,, vass na sA A) Conv
                      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
                      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0))
                      B),
        P _ _ _ _ _ Hrec ->
        P _ _ _ _ _ (@cumul_η_fun cf gc typing Σ Γ pb na t u A B sA sB
                       Hj HB Ht Hu Hrec)) ->

    (* 30. cumul_η_record *)
    (forall Γ pb t u ind mdecl idecl cdecl univ args
            (Hdecl : declared_constructor Σ (ind, 0) mdecl idecl cdecl)
            (Heta : eta_record idecl = true),
        forall (Ht : typing Σ Γ t (tInd ind univ args))
               (Hu : typing Σ Γ u (tInd ind univ args))
               (Hrec : cumulS Γ Conv
                         (record_eta ind mdecl idecl cdecl univ args t)
                         (record_eta ind mdecl idecl cdecl univ args u)
                         (tInd ind univ args)),
        P _ _ _ _ _ Hrec ->
        P _ _ _ _ _ (@cumul_η_record cf gc typing Σ Γ pb t u ind mdecl idecl
                       cdecl univ args Hdecl Heta Ht Hu Hrec)) ->

    (* 31. cumul_Raise *)
    (forall Γ pb t u A s s' (Htu : cumulS Γ pb t u A),
        P _ _ _ _ _ Htu ->
        forall (HA : typing Σ Γ A (tSort s)) (Hw : wf_sort Σ s') (Hl : leq_sort (global_ext_constraints Σ) s s'),
        P _ _ _ _ _ (@cumul_Raise cf gc typing Σ Γ pb t u A s s' Htu HA Hw Hl)) ->

    (* 32. cumul_Lower *)
    (forall Γ pb t u A s s' (Htu : cumulS Γ pb t u (tUp s s' A)),
        P _ _ _ _ _ Htu ->
        forall (HA : typing Σ Γ A (tSort s)) (Hw : wf_sort Σ s') (Hl : leq_sort (global_ext_constraints Σ) s s'),
        P _ _ _ _ _ (@cumul_Lower cf gc typing Σ Γ pb t u A s s' Htu HA Hw Hl)) ->

    (* 33. cumul_Up *)
    (forall Γ pb A A' s s' t t'
        (H1 : wf_sort Σ s) (H2 : wf_sort Σ s') (H3 : wf_sort Σ t) (H4 : wf_sort Σ t')
        (H5 : compare_sort Σ Conv s t) (H6 : compare_sort Σ Conv s' t')
        (H7 : leq_sort (global_ext_constraints Σ) s s') (H8 : leq_sort (global_ext_constraints Σ) t t')
        (HAA : cumulS Γ Conv A A' (tSort s)),
        P _ _ _ _ _ HAA ->
        P _ _ _ _ _ (@cumul_Up cf gc typing Σ Γ pb A A' s s' t t' H1 H2 H3 H4 H5 H6 H7 H8 HAA)) ->

    (* 34. cumul_up_refl *)
    (forall Γ pb A s s' (HA : typing Σ Γ A (tSort s)) (Hw : wf_sort Σ s')
        (Hs : compare_sort Σ Conv s s'),
        P _ _ _ _ _ (@cumul_up_refl cf gc typing Σ Γ pb A s s' HA Hw Hs)) ->

    (* 35. cumul_up_up *)
    (forall Γ pb A s s' s'' (HA : typing Σ Γ A (tSort s)) (Hw : wf_sort Σ s')
        (Hw' : wf_sort Σ s'') (Hl : leq_sort (global_ext_constraints Σ) s s') (Hl' : leq_sort (global_ext_constraints Σ) s' s''),
        P _ _ _ _ _ (@cumul_up_up cf gc typing Σ Γ pb A s s' s'' HA Hw Hw' Hl Hl')) ->

    (* 36. cumul_up_Prod *)
    (forall Γ pb na A B sA sB s' (Hj : lift_typing typing Σ Γ (j_vass_s na A sA))
        (HB : typing Σ (Γ ,, vass na sA A) B (tSort sB)) (Hw : wf_sort Σ s')
        (Hl : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA sB) s'),
        P _ _ _ _ _ (@cumul_up_Prod cf gc typing Σ Γ pb na A B sA sB s' Hj HB Hw Hl)) ->

    (* 37. cumul_up_dom *)
    (forall Γ pb na A B s1 s1' s2 (Hj : lift_typing typing Σ Γ (j_vass_s na A s1))
        (HB : typing Σ (Γ ,, vass na s1 A) B (tSort s2))
        (HB' : typing Σ (Γ ,, vass na s1' (tUp s1 s1' A)) B (tSort s2))
        (Hw : wf_sort Σ s1') (Hw' : wf_sort Σ (Sort.sort_of_product s1' s2))
        (Hl : leq_sort (global_ext_constraints Σ) s1 s1'),
        P _ _ _ _ _ (@cumul_up_dom cf gc typing Σ Γ pb na A B s1 s1' s2 Hj HB HB' Hw Hw' Hl)) ->

    (* 38. cumul_case_up *)
    (forall Γ pb ci p c brs s' T
        (Hw : wf_sort Σ s')
        (Hl : leq_sort (global_ext_constraints Σ) p.(psort) s')
        (Ht : typing Σ Γ (tCase ci (lift_predicate p s') c brs) T)
        (Hu : typing Σ Γ (tCase ci p c brs) T),
        P _ _ _ _ _ (@cumul_case_up cf gc typing Σ Γ pb ci p c brs s' T Hw Hl Ht Hu)) ->

    (* 39. cumul_fix_up *)
    (forall Γ pb mfix mfix' idx T
        (Ht : typing Σ Γ (tFix mfix' idx) T)
        (Hu : typing Σ Γ (tFix mfix idx) T)
        (Hmfix : cumul_mfixpoint_up (fun Δ t u A => cumulS Δ Conv t u A)
                   (leq_sort (global_ext_constraints Σ)) Γ mfix mfix'),
        cumul_mfixpoint_up_dep Hmfix PConv ->
        P _ _ _ _ _ (@cumul_fix_up cf gc typing Σ Γ pb mfix mfix' idx T Ht Hu Hmfix)) ->

    (* 40. cumul_cofix_up *)
    (forall Γ pb mfix mfix' idx T
        (Ht : typing Σ Γ (tCoFix mfix' idx) T)
        (Hu : typing Σ Γ (tCoFix mfix idx) T)
        (Hmfix : cumul_mfixpoint_up (fun Δ t u A => cumulS Δ Conv t u A)
                   (leq_sort (global_ext_constraints Σ)) Γ mfix mfix'),
        cumul_mfixpoint_up_dep Hmfix PConv ->
        P _ _ _ _ _ (@cumul_cofix_up cf gc typing Σ Γ pb mfix mfix' idx T Ht Hu Hmfix)) ->

    forall Γ pb t u A (Xlast : cumulS Γ pb t u A), P Γ pb t u A Xlast.
  Proof.
    intros Xtrans Xsym Xrefl Xcumul Xind Xconstruct Xsort Xconst Xapp Xlambda
           Xprod Xletin Xcase Xproj Xfix Xcofix Xprim Xbeta Xzeta Xrel Xiotarel
           Xiotairrel Xunfoldfix Xcofixproj Xdelta Xprojc Xquotlift Xquotind XPI
           Xetafun Xetarecord Xraise Xlower Xup Xuprefl Xupup Xupprod Xupdom
           Xcaseup Xfixup Xcofixup.
    fix aux 6.
    intros Γ pb t u A Xlast.
    move aux at top.
    destruct Xlast as
      [ t u v A Hctx Htu Huv
      | t u A Htu
      | t A Ht
      | t u A B s Htu HB HAB
      | ind ui ui' args args' mdecl idecl
          Hwf Hdecl Hcons Hcons' Hui Hargs
      | ind k ui ui' args args' mdecl idecl cdecl
          Hwf Hdecl Hcons Hcons' Hui Hargs
      | s s' Hwf Hws Hws' Hs
      | kn cbody ui ui' Hwf Hdecl Hcons Hcons' Hui
      | na na' t t' u u' A A' B B' sA sA' sB sB'
          Hna HsA HwA HsB HwB Hj HA HB Ht Hu
      | na na' ty ty' codom codom' s s' s2 s2' t t'
          Hna Hs Hw Hs2 Hw2 Hj Hty Hcod Ht
      | na na' a a' b b' s1 s1' s2 s2' Hna Hs1 Hw1 Hs2 Hw2 Hj Ha Hb
      | na na' t t' ty ty' codom codom' s s' s2 u u' Hna Hs Hw Hj Ht Hty Hcod Hu
      | ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
          predctx ptm predctx' ptm'
          Hdecl Hsort Hret Hside Hbrty Hres Hret' Hside' Hbrty' Hp Hc Hbrs Hright
      | pr c c' ui ui' mdecl idecl cdecl pdecl args args' s s'
          Hdecl Hss Hws Hui Hcu Hcu' Hnpars Hs Hargs Hc Hsort
      | mfix mfix' idx d Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
          Hwff Hwff' Hmfix Hob Hob'
      | mfix mfix' idx d Hnth Hwf Hg Hg' Hty1 Hbod1 Hty2 Hbod2
          Hwff Hwff' Hmfix
      | p p' prim_ty cdecl Hwf Hprim Hdecl Hinv Hhyps Hhyps' Hps
      | na A t a B sA sB Hj HB Hbod Ha
      | na A t a B sA sB Hj Hbod HB
      | n body d Hwf Hnth Hbody
      | ci mdecl idecl cdecl n ui args p ps brs br indices
          predctx ptm Hdecl Hui Hindrel Ht Hrel Hcd Hcargs Hnode
          Hret Hside Hbrty Hbr Hlen
      | ci mdecl idecl cdecl indices c p ps brs br s
          predctx ptm Hdecl Hindrel Helim Hfields Ht Hirr Hret Hside Hbrty Hcd Hbr
          cbty Hconv
          ci_br get_proj
      | mfix idx args narg fn arg Targ T Ht Hufix Hctor Hnth Harg Hrel
      | pr ui pars sp mfix idx args narg fn T Ht Hred Hucofix
      | kn d body isdecl ui Ht Hbody
      | pr ui pars sp mdecl idecl cdecl pdecl args ui' arg T
          Ht Harg Hnth Hdecl Hcargs Hnode
      | lift ui d mk ui' d' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
          Hlift Hkind Hmk Hmkkind Hnode Hfa Hm3 Hq Hrel Ht Hu
      | ind ui d mk ui' d' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
          Hind Hkind Hmk Hmkkind Hnode Hfa Hq Hrel Ht Hu
      | t u A Ht Hu Hirr
      | na t u A B sA sB Hj HB Ht Hu Hrec
      | t u ind mdecl idecl cdecl univ args Hdecl
          Heta Ht Hu Hrec
      | t u A s s' Htu HA Hws' Hle                              (* 31 Raise   *)
      | t u A s s' Htu HA Hws' Hle                              (* 32 Lower   *)
      | A A' s s' t t' Hws Hws' Hwt Hwt' Hst Hst' Hle Hle' HAA  (* 33 Up      *)
      | A s s' HA Hws' Hss'                                     (* 34 up_refl *)
      | A s s' s'' HA Hws' Hws'' Hle Hle'                       (* 35 up_up   *)
      | na A B sA sB s' Hj HB Hws' Hle                          (* 36 up_Prod *)
      | na A B s1 s1' s2 Hj HB HB' Hw Hw' Hl                    (* 37 up_dom  *)
      | ci p c brs s' T Hw Hl Ht Hu                            (* 38 case_up *)
      | mfix mfix' idx T Ht Hu Hmfix                            (* 39 fix_up *)
      | mfix mfix' idx T Ht Hu Hmfix                            (* 40 cofix_up *)
      ].

    (*  1 *) - exact (Xtrans Γ pb t u v A Hctx Htu Huv
                        (aux _ _ _ _ _ Htu) (aux _ _ _ _ _ Huv)).
    (*  2 *) - exact (Xsym Γ pb t u A Htu (aux _ _ _ _ _ Htu)).
    (*  3 *) - exact (Xrefl Γ pb t A Ht).
    (*  4 *) - exact (Xcumul Γ pb t u A B s Htu HB HAB
                        (aux _ _ _ _ _ Htu) (aux _ _ _ _ _ HAB)).
    (*  5 *) - refine (Xind Γ pb ind ui ui' args args' mdecl idecl
                        Hwf Hdecl Hcons Hcons' Hui Hargs _).
               { clear -Hargs aux. revert Hargs.
                 set (tel := List.rev (ind_telescope mdecl idecl ui)).
                 clearbody tel. revert args args' tel.
                 fix aux' 4. intros ? ? ? Hargs.
                 destruct Hargs as [|na sd ty a a' inst inst' Δ r cc
                                   |na sd b ty inst inst' Δ cc].
                 { exact (cumul_ctx_inst_dep_nil _). }
                 { exact (cumul_ctx_inst_dep_ass _ na sd ty a a' inst inst' _
                            r cc (aux _ _ _ _ _ r) (aux' _ _ _ cc)). }
                 { exact (cumul_ctx_inst_dep_def _ na sd b ty inst inst' _ cc
                            (aux' _ _ _ cc)). } }
    (*  6 *) - refine (Xconstruct Γ pb ind k ui ui' args args' mdecl idecl cdecl
                        Hwf Hdecl Hcons Hcons' Hui Hargs _).
               { clear -Hargs aux. revert Hargs.
                 set (tel := List.rev (cstr_telescope ind mdecl cdecl ui)).
                 clearbody tel. revert args args' tel.
                 fix aux' 4. intros ? ? ? Hargs.
                 destruct Hargs as [|na sd ty a a' inst inst' Δ r cc
                                   |na sd b ty inst inst' Δ cc].
                 { exact (cumul_ctx_inst_dep_nil _). }
                 { exact (cumul_ctx_inst_dep_ass _ na sd ty a a' inst inst' _
                            r cc (aux _ _ _ _ _ r) (aux' _ _ _ cc)). }
                 { exact (cumul_ctx_inst_dep_def _ na sd b ty inst inst' _ cc
                            (aux' _ _ _ cc)). } }
    (*  7 *) - exact (Xsort Γ pb s s' Hwf Hws Hws' Hs).
    (*  8 *) - exact (Xconst Γ pb kn cbody ui ui' Hwf Hdecl Hcons Hcons' Hui).
    (*  9 *) - exact (Xapp Γ pb na na' t t' u u' A A' B B' sA sA' sB sB'
                        Hna HsA HwA HsB HwB Hj HA HB Ht Hu
                        (aux _ _ _ _ _ HA) (aux _ _ _ _ _ HB)
                        (aux _ _ _ _ _ Ht) (aux _ _ _ _ _ Hu)).
    (* 10 *) - exact (Xlambda Γ pb na na' ty ty' codom codom' s s' s2 s2' t t'
                        Hna Hs Hw Hs2 Hw2 Hj Hty Hcod Ht (aux _ _ _ _ _ Hty)
                        (aux _ _ _ _ _ Hcod) (aux _ _ _ _ _ Ht)).
    (* 11 *) - exact (Xprod Γ pb na na' a a' b b' s1 s1' s2 s2'
                        Hna Hs1 Hw1 Hs2 Hw2 Hj Ha Hb
                        (aux _ _ _ _ _ Ha) (aux _ _ _ _ _ Hb)).
    (* 12 *) - exact (Xletin Γ pb na na' t t' ty ty' codom codom' s s' s2 u u'
                        Hna Hs Hw Hj Ht Hty Hcod Hu (aux _ _ _ _ _ Ht)
                        (aux _ _ _ _ _ Hty) (aux _ _ _ _ _ Hcod)
                        (aux _ _ _ _ _ Hu)).
    (* 13 *) - refine (Xcase Γ pb ci p p' ps ps' c c' brs brs' typs indices
                         indices' mdecl idecl Hdecl Hsort Hret Hside Hbrty
                         Hres Hret' Hside' Hbrty' Hp Hc Hbrs
                         Hright _ (aux _ _ _ _ _ Hc) _).
               { (* cumul_predicate_dep *)
                 clear -Hp aux.
                 unfold cumul_predicate_dep.
                 destruct Hp as [Hparams [Huniv [Heqctx Hpret]]]. cbn.
                 refine (_ , (_ , aux _ _ _ _ _ Hpret)).
                 { clear -Hparams aux.
                   revert Hparams.
                   set (l1 := p.(pparams) ++ p.(pindices)).
                   set (l2 := p'.(pparams) ++ p'.(pindices)).
                   set (tel := List.rev (ind_telescope mdecl idecl p.(puinst))).
                   clearbody l1 l2 tel.
                   revert l1 l2 tel.
                   fix aux' 4. intros ? ? ? Hparams.
                   destruct Hparams as [|na sd ty a a' inst inst' Δ r cc
                                        |na sd b ty inst inst' Δ cc].
                   { exact (cumul_ctx_inst_dep_nil _). }
                   { exact (cumul_ctx_inst_dep_ass _ na sd ty a a' inst inst' _
                              r cc (aux _ _ _ _ _ r) (aux' _ _ _ cc)). }
                   { exact (cumul_ctx_inst_dep_def _ na sd b ty inst inst' _ cc
                              (aux' _ _ _ cc)). } }
                 { constructor. apply Forall2_dep_from_nth_error. intros. exact I. } }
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
    (* 14 *) - refine (Xproj Γ pb pr c c' ui ui' mdecl idecl cdecl pdecl args
                         args' s s' Hdecl Hss Hws Hui Hcu Hcu' Hnpars Hs Hargs
                         Hc Hsort _ (aux _ _ _ _ _ Hc)).
               { (* the parameter list, dependently *)
                 clear -Hargs aux.
                 revert Hargs.
                 set (tel := List.rev (subst_instance ui
                               (ind_params mdecl : context))).
                 clearbody tel. revert args args' tel.
                 fix aux' 4. intros ? ? ? Hargs.
                 destruct Hargs as [|na sd ty a a' inst inst' Δ r cc
                                    |na sd b ty inst inst' Δ cc].
                 { exact (cumul_ctx_inst_dep_nil _). }
                 { exact (cumul_ctx_inst_dep_ass _ na sd ty a a' inst inst' _
                            r cc (aux _ _ _ _ _ r) (aux' _ _ _ cc)). }
                 { exact (cumul_ctx_inst_dep_def _ na sd b ty inst inst' _ cc
                            (aux' _ _ _ cc)). } }
    (* 15 *) - refine (Xfix Γ pb mfix mfix' idx d Hnth Hwf Hg Hg'
                         Hty1 Hbod1 Hty2 Hbod2 Hwff Hwff' Hmfix Hob Hob' _).
               clear -Hmfix aux.
               unfold cumul_mfixpoint_dep, cumul_mfixpoint in *.
               set (Δ := fix_context mfix) in *. clearbody Δ.
               revert mfix mfix' Hmfix.
               fix aux' 3. intros mfix mfix' Hmfix.
               destruct Hmfix as [|x y l l' r rs].
               { exact All2_dep_nil. }
               { refine (All2_dep_cons _ (aux' _ _ rs)).
                 destruct r as [Hty [Hbody [Hrarg [Hname Hsort]]]]. cbn.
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
                 destruct r as [Hty [Hbody [Hrarg [Hname Hsort]]]]. cbn.
                 exact (aux _ _ _ _ _ Hty , aux _ _ _ _ _ Hbody). }
    (* 16b *) - refine (Xprim Γ pb p p' prim_ty cdecl Hwf Hprim Hdecl Hinv
                          Hhyps Hhyps' Hps _).
               clear -Hps aux.
               destruct Hps as [i|f|s|a a' Hu Hty Hdef Hvals]; cbn.
               { exact tt. } { exact tt. } { exact tt. }
               refine (aux _ _ _ _ _ Hty , (aux _ _ _ _ _ Hdef , _)).
               clear -Hvals aux. revert Hvals.
               generalize a.(array_value) a'.(array_value).
               fix aux' 3. intros l l' Hvals.
               destruct Hvals as [|x y l l' r rs].
               { exact All2_dep_nil. }
               { exact (All2_dep_cons (aux _ _ _ _ _ r) (aux' _ _ rs)). }
    (* 17 *) - eapply Xbeta.
    (* 18 *) - exact (Xzeta Γ pb na A t a B sA sB Hj Hbod HB).
    (* 19 *) - exact (Xrel Γ pb n body d Hwf Hnth Hbody).
    (* 20 *) - exact (Xiotarel Γ pb ci mdecl idecl cdecl n ui args p ps brs br
                        indices Hdecl Hui Hindrel Ht Hrel Hcd Hcargs Hnode
                        Hret Hside Hbrty Hbr Hlen e).
    (* 21 *) - exact (Xiotairrel Γ pb ci mdecl idecl cdecl indices c p ps brs
                        br s Hdecl Hindrel Helim Hfields Ht Hirr Hret Hside Hbrty Hcd Hbr
                        cbty ci_br (aux _ _ _ _ _ ci_br)).
    (* 22 *) - exact (Xunfoldfix Γ pb mfix idx args narg fn arg Targ T
                        Ht Hufix Hctor Hnth Harg Hrel).
    (* 23 *) - exact (Xcofixproj Γ pb pr ui pars sp mfix idx args narg fn T
                        Ht Hred Hucofix).
    (* 24 *) - exact (Xdelta Γ pb kn d body isdecl ui Ht Hbody).
    (* 25 *) - exact (Xprojc Γ pb pr ui pars sp mdecl idecl cdecl pdecl args
                        ui' arg T Ht Harg Hnth Hdecl Hcargs Hnode).
    (* 26 *) - exact (Xquotlift Γ pb lift ui d mk ui' d' n1 n2 n3 n4 n5 n6 m1 m2 m3
                        fa args Tq T Hlift Hkind Hmk Hmkkind Hnode Hfa Hm3 Hq Hrel Ht Hu).
    (* 27 *) - exact (Xquotind Γ pb ind ui d mk ui' d' n1 n2 n3 n4 n5 m1 m2 m3
                        fa args Tq T Hind Hkind Hmk Hmkkind Hnode Hfa Hq Hrel Ht Hu).
    (* 28 *) - exact (XPI Γ pb t u A Ht Hu Hirr).
    (* 29 *) - exact (Xetafun Γ pb na t u A B sA sB Hj HB Ht Hu Hrec
                        (aux _ _ _ _ _ Hrec)).
    (* 30 *) - exact (Xetarecord Γ pb t u ind mdecl idecl cdecl univ args
                        Hdecl Heta Ht Hu Hrec (aux _ _ _ _ _ Hrec)).
    (* 31 *) - exact (Xraise Γ pb t u A s s' Htu (aux _ _ _ _ _ Htu) HA Hws' Hle).
    (* 32 *) - exact (Xlower Γ pb t u A s s' Htu (aux _ _ _ _ _ Htu) HA Hws' Hle).
    (* 33 *) - exact (Xup Γ pb A A' s s' t t' Hws Hws' Hwt Hwt' Hst Hst' Hle Hle'
                        HAA (aux _ _ _ _ _ HAA)).
    (* 34 *) - exact (Xuprefl Γ pb A s s' HA Hws' Hss').
    (* 35 *) - exact (Xupup Γ pb A s s' s'' HA Hws' Hws'' Hle Hle').
    (* 36 *) - exact (Xupprod Γ pb na A B sA sB s' Hj HB Hws' Hle).
    (* 37 *) - exact (Xupdom Γ pb na A B s1 s1' s2 Hj HB HB' Hw Hw' Hl).
    (* 38 *) - exact (Xcaseup Γ pb ci p c brs s' T Hw Hl Ht Hu).
    (* 39 *) - refine (Xfixup Γ pb mfix mfix' idx T Ht Hu Hmfix _).
               clear -Hmfix aux.
               unfold cumul_mfixpoint_up_dep, cumul_mfixpoint_up in *.
               revert mfix mfix' Hmfix.
               fix aux' 3. intros mfix mfix' Hmfix.
               destruct Hmfix as [|x y l l' r rs].
               { exact All2_dep_nil. }
               { refine (All2_dep_cons _ (aux' _ _ rs)).
                 destruct r as [Hty rest]. cbn.
                 exact (aux _ _ _ _ _ Hty). }
    (* 40 *) - refine (Xcofixup Γ pb mfix mfix' idx T Ht Hu Hmfix _).
               clear -Hmfix aux.
               unfold cumul_mfixpoint_up_dep, cumul_mfixpoint_up in *.
               revert mfix mfix' Hmfix.
               fix aux' 3. intros mfix mfix' Hmfix.
               destruct Hmfix as [|x y l l' r rs].
               { exact All2_dep_nil. }
               { refine (All2_dep_cons _ (aux' _ _ rs)).
                 destruct r as [Hty rest]. cbn.
                 exact (aux _ _ _ _ _ Hty). }
  Defined.

End CumulSpec0Rect.

Definition cumulSpec0_rec {cf : checker_flags} {gc : GuardChecker} typing Σ
  (P : forall Γ pb t u A, @cumulSpec0 cf gc typing Σ Γ pb t u A -> Set)
  := @cumulSpec0_rect cf gc typing Σ P.

Definition cumulSpec0_ind {cf : checker_flags} {gc : GuardChecker} typing Σ
  (P : forall Γ pb t u A, @cumulSpec0 cf gc typing Σ Γ pb t u A -> Prop)
  := @cumulSpec0_rect cf gc typing Σ P.

(* Register the eliminators for [induction]. To use the non-dependent
   principle explicitly, [revert] the indices and [apply cumulSpec0_ind_all];
   [induction ... using] does not recognize its shape. *)
Register Scheme cumulSpec0_rect as rect_dep for cumulSpec0.
Register Scheme cumulSpec0_ind  as ind_dep  for cumulSpec0.
Register Scheme cumulSpec0_rec  as rec_dep  for cumulSpec0.

(** Both legacy problem tags express conversion. Universe comparison and
    changes of the assigned type require [Conv] in either mode. *)
Lemma cumulSpec0_change_pb {cf : checker_flags} {gc : GuardChecker} typing (Σ : global_env_ext) :
  forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A ->
  forall pb', cumulSpec0 typing Σ Γ pb' t u A.
Proof.
  fix IH 6. intros Γ pb t u A c pb'.
  destruct c;
    [ eapply cumul_Trans | eapply cumul_Sym | eapply cumul_Refl | eapply cumul_Cumul
    | eapply cumul_Ind | eapply cumul_Construct | eapply cumul_Sort | eapply cumul_Const
    | eapply cumul_App | eapply cumul_Lambda | eapply cumul_Prod | eapply cumul_LetIn
    | eapply cumul_Case | eapply cumul_Proj | eapply cumul_Fix | eapply cumul_CoFix
    | eapply cumul_Prim
    | eapply cumul_beta | eapply cumul_zeta | eapply cumul_rel | eapply cumul_iota_rel
    | eapply cumul_iota_irrel | eapply cumul_fix | eapply cumul_cofix_proj
    | eapply cumul_delta | eapply cumul_proj | eapply cumul_quot_lift
    | eapply cumul_quot_ind | eapply cumul_PI
    | eapply cumul_η_fun | eapply cumul_η_record
    | eapply cumul_Raise | eapply cumul_Lower | eapply cumul_Up
    | eapply cumul_up_refl | eapply cumul_up_up | eapply cumul_up_Prod
    | eapply cumul_up_dom | eapply cumul_case_up | eapply cumul_fix_up
    | eapply cumul_cofix_up ]; eauto.
Qed.
