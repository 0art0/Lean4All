(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Inductive metadata and declaration construction

    Shared constructors for arity blocks, canonical constructor types,
    projection metadata, and their readback/extension properties. The direct
    Template checker performs checking; the older annotated worker has been
    retired. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICLiftSubst PCUICSubslet
  PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion TemplateBidirectional TemplateAnnotationSearch.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.PCUIC Require Import PCUICTelescopeType PCUICIndProjCheck PCUICConstructorType.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section IndCheck.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** ** The block of arities, and the environment it makes well formed *)
Definition arities_block (raw : Ast.Env.mutual_inductive_body)
    (params : context) (bodies : list one_inductive_body) :
    mutual_inductive_body :=
  {| ind_finite := raw.(Ast.Env.ind_finite);
     ind_npars := raw.(Ast.Env.ind_npars); ind_npars_rec := raw.(Ast.Env.ind_npars_rec);
     ind_params := params;
     ind_bodies := bodies;
     ind_universes := raw.(Ast.Env.ind_universes);
     ind_variance := raw.(Ast.Env.ind_variance) |}.

End IndCheck.



(** * Naming a block's recursive occurrences

    A Template declaration's constructor data is open over the block's
    arities, as de Bruijn references: that is what [abstract_inductive_block]
    of [PCUICToTemplate] produces when it reads a declaration back.  A PCUIC
    reference to the block is instead a [tInd] node NAMING it, so elaborating
    such data starts by naming those references, which is the inverse of that
    abstraction: a reference into the arities becomes the node, and anything
    above them loses the [ninds] slots the arities occupied.

    Readback abstracts occurrences at the declaration's universe instance.
    Explicit occurrences at other instances retain their names and universes.
    [TemplateBlockReadback] proves that naming recovers translated PCUIC
    constructor fields. *)
Fixpoint name_inductive_block (kn : kername) (ninds k : nat) (u : Instance.t)
    (t : Ast.term) : Ast.term :=
  match t with
  | Ast.tRel i =>
      if Nat.ltb i k then Ast.tRel i
      else if Nat.ltb i (k + ninds)
           then Ast.tInd (mkInd kn (ninds - S (i - k))) u
           else Ast.tRel (i - ninds)
  | Ast.tVar i => Ast.tVar i
  | Ast.tEvar n args =>
      Ast.tEvar n (List.map (name_inductive_block kn ninds k u) args)
  | Ast.tSort s => Ast.tSort s
  | Ast.tCast t ck A =>
      Ast.tCast (name_inductive_block kn ninds k u t) ck
        (name_inductive_block kn ninds k u A)
  | Ast.tProd na A B =>
      Ast.tProd na (name_inductive_block kn ninds k u A)
        (name_inductive_block kn ninds (S k) u B)
  | Ast.tLambda na A b =>
      Ast.tLambda na (name_inductive_block kn ninds k u A)
        (name_inductive_block kn ninds (S k) u b)
  | Ast.tLetIn na b A t =>
      Ast.tLetIn na (name_inductive_block kn ninds k u b)
        (name_inductive_block kn ninds k u A)
        (name_inductive_block kn ninds (S k) u t)
  | Ast.tApp f args =>
      Ast.mkApps (name_inductive_block kn ninds k u f)
        (List.map (name_inductive_block kn ninds k u) args)
  | Ast.tConst c ui => Ast.tConst c ui
  | Ast.tInd ind ui => Ast.tInd ind ui
  | Ast.tConstruct ind i ui => Ast.tConstruct ind i ui
  | Ast.tCase ci p c brs =>
      Ast.tCase ci
        {| Ast.puinst := p.(Ast.puinst);
           Ast.pparams := List.map (name_inductive_block kn ninds k u) p.(Ast.pparams);
           Ast.pcontext := p.(Ast.pcontext);
           Ast.preturn := name_inductive_block kn ninds
             (List.length p.(Ast.pcontext) + k) u p.(Ast.preturn);
           Ast.pinvert := option_map (List.map (name_inductive_block kn ninds k u))
             p.(Ast.pinvert) |}
        (name_inductive_block kn ninds k u c)
        (List.map (fun b =>
          {| Ast.bcontext := b.(Ast.bcontext);
             Ast.bbody := name_inductive_block kn ninds
               (List.length b.(Ast.bcontext) + k) u b.(Ast.bbody) |}) brs)
  | Ast.tProj pr c => Ast.tProj pr (name_inductive_block kn ninds k u c)
  | Ast.tFix defs i =>
      Ast.tFix (List.map (TemplateBasicAst.map_def
        (name_inductive_block kn ninds k u)
        (name_inductive_block kn ninds (List.length defs + k) u)) defs) i
  | Ast.tCoFix defs i =>
      Ast.tCoFix (List.map (TemplateBasicAst.map_def
        (name_inductive_block kn ninds k u)
        (name_inductive_block kn ninds (List.length defs + k) u)) defs) i
  | Ast.tInt i => Ast.tInt i
  | Ast.tFloat f => Ast.tFloat f
  | Ast.tString str => Ast.tString str
  | Ast.tNat ind value => Ast.tNat ind value
  | Ast.tStr n p x => Ast.tStr n p (name_inductive_block kn ninds k u x)
  | Ast.tArray ui elems d A =>
      Ast.tArray ui (List.map (name_inductive_block kn ninds k u) elems)
        (name_inductive_block kn ninds k u d)
        (name_inductive_block kn ninds k u A)
  end.

(** The same for a context of constructor arguments, whose declarations sit
    one deeper than the one before, as [abstract_block_context] records. *)
Definition name_block_context (kn : kername) (ninds base : nat)
    (u : Instance.t) (Γ : Ast.Env.context) : Ast.Env.context :=
  mapi (fun i d => TemplateBasicAst.map_decl
    (name_inductive_block kn ninds (base + (Nat.pred #|Γ| - i)) u) d) Γ.

(** * Checking an inductive block: one constructor

    The second stage, in the environment the first one made well formed.  A
    constructor's TYPE is not elaborated freely either: [cstr_eq] fixes its
    shape, so the canonical form is BUILT from the elaborated arguments and
    indices. The declared type's structure is checked against the input
    fields, and their certificates supply typing and readback when the
    declared arity matches. Independent type inference and annotation
    validation handle the remaining candidates. This supplies
    [on_ctype], while [cstr_eq] holds by construction.

    Nothing here mentions the block, only its parameters, its universes and
    the body's sort, so a constructor can be checked before the block that
    contains it exists.  Positivity is the exception and is a pass of its
    own, since the relation reads the block's bodies. *)

Definition cstr_decl (kn : kername) (i : nat) (u : Instance.t)
    (params : context) (s : Sort.t) (raw : Ast.Env.constructor_body)
    (args : context) (indices : list term) : constructor_body :=
  {| cstr_name := raw.(Ast.Env.cstr_name);
     cstr_args := args;
     cstr_indices := indices;
     cstr_type := cstr_canonical u kn i params args indices s;
     cstr_arity := raw.(Ast.Env.cstr_arity) |}.

(** * What a checked block says about the declaration it came from

    The constant checker states its readback by sending the checked
    declaration back with [trans_constant_body] and comparing it with the
    input.  A block cannot be stated that way: its constructor data is open
    over the block's arities as de Bruijn references, so the comparison has to
    be made against the NAMED input, which is the form the elaborator was run
    on, and which the elaborator's own adaptation results relate it to.
    Names, arities, counts, universes and sorts are compared outright, since
    they are copied from the input rather than elaborated. *)
Definition constructor_readback (kn : kername) (ninds : nat) (params : context)
    (u : Instance.t) (raw : Ast.Env.constructor_body)
    (cd : constructor_body) : Type :=
  (cd.(cstr_name) = raw.(Ast.Env.cstr_name)) ×
  (cd.(cstr_arity) = raw.(Ast.Env.cstr_arity)) ×
  context_adaptation template_adaptation
    (name_block_context kn ninds #|params| u raw.(Ast.Env.cstr_args))
    (trans_local cd.(cstr_args)) ×
  All2 (fun r a => template_adaptation r (trans a))
    (List.map (name_inductive_block kn ninds
       (#|params| + #|raw.(Ast.Env.cstr_args)|) u) raw.(Ast.Env.cstr_indices))
    cd.(cstr_indices) ×
  template_adaptation
    (name_inductive_block kn ninds 0 u raw.(Ast.Env.cstr_type))
    (trans cd.(cstr_type)).

Record block_readback (kn : kername) (raw : Ast.Env.mutual_inductive_body)
    (m : mutual_inductive_body) : Type := {
  br_finite : m.(ind_finite) = raw.(Ast.Env.ind_finite);
  br_npars : m.(ind_npars) = raw.(Ast.Env.ind_npars);
  br_universes : m.(ind_universes) = raw.(Ast.Env.ind_universes);
  br_variance : m.(ind_variance) = raw.(Ast.Env.ind_variance);
  br_params : context_adaptation template_adaptation
    raw.(Ast.Env.ind_params) (trans_local m.(ind_params));
  (** One body, as the first stage requires. *)
  br_raw_body : Ast.Env.one_inductive_body;
  br_raw_bodies : raw.(Ast.Env.ind_bodies) = [br_raw_body];
  br_body : one_inductive_body;
  br_bodies : m.(ind_bodies) = [br_body];
  br_name : br_body.(ind_name) = br_raw_body.(Ast.Env.ind_name);
  br_sort : br_body.(ind_sort) = br_raw_body.(Ast.Env.ind_sort);
  br_kelim : br_body.(ind_kelim) = Some br_raw_body.(Ast.Env.ind_kelim);
  br_relevance : br_body.(ind_relevance) = br_raw_body.(Ast.Env.ind_relevance);
  br_indices : context_adaptation template_adaptation
    br_raw_body.(Ast.Env.ind_indices) (trans_local br_body.(ind_indices));
  br_ctors : All2 (constructor_readback kn #|m.(ind_bodies)| m.(ind_params)
      (abstract_ind_instance m))
    br_raw_body.(Ast.Env.ind_ctors) br_body.(ind_ctors);
  br_projs : All2 (fun rp p => p.(proj_name) = rp.(Ast.Env.proj_name))
    br_raw_body.(Ast.Env.ind_projs) br_body.(ind_projs);
}.

Arguments br_finite {kn raw m} _.
Arguments br_npars {kn raw m} _.
Arguments br_universes {kn raw m} _.
Arguments br_variance {kn raw m} _.
Arguments br_params {kn raw m} _.
Arguments br_raw_body {kn raw m} _.
Arguments br_raw_bodies {kn raw m} _.
Arguments br_body {kn raw m} _.
Arguments br_bodies {kn raw m} _.
Arguments br_name {kn raw m} _.
Arguments br_sort {kn raw m} _.
Arguments br_kelim {kn raw m} _.
Arguments br_relevance {kn raw m} _.
Arguments br_indices {kn raw m} _.
Arguments br_ctors {kn raw m} _.
Arguments br_projs {kn raw m} _.


(** * Checking an inductive block: the assembly *)
Section Block.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

(** ** The projections a record's single constructor determines

    Their types are not elaborated either: [on_proj] fixes each one as the
    field's type with the earlier fields replaced by projections, so they are
    BUILT, and [on_projections_field_dec] confirms them.  A projection the
    constructor has no field for gets a placeholder, which that decision then
    rejects. *)
Definition field_decls (params args : context) : context :=
  smash_context [] (args ++ params).

Definition proj_sorts (params args : context) (n : nat) : list sort :=
  map (fun k => match nth_error (field_decls params args)
                       (context_assumptions args - S k) with
                | Some d => d.(decl_sort)
                | None => Sort.type0
                end) (seq 0 n).

Definition proj_body_of (kn : kername) (i : nat) (u : Instance.t)
    (params args : context) (npars : nat) (sorts : list sort) (k : nat)
    (rp : Ast.Env.projection_body) : projection_body :=
  match nth_error (field_decls params args)
          (context_assumptions args - S k) with
  | Some d =>
      {| proj_name := rp.(Ast.Env.proj_name);
         proj_relevance := d.(decl_name).(binder_relevance);
         proj_type := subst (projs (mkInd kn i) npars u
             (to_extended_list_k (smash_context [] params) 1) sorts k) 0
             (lift 1 k d.(decl_type));
         proj_sort := d.(decl_sort) |}
  | None =>
      {| proj_name := rp.(Ast.Env.proj_name); proj_relevance := Relevant;
         proj_type := tSort Sort.type0; proj_sort := Sort.type0 |}
  end.

Definition proj_bodies (kn : kername) (i : nat) (u : Instance.t)
    (params args : context) (npars : nat)
    (raws : list Ast.Env.projection_body) : list projection_body :=
  mapi (proj_body_of kn i u params args npars
          (proj_sorts params args #|raws|)) raws.

End Block.

(** * The block, assembled *)
Section Assembly.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
Context {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥).

(** Adding a declaration extends an environment, which is what carries the
    parameters and the indices into the environment the constructors are
    checked in. *)
Lemma extends_add_global_decl (g : global_env) (d : kername * global_decl) :
  extends g (add_global_decl g d).
Proof.
  split; [apply incl_cs_refl| |apply Retroknowledge.extends_refl].
  intro c. unfold lookup_envs. cbn.
  destruct (c == d.1); [exists [d.2]|exists []]; reflexivity.
Qed.

End Assembly.
