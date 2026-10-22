(* Distributed under the terms of the MIT license. *)
(** * Walking a Template global environment

    The input is unannotated Template syntax: a list of declarations in
    MetaRocq's order, most recent first.  The output is a PCUIC environment
    carrying [on_global_env], which is what [wf] is, together with a readback
    relating every checked declaration to the Template declaration it came
    from.  Nothing is assumed about the input.

    A declaration is checked in the environment that the declarations AFTER it
    in the list have built, which is what [on_global_decls] demands, so the
    walk recurses on the tail first.  The walk itself knows nothing about how
    one declaration is checked: the constant and inductive checkers are
    arguments, and so is the relation [adapt] that says what a checked term is
    allowed to change about its input.  That keeps this file independent of
    the elaborator, which has its own stack of assumptions.

    The readback is stated in Template syntax on both sides: a checked PCUIC
    declaration is sent back by [trans_global_decl] and compared with the
    input, so nothing here speaks about annotations. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateEnvUniverses.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Readback at the declaration level

    Every field is compared with the corresponding field of the input, the
    terms by [adapt] and everything else by equality.  [adapt] is the term
    search's own readback relation when the checker below is the elaborator,
    and plain equality would do for a checker that changes nothing. *)
Section Readback.
Context (adapt : Ast.term -> Ast.term -> Type).

Definition option_adaptation (raw t : option Ast.term) : Type :=
  match raw, t with
  | None, None => unit
  | Some r, Some b => adapt r b
  | _, _ => False
  end.

Definition decl_adaptation (raw d : Ast.Env.context_decl) : Type :=
  (raw.(TemplateBasicAst.decl_name) = d.(TemplateBasicAst.decl_name)) ×
  option_adaptation raw.(TemplateBasicAst.decl_body) d.(TemplateBasicAst.decl_body) ×
  adapt raw.(TemplateBasicAst.decl_type) d.(TemplateBasicAst.decl_type).

Definition context_adaptation (raw d : Ast.Env.context) : Type :=
  All2 decl_adaptation raw d.

Definition constructor_adaptation (raw d : Ast.Env.constructor_body) : Type :=
  (raw.(Ast.Env.cstr_name) = d.(Ast.Env.cstr_name)) ×
  context_adaptation raw.(Ast.Env.cstr_args) d.(Ast.Env.cstr_args) ×
  All2 adapt raw.(Ast.Env.cstr_indices) d.(Ast.Env.cstr_indices) ×
  adapt raw.(Ast.Env.cstr_type) d.(Ast.Env.cstr_type) ×
  (raw.(Ast.Env.cstr_arity) = d.(Ast.Env.cstr_arity)).

Definition projection_adaptation (raw d : Ast.Env.projection_body) : Type :=
  (raw.(Ast.Env.proj_name) = d.(Ast.Env.proj_name)) ×
  (raw.(Ast.Env.proj_relevance) = d.(Ast.Env.proj_relevance)) ×
  adapt raw.(Ast.Env.proj_type) d.(Ast.Env.proj_type).

Definition one_inductive_adaptation (raw d : Ast.Env.one_inductive_body) : Type :=
  (raw.(Ast.Env.ind_name) = d.(Ast.Env.ind_name)) ×
  context_adaptation raw.(Ast.Env.ind_indices) d.(Ast.Env.ind_indices) ×
  (raw.(Ast.Env.ind_sort) = d.(Ast.Env.ind_sort)) ×
  adapt raw.(Ast.Env.ind_type) d.(Ast.Env.ind_type) ×
  (raw.(Ast.Env.ind_kelim) = d.(Ast.Env.ind_kelim)) ×
  All2 constructor_adaptation raw.(Ast.Env.ind_ctors) d.(Ast.Env.ind_ctors) ×
  All2 projection_adaptation raw.(Ast.Env.ind_projs) d.(Ast.Env.ind_projs) ×
  (raw.(Ast.Env.ind_relevance) = d.(Ast.Env.ind_relevance)).

Definition mutual_inductive_adaptation (raw d : Ast.Env.mutual_inductive_body) : Type :=
  (raw.(Ast.Env.ind_finite) = d.(Ast.Env.ind_finite)) ×
  (raw.(Ast.Env.ind_npars) = d.(Ast.Env.ind_npars)) ×
  context_adaptation raw.(Ast.Env.ind_params) d.(Ast.Env.ind_params) ×
  All2 one_inductive_adaptation raw.(Ast.Env.ind_bodies) d.(Ast.Env.ind_bodies) ×
  (raw.(Ast.Env.ind_universes) = d.(Ast.Env.ind_universes)) ×
  (raw.(Ast.Env.ind_variance) = d.(Ast.Env.ind_variance)).

Definition constant_adaptation (raw d : Ast.Env.constant_body) : Type :=
  adapt raw.(Ast.Env.cst_type) d.(Ast.Env.cst_type) ×
  option_adaptation raw.(Ast.Env.cst_body) d.(Ast.Env.cst_body) ×
  (raw.(Ast.Env.cst_universes) = d.(Ast.Env.cst_universes)) ×
  (raw.(Ast.Env.cst_relevance) = d.(Ast.Env.cst_relevance)).

Definition global_decl_adaptation (raw d : Ast.Env.global_decl) : Type :=
  match raw, d with
  | Ast.Env.ConstantDecl a, Ast.Env.ConstantDecl b => constant_adaptation a b
  | Ast.Env.InductiveDecl a, Ast.Env.InductiveDecl b => mutual_inductive_adaptation a b
  | _, _ => False
  end.

End Readback.

(** A checked PCUIC declaration, related to the input it came from.  A
    constant is sent back by [trans_constant_body] and compared field by
    field; an inductive block is related by a parameter, because what a
    checker can say about a block depends on how it elaborates it, and
    Template terms have no decidable equality here to state the strongest
    version. *)
Definition inductive_readback : Type :=
  kername -> Ast.Env.mutual_inductive_body -> mutual_inductive_body -> Type.

Definition checked_decl_adaptation (adapt : Ast.term -> Ast.term -> Type)
    (ind_read : inductive_readback) (kn : kername)
    (raw : Ast.Env.global_decl) (d : global_decl) : Type :=
  match raw, d with
  | Ast.Env.ConstantDecl a, ConstantDecl b =>
      constant_adaptation adapt a (trans_constant_body b)
  | Ast.Env.InductiveDecl a, InductiveDecl b => ind_read kn a b
  | _, _ => False
  end.

(** ** Name clashes

    [fresh_global] is a statement about the keys alone, so it is decidable. *)
Definition fresh_global_dec (kn : kername) (decls : global_declarations) :
  {fresh_global kn decls} + {~ fresh_global kn decls}.
Proof.
  induction decls as [|[kn' d] decls ih].
  - left. constructor.
  - destruct (Classes.eq_dec kn' kn) as [->|distinct].
    + right. intro h. depelim h. contradiction.
    + destruct ih as [fresh|clash].
      * left. constructor; [exact distinct|exact fresh].
      * right. intro h. depelim h. contradiction.
Defined.

(** The universe declaration a Template declaration carries. *)
Definition raw_universes_decl (d : Ast.Env.global_decl) : universes_decl :=
  match d with
  | Ast.Env.ConstantDecl c => c.(Ast.Env.cst_universes)
  | Ast.Env.InductiveDecl m => m.(Ast.Env.ind_universes)
  end.

(** A checked declaration keeps the input's universe declaration, whatever the
    terms did, so the environment a declaration is checked in can be formed
    before the declaration is checked. *)
Lemma checked_decl_universes {adapt ind_read kn raw d} :
  (forall kn' a b, ind_read kn' a b ->
     b.(ind_universes) = a.(Ast.Env.ind_universes)) ->
  checked_decl_adaptation adapt ind_read kn raw d ->
  universes_decl_of_decl d = raw_universes_decl raw.
Proof.
  intro hu. destruct raw as [rawc|rawm], d as [c|m]; cbn; intro h.
  - exact (eq_sym (fst (snd (snd h)))).
  - exact (match h with end).
  - exact (match h with end).
  - exact (hu _ _ _ h).
Qed.

(** ** The walk

    The two checkers are arguments: each is given the environment the later
    declarations built, with its well-formedness, and answers with a PCUIC
    declaration, its own well-formedness and its readback.  [None] is an
    unsuccessful check and is not a certificate that the input is ill-formed,
    which is the same convention the term search uses. *)
Section Walk.
Context {cf : checker_flags} {gc : GuardChecker} (adapt : Ast.term -> Ast.term -> Type).

(** Both checkers take the environment's well-formedness as a PROPOSITION and
    answer with a declaration, which is data, and its certificates, which are
    propositions.  That is what the walk needs: the certificate it builds for
    one prefix is the certificate it passes to the next check. *)
Definition constant_checker : Type :=
  forall (Σ : global_env_ext), ∥ wf Σ ∥ -> forall raw : Ast.Env.constant_body,
    option (∑ d : constant_body,
      ∥ on_constant_decl (lift_typing typing) Σ d *
      constant_adaptation adapt raw (trans_constant_body d) ∥).

Definition inductive_checker (ind_read : inductive_readback) : Type :=
  forall (Σ : global_env_ext), ∥ wf Σ ∥ ->
  forall (kn : kername) (raw : Ast.Env.mutual_inductive_body),
    option (∑ m : mutual_inductive_body,
      ∥ on_inductive (lift_typing typing) Σ kn m * ind_read kn raw m ∥).

Context (ind_read : inductive_readback)
  (ind_read_universes : forall kn' a b, ind_read kn' a b ->
     b.(ind_universes) = a.(Ast.Env.ind_universes)).
Context (check_const : constant_checker) (check_ind : inductive_checker ind_read).
Context (univs : ContextSet.t) (retro : Retroknowledge.t)
  (huniv : on_global_univs univs).

Definition prefix_env (decls : global_declarations) : global_env :=
  mk_global_env univs decls retro.

Definition prefix_wf {decls}
    (h : ∥ on_global_decls (lift_typing typing) univs retro decls ∥) :
  ∥ wf (prefix_env decls) ∥ := map_squash (fun hd => (huniv, hd)) h.

Definition kn_decl_adaptation (kraw : kername * Ast.Env.global_decl)
    (kd : kername * global_decl) : Type :=
  (kraw.1 = kd.1) × ∥ checked_decl_adaptation adapt ind_read kd.1 kraw.2 kd.2 ∥.

Definition checked_declarations (raws : Ast.Env.global_declarations) : Type :=
  ∑ decls : global_declarations,
    ∥ on_global_decls (lift_typing typing) univs retro decls ∥ *
    All2 kn_decl_adaptation raws decls.

(** One declaration.  Its universe declaration is the input's, which is what
    lets the environment be formed first; [checked_decl_universes] then says
    the checked declaration carries that same one. *)
Definition check_declaration (decls : global_declarations)
    (hdecls : ∥ on_global_decls (lift_typing typing) univs retro decls ∥)
    (kn : kername) (raw : Ast.Env.global_decl) :
  option (∑ d : global_decl,
    ∥ on_global_decls_data (lift_typing typing) univs retro decls kn d ∥ *
    ∥ checked_decl_adaptation adapt ind_read kn raw d ∥).
Proof.
  destruct (fresh_global_dec kn decls) as [fresh|_]; [|exact None].
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [hudecl|_]; [|exact None].
  pose (Σ := (prefix_env decls, raw_universes_decl raw) : global_env_ext).
  pose proof (wfΣ := prefix_wf hdecls : ∥ wf Σ ∥).
  destruct raw as [rawc|rawm].
  - destruct (check_const Σ wfΣ rawc) as [[d hpf]|]; [|exact None].
    assert (hread : ∥ checked_decl_adaptation adapt ind_read kn
      (Ast.Env.ConstantDecl rawc) (ConstantDecl d) ∥) by exact (map_squash snd hpf).
    refine (Some (existT _ (ConstantDecl d) (_, hread))).
    destruct hpf as [[hd hread']]. apply sq.
    refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
    + rw (checked_decl_universes (kn := kn) ind_read_universes
        (hread' : checked_decl_adaptation adapt ind_read kn
          (Ast.Env.ConstantDecl rawc) (ConstantDecl d))).
      exact hudecl.
    + rw (checked_decl_universes (kn := kn) ind_read_universes
        (hread' : checked_decl_adaptation adapt ind_read kn
          (Ast.Env.ConstantDecl rawc) (ConstantDecl d))).
      exact hd.
  - destruct (check_ind Σ wfΣ kn rawm) as [[m hpf]|]; [|exact None].
    assert (hread : ∥ checked_decl_adaptation adapt ind_read kn
      (Ast.Env.InductiveDecl rawm) (InductiveDecl m) ∥) by exact (map_squash snd hpf).
    refine (Some (existT _ (InductiveDecl m) (_, hread))).
    destruct hpf as [[hm hread']]. apply sq.
    refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
    + rw (checked_decl_universes (kn := kn) ind_read_universes
        (hread' : checked_decl_adaptation adapt ind_read kn
          (Ast.Env.InductiveDecl rawm) (InductiveDecl m))).
      exact hudecl.
    + rw (checked_decl_universes (kn := kn) ind_read_universes
        (hread' : checked_decl_adaptation adapt ind_read kn
          (Ast.Env.InductiveDecl rawm) (InductiveDecl m))).
      exact hm.
Defined.

Fixpoint check_declarations (raws : Ast.Env.global_declarations) :
  option (checked_declarations raws).
Proof.
  destruct raws as [|[kn raw] rest].
  - refine (Some (existT _ [] (_, All2_nil))). apply sq. constructor.
  - destruct (check_declarations rest) as [[decls [hdecls readback]]|];
      [|exact None].
    destruct (check_declaration decls hdecls kn raw) as [[d [hdata hread]]|];
      [|exact None].
    refine (Some (existT _ ((kn, d) :: decls) (_, _))).
    + destruct hdecls as [hdecls0]. destruct hdata as [hdata0].
      apply sq. constructor; [exact hdecls0|exact hdata0].
    + constructor; [|exact readback]. split; [reflexivity|exact hread].
Defined.

End Walk.

(** ** The environment checker

    Success carries the PCUIC environment, its well-formedness, and the
    readback of every declaration.  The environment's own universes and
    retroknowledge are the input's: a check changes neither. *)
Definition checked_global_env {cf : checker_flags} {gc : GuardChecker}
    (adapt : Ast.term -> Ast.term -> Type) (ind_read : inductive_readback)
    (raw : Ast.Env.global_env) : Type :=
  ∑ Σ : global_env,
    ∥ wf Σ ∥ *
    (Σ.(universes) = raw.(Ast.Env.universes)) *
    (Σ.(retroknowledge) = raw.(Ast.Env.retroknowledge)) *
    All2 (kn_decl_adaptation adapt ind_read) raw.(Ast.Env.declarations)
      Σ.(declarations).

Definition check_global_env {cf : checker_flags} {gc : GuardChecker}
    {adapt : Ast.term -> Ast.term -> Type} {ind_read : inductive_readback}
    (ind_read_universes : forall kn' a b, ind_read kn' a b ->
       b.(ind_universes) = a.(Ast.Env.ind_universes))
    (check_const : constant_checker adapt)
    (check_ind : inductive_checker ind_read)
    (raw : Ast.Env.global_env) :
  option (checked_global_env adapt ind_read raw).
Proof.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [huniv|_]; [|exact None].
  destruct (check_declarations adapt ind_read ind_read_universes check_const
    check_ind raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) huniv
    raw.(Ast.Env.declarations)) as [[decls [hdecls readback]]|]; [|exact None].
  refine (Some (existT _ (prefix_env raw.(Ast.Env.universes)
    raw.(Ast.Env.retroknowledge) decls) _)).
  split; [split; [split|]|].
  - exact (map_squash (fun hd => (huniv, hd)) hdecls).
  - reflexivity.
  - reflexivity.
  - exact readback.
Defined.
