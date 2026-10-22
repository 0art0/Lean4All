(* Distributed under the terms of the MIT license. *)
(** Completeness of the environment walk, relative to declaration checkers.
    Support predicates describe declarations in PCUIC environments; they
    need not refer to checker execution or an independent Template theory. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateEnvUniverses TemplateEnvWalk.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} (adapt : Ast.term -> Ast.term -> Type)
  (ind_read : inductive_readback)
  (ind_read_universes : forall kn a b, ind_read kn a b ->
    b.(ind_universes) = a.(Ast.Env.ind_universes))
  (check_const : constant_checker adapt) (check_ind : inductive_checker ind_read)
  (supports_constant : global_env_ext -> Ast.Env.constant_body -> Type)
  (supports_inductive : global_env_ext -> kername -> Ast.Env.mutual_inductive_body -> Type).

Definition supports_declaration Σ kn raw : Type :=
  match raw with
  | Ast.Env.ConstantDecl c => supports_constant Σ c
  | Ast.Env.InductiveDecl m => supports_inductive Σ kn m
  end.

Context (constant_complete : forall Σ hw raw, supports_constant Σ raw ->
    {result & check_const Σ hw raw = Some result})
  (inductive_complete : forall Σ hw kn raw, supports_inductive Σ kn raw ->
    {result & check_ind Σ hw kn raw = Some result}).

Lemma declaration_readback_fresh kn raws decls
    (read : All2 (kn_decl_adaptation adapt ind_read) raws decls)
    (names : Forall (fun d => d.1 <> kn) raws) : fresh_global kn decls.
Proof.
  induction read as [|[rawkn raw] [outkn out] raws decls [same read_head] read ih].
  - constructor.
  - inversion names as [|entry rest different tail]; subst.
    cbn in same, different. constructor.
    + now rw -same.
    + exact (ih tail).
Qed.

Section Declarations.
Context (univs : ContextSet.t) (retro : Retroknowledge.t) (huniv : on_global_univs univs).

(** Support must survive replacement of a prefix by its checked readback.
    This exposes precisely the global-environment transport obligation: local
    typing in one reference prefix alone does not discharge it. *)
Inductive supported_declarations : Ast.Env.global_declarations -> Type :=
| supported_nil : supported_declarations []
| supported_cons kn raw rest :
    supported_declarations rest ->
    on_udecl univs (raw_universes_decl raw) ->
    Forall (fun d => d.1 <> kn) rest ->
    (forall decls, ∥ on_global_decls (lift_typing typing) univs retro decls ∥ ->
      All2 (kn_decl_adaptation adapt ind_read) rest decls ->
      supports_declaration (prefix_env univs retro decls, raw_universes_decl raw) kn raw) ->
    supported_declarations ((kn, raw) :: rest).

Lemma check_declaration_complete decls hdecls kn raw
    (fresh : fresh_global kn decls) (universes_ok : on_udecl univs (raw_universes_decl raw))
    (supported : supports_declaration (prefix_env univs retro decls, raw_universes_decl raw) kn raw) :
  {result & check_declaration adapt ind_read ind_read_universes check_const check_ind
    univs retro huniv decls hdecls kn raw = Some result}.
Proof.
  unfold check_declaration.
  destruct (fresh_global_dec kn decls) as [yes|no]; [|contradiction].
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [yes_univs|no_univs]; [|contradiction].
  destruct raw as [c|m]; cbn [supports_declaration] in supported |- *.
  - destruct (constant_complete (prefix_env univs retro decls, c.(Ast.Env.cst_universes))
      (prefix_wf univs retro huniv hdecls) c supported) as [[d hd] found]. rw found.
    eexists. reflexivity.
  - destruct (inductive_complete (prefix_env univs retro decls, m.(Ast.Env.ind_universes))
      (prefix_wf univs retro huniv hdecls) kn m supported) as [[m' hm] found]. rw found.
    eexists. reflexivity.
Qed.

Theorem check_declarations_complete raws (supported : supported_declarations raws) :
  {result & check_declarations adapt ind_read ind_read_universes check_const check_ind
    univs retro huniv raws = Some result}.
Proof.
  induction supported as [|kn raw rest support_tail ih universes_ok names compatible_prefixes].
  - eexists. reflexivity.
  - destruct ih as [[decls [hdecls readback]] found_tail].
    destruct (check_declaration_complete decls hdecls kn raw
      (declaration_readback_fresh kn rest decls readback names)
      universes_ok (compatible_prefixes decls hdecls readback)) as [[d [hd hr]] found_head].
    cbn [check_declarations]. rw found_tail found_head. eexists. reflexivity.
Qed.
End Declarations.

Theorem check_global_env_complete raw (universes_ok : on_global_univs raw.(Ast.Env.universes))
    (supported : supported_declarations raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
      raw.(Ast.Env.declarations)) :
  {result & check_global_env ind_read_universes check_const check_ind raw = Some result}.
Proof.
  unfold check_global_env.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [yes|no]; [|contradiction].
  destruct (check_declarations_complete _ _ yes _ supported) as [[decls [hdecls readback]] found].
  rw found. eexists. reflexivity.
Qed.
End Completeness.
