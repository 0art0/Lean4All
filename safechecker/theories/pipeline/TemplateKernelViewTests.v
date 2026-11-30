(* Distributed under the terms of the MIT license. *)
(** * The kernel checker's view of an input: tests

    [types_plain] and [rocq_admissible] on [nat], on [nat] with a constant
    whose type is a cast, and on [nat] whose successor names its own
    block; the theorems' assumptions are those of the checker's
    soundness. *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateKernelView TemplateKernelViewErase TemplateRocqRoundtrip.
From MetaRocq.Export Require ExportTests.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Definition nat_env : global_env := fst ExportTests.quoted_nat.
Definition nat_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
Definition nat_ind : inductive := {| inductive_mind := nat_kn; inductive_ind := 0 |}.
Definition tnat : term := tInd nat_ind [].
Definition anon : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

(** [nat] is plain: the view leaves its types unchanged. *)
Example nat_plain : types_plain nat_env = true.
Proof. vm_compute. reflexivity. Qed.

(** A constant whose type is a cast: the view removes the cast, so the
    input is not plain; its constructors are, so it is admissible. *)
Definition cast_env : global_env :=
  {| universes := nat_env.(universes); retroknowledge := nat_env.(retroknowledge);
     declarations := ((MPfile ["Tests"], "zero"), ConstantDecl
       {| cst_type := tCast tnat Cast (tSort Sort.type0); cst_body := Some (tConstruct nat_ind 0 []);
          cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}) :: nat_env.(declarations) |}.

Example cast_not_plain : types_plain cast_env = false.
Proof. vm_compute. reflexivity. Qed.

Example cast_admissible : rocq_admissible cast_env = true.
Proof. vm_compute. reflexivity. Qed.

(** [nat] whose successor has the type [nat -> nat] with [nat] named:
    the checker returns the constructor over the block's variable, so the
    input is not admissible. *)
Definition name_successor (c : constructor_body) : constructor_body :=
  if c.(cstr_arity) =? 1 then
    {| cstr_name := c.(cstr_name); cstr_args := [vass anon tnat]; cstr_indices := [];
       cstr_type := tProd anon tnat tnat; cstr_arity := 1 |}
  else c.

Definition named_nat_env : global_env :=
  {| universes := nat_env.(universes); retroknowledge := nat_env.(retroknowledge);
     declarations := map (fun '(kn, d) => (kn, match d with
       | InductiveDecl m => InductiveDecl
           {| ind_finite := m.(ind_finite); ind_npars := m.(ind_npars); ind_npars_rec := m.(ind_npars_rec); ind_params := m.(ind_params);
              ind_bodies := map (fun b =>
                {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
                   ind_type := b.(ind_type); ind_kelim := b.(ind_kelim);
                   ind_ctors := map name_successor b.(ind_ctors);
                   ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}) m.(ind_bodies);
              ind_universes := m.(ind_universes); ind_variance := m.(ind_variance) |}
       | d => d end)) nat_env.(declarations) |}.

Example named_not_admissible : rocq_admissible named_nat_env = false.
Proof. vm_compute. reflexivity. Qed.
