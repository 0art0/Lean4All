(* Distributed under the terms of the MIT license. *)
(** * What the Template normal form identifies: tests

    [erased] relates a cast to its term and the eta-expansion of a
    constructor to the constructor, and nothing it is not told to:
    [tRel 0] and [tRel 1] are not [erased] ([norm_term_erased] separates
    them), and neither are [Nat.add] and its mutation with another body
    ([norm_template_erased]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonCodec ExportJsonEnv TemplateContract TemplateErase ExportTests.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Example erased_cast t k A : erased (tCast t k A) t.
Proof. exists t. split; [apply er_cast|apply er_refl]. Qed.

Definition tS := tConstruct ind_nat 1 [].

(** [fun n : nat => S n] is [S]. *)
Example erased_eta : erased (tLambda (na "n") tnat (tApp tS [tRel 0])) tS.
Proof.
  exists tS. split; [|apply er_refl].
  exact (er_eta [vass (na "n") tnat] tS ltac:(discriminate) eq_refl).
Qed.

(** [fun n : nat => S (S n)] is not [S]: its normal form is itself. *)
Example not_erased_eta : ~ erased (tLambda (na "n") tnat (tApp tS [tApp tS [tRel 0]])) tS.
Proof.
  intros h.
  apply (proj2 (norm_term_erased (tLambda (na "n") tnat (tApp tS [tApp tS [tRel 0]])) tS eq_refl eq_refl)) in h.
  vm_compute in h. discriminate.
Qed.

Example erased_not_total : ~ erased (tRel 0) (tRel 1).
Proof.
  intros h. apply (proj2 (norm_term_erased (tRel 0) (tRel 1) eq_refl eq_refl)) in h. vm_compute in h. discriminate.
Qed.

(** ** Environments: [Nat.add] against a changed body *)

Definition add_env : global_env := fst quoted_add.

Definition set_body (b : term) (kd : kername * global_decl) : kername * global_decl :=
  match snd kd with
  | ConstantDecl c =>
    (fst kd, ConstantDecl {| cst_type := c.(cst_type); cst_body := Some b;
                              cst_universes := c.(cst_universes); cst_relevance := c.(cst_relevance);
                              cst_quot := c.(cst_quot) ; cst_height := c.(cst_height); cst_abbrev := c.(cst_abbrev); cst_opaque := c.(cst_opaque)  |})
  | InductiveDecl _ => kd
  end.

Definition changed : global_env :=
  {| universes := add_env.(universes);
     declarations := match add_env.(declarations) with
                     | [] => []
                     | kd :: ds => set_body (tLambda (na "n") tnat (tLambda (na "m") tnat (tRel 0))) kd :: ds
                     end;
     retroknowledge := add_env.(retroknowledge) |}.

Example add_env_exportable : exportable_env add_env = true.
Proof. vm_compute. reflexivity. Qed.

Example changed_exportable : exportable_env changed = true.
Proof. vm_compute. reflexivity. Qed.

Example add_erased_self : env_erased add_env add_env.
Proof. apply norm_template_erased; [exact add_env_exportable|exact add_env_exportable|reflexivity]. Qed.

Example changed_not_erased : ~ env_erased add_env changed.
Proof.
  intros h. apply norm_template_erased in h; [|exact add_env_exportable|exact changed_exportable].
  assert (e : String.eqb (print_env (norm_template add_env)) (print_env (norm_template changed)) = false)
    by (vm_compute; reflexivity).
  rewrite h in e. rewrite (proj2 (ExportJsonCodec.string_eqb_spec _ _) eq_refl) in e. discriminate.
Qed.
