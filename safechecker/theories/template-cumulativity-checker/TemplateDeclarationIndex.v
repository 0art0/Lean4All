(* Distributed under the terms of the MIT license. *)
(** A derived declaration index.  Lists are newest first; adding the head
    after indexing the tail preserves lookup even with duplicate names and
    temporary inductive/recursor signatures. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Template Require Import Ast.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Import TemplateDeclarationIndexKey.

Module MapFacts := FMapFacts.WFacts_fun DeclarationKey Map.

Fixpoint template_lookup_list (ds : Ast.Env.global_declarations) (kn : kername)
    : option Ast.Env.global_decl :=
  match ds with
  | [] => None
  | (name, declaration) :: tail =>
      if eqb name kn then Some declaration else template_lookup_list tail kn
  end.

Fixpoint template_index_reference (ds : Ast.Env.global_declarations)
    : Map.t Ast.Env.global_decl :=
  match ds with
  | [] => Map.empty _
  | (name, declaration) :: tail =>
      Map.add (decl_key name) declaration (template_index_reference tail)
  end.

(** The callback carries equality to the canonical derived index.  Even
    different callbacks for the same environment must compute that very index.
    Extraction erases the witness, but retains the data computation. *)
Definition template_share_index (ds : Ast.Env.global_declarations)
    (compute : unit -> { index : Map.t Ast.Env.global_decl |
                         index = template_index_reference ds }) := compute tt.

Fixpoint template_index_witness (ds : Ast.Env.global_declarations)
    : { index : Map.t Ast.Env.global_decl |
        index = template_index_reference ds }.
Proof.
  refine (template_share_index ds (fun _ => _)).
  destruct ds as [|[name declaration] tail].
  - exact (@exist _ _ (Map.empty _) eq_refl).
  - destruct (template_index_witness tail) as [index same].
    refine (@exist _ _ (Map.add (decl_key name) declaration index) _).
    cbn [template_index_reference]. now rw same.
Defined.

Definition template_declaration_index (ds : Ast.Env.global_declarations) :=
  proj1_sig (template_index_witness ds).

Lemma template_declaration_index_exact ds :
  template_declaration_index ds = template_index_reference ds.
Proof. exact (proj2_sig (template_index_witness ds)). Qed.

Lemma template_index_reference_lookup ds kn :
  Map.find (decl_key kn) (template_index_reference ds) = template_lookup_list ds kn.
Proof.
  induction ds as [|[name declaration] tail ih]; cbn [template_index_reference template_lookup_list].
  - apply MapFacts.empty_o.
  - destruct (eqb name kn) eqn:same.
    + apply eqb_eq in same. subst name. apply MapFacts.add_eq_o. apply DeclarationKey.eq_refl.
    + rw MapFacts.add_neq_o.
      * intro equal. change (Kername.compare name kn = Eq) in equal. apply Kername.compare_eq in equal. subst name. rw eqb_refl in same. discriminate.
      * exact ih.
Qed.

Lemma template_declaration_index_lookup ds kn :
  Map.find (decl_key kn) (template_declaration_index ds) = template_lookup_list ds kn.
Proof.
  rw template_declaration_index_exact. apply template_index_reference_lookup.
Qed.

(** An extraction optimization may select [efficient] only with an actual
    pointwise equality proof.  The reference branch remains definitionally
    visible to the existing checker proofs and symbolic execution tests. *)
Definition template_equal_lookup (reference efficient : kername -> option Ast.Env.global_decl)
    (agreement : forall kn, efficient kn = reference kn) := reference.

Definition template_indexed_lookup (ds : Ast.Env.global_declarations) (kn : kername) :=
  Map.find (decl_key kn) (template_declaration_index ds).

Definition template_shared_lookup (ds : Ast.Env.global_declarations) :=
  template_equal_lookup (template_lookup_list ds) (template_indexed_lookup ds)
    (template_declaration_index_lookup ds).

Lemma template_shared_lookup_correct ds kn :
  template_shared_lookup ds kn = template_lookup_list ds kn.
Proof. reflexivity. Qed.

Lemma template_index_extend ds kn declaration query :
  Map.find (decl_key query) (Map.add (decl_key kn) declaration (template_declaration_index ds)) =
  template_lookup_list ((kn, declaration) :: ds) query.
Proof.
  rw template_declaration_index_exact.
  exact (template_index_reference_lookup ((kn, declaration) :: ds) query).
Qed.
