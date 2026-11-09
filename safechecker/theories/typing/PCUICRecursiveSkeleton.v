(* Distributed under the terms of the MIT license. *)
(** The skeleton of a recursive context commutes with substitution and
    smashing. The skeleton erases lifts while the syntactic recursive-block
    checks stop at a lift, so those checks are not invariant under equal
    skeletons. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICLiftSubst PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySpec.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma recursive_skeleton_context_subst σ k Γ :
  recursive_skeleton_context (subst_context σ k Γ) =
  subst_context (map annotation_skeleton σ) k (recursive_skeleton_context Γ).
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; [reflexivity| |];
    unfold recursive_skeleton_context, map_context_su in *;
    rw !subst_context_snoc;
    cbn [snoc map subst_decl map_decl map_decl_su];
    rw IH !length_map; unfold snoc, subst_decl, map_decl, map_decl_su;
    cbn; now rw !annotation_skeleton_subst.
Qed.

Lemma recursive_skeleton_smash_context Γ Δ :
  recursive_skeleton_context (smash_context Γ Δ) =
  smash_context (recursive_skeleton_context Γ) (recursive_skeleton_context Δ).
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in Γ |- *; [reflexivity| |].
  - change (recursive_skeleton_context (smash_context (subst_context [b] 0 Γ) Δ) =
      smash_context (subst_context [annotation_skeleton b] 0
        (recursive_skeleton_context Γ)) (recursive_skeleton_context Δ)).
    rw IH recursive_skeleton_context_subst. reflexivity.
  - change (recursive_skeleton_context (smash_context
        (Γ ++ [vass na s ty]) Δ) =
      smash_context (recursive_skeleton_context Γ ++
        [vass na Sort.type0 (annotation_skeleton ty)]) (recursive_skeleton_context Δ)).
    rw IH. unfold recursive_skeleton_context, map_context_su. now rw map_app.
Qed.
