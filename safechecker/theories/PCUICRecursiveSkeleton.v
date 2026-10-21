(* Distributed under the terms of the MIT license. *)
(** The syntactic recursive-block checks ignore reconstructed annotations,
    provided the computational skeleton (including saturation) is preserved. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICLiftSubst PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition recursive_skeleton_context : context -> context :=
  map_context_su (fun _ => Sort.type0) annotation_skeleton.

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

Lemma recursive_skeleton_decompose_prod_assum Γ t :
  decompose_prod_assum (recursive_skeleton_context Γ) (annotation_skeleton t) =
  (recursive_skeleton_context (fst (decompose_prod_assum Γ t)),
   annotation_skeleton (snd (decompose_prod_assum Γ t))).
Proof.
  induction t in Γ |- * using term_forall_list_ind;
    cbn [annotation_skeleton decompose_prod_assum]; try reflexivity.
  - exact (IHt2 (Γ ,, vass n sA t1)).
  - exact (IHt3 (Γ ,, vdef n sB t1 t2)).
Qed.

Lemma recursive_skeleton_destInd t : destInd (annotation_skeleton t) = destInd t.
Proof. destruct t; reflexivity. Qed.

Lemma recursive_skeleton_isLambda t : isLambda (annotation_skeleton t) = isLambda t.
Proof. destruct t; reflexivity. Qed.

Lemma check_one_cofix_skeleton d : check_one_cofix (skeleton_def d) = check_one_cofix d.
Proof.
  destruct d as [na ty b arg s]. unfold check_one_cofix, skeleton_def, map_def_su.
  cbn [dtype]. rw (recursive_skeleton_decompose_prod_assum [] ty).
  destruct (decompose_prod_assum [] ty) as [ctx result]. cbn.
  now rw recursive_skeleton_destInd.
Qed.

Lemma check_one_fix_skeleton d : check_one_fix (skeleton_def d) = check_one_fix d.
Proof.
  destruct d as [na ty b arg s]. unfold check_one_fix, skeleton_def, map_def_su.
  cbn [dtype rarg]. rw (recursive_skeleton_decompose_prod_assum [] ty).
  destruct (decompose_prod_assum [] ty) as [ctx result]. cbn.
  rw -(recursive_skeleton_smash_context [] ctx).
  unfold recursive_skeleton_context, map_context_su.
  rw -map_rev nth_error_map.
  destruct (nth_error (List.rev (smash_context [] ctx)) arg) as [decl|]; [|reflexivity].
  cbn. now rw recursive_skeleton_destInd.
Qed.

Theorem wf_cofixpoint_skeleton Σ ds :
  wf_cofixpoint Σ (map skeleton_def ds) = wf_cofixpoint Σ ds.
Proof.
  unfold wf_cofixpoint, wf_cofixpoint_gen. rw map_map.
  assert (checks : map (check_one_cofix ∘ skeleton_def) ds = map check_one_cofix ds).
  { apply map_ext. exact check_one_cofix_skeleton. }
  now rw checks.
Qed.

Theorem wf_fixpoint_skeleton Σ ds :
  wf_fixpoint Σ (map skeleton_def ds) = wf_fixpoint Σ ds.
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen. rw forallb_map map_map.
  assert (checks : map (check_one_fix ∘ skeleton_def) ds = map check_one_fix ds).
  { apply map_ext. exact check_one_fix_skeleton. }
  rw checks. f_equal. apply forallb_ext. intros d. apply recursive_skeleton_isLambda.
Qed.

Corollary wf_cofixpoint_same_skeleton Σ ds out
    (same : map skeleton_def ds = map skeleton_def out) :
  wf_cofixpoint Σ ds = wf_cofixpoint Σ out.
Proof. rw -(wf_cofixpoint_skeleton Σ ds) same wf_cofixpoint_skeleton. reflexivity. Qed.

Corollary wf_fixpoint_same_skeleton Σ ds out
    (same : map skeleton_def ds = map skeleton_def out) :
  wf_fixpoint Σ ds = wf_fixpoint Σ out.
Proof. rw -(wf_fixpoint_skeleton Σ ds) same wf_fixpoint_skeleton. reflexivity. Qed.
