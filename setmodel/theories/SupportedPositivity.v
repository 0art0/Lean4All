(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation.
From MetaRocq.SetModel Require Import SupportedSpec.
From Stdlib Require Import ssreflect.
Import PCUICEnvironment.

Lemma prod_ind_shape_mkApps_app kn f l :
  l <> [] -> prod_ind_shape kn (mkApps f l) = false.
Proof.
  induction l as [|a l IH] in f |- *; [congruence|]. intros _. cbn.
  destruct l as [|a' l]; [reflexivity|]. apply IH. discriminate.
Qed.

Lemma prod_ind_shape_mkApps_fix kn mfix idx l :
  prod_ind_shape kn (mkApps (tFix mfix idx) l) = false.
Proof. destruct l as [|a l]; [reflexivity|]. apply prod_ind_shape_mkApps_app. discriminate. Qed.

Lemma prod_ind_shape_subst kn s k t :
  forallb (no_ind_occ kn) s -> prod_ind_shape kn t -> prod_ind_shape kn (subst s k t).
Proof.
  intros hs. induction t in k |- *; cbn; try discriminate.
  - apply IHt2.
  - intros h. apply andb_and in h as [h hB]. apply andb_and in h as [hb hA].
    rw (no_ind_occ_subst kn t1 s k hs hb) (no_ind_occ_subst kn t2 s k hs hA).
    cbn. exact (IHt3 _ hB).
  - trivial.
Qed.

Lemma prod_ind_shape_zeta kn na s b A B T :
  prod_ind_shape kn (tLetIn na s b A B T) -> prod_ind_shape kn (subst [b] 0 B).
Proof.
  cbn. intros h. apply andb_and in h as [h hB]. apply andb_and in h as [hb hA].
  apply prod_ind_shape_subst; [cbn; now rw hb|exact hB].
Qed.

(** Count the binders on a recursive field spine. Lets bind variables but
    introduce no function argument; this measure supports structural proofs. *)
Fixpoint recursive_spine_depth (t : term) : nat :=
  match t with
  | tProd _ _ _ _ B | tLetIn _ _ _ _ B _ => S (recursive_spine_depth B)
  | _ => 0
  end.

Lemma recursive_spine_depth_subst kn values k t :
  prod_ind_shape kn t ->
  recursive_spine_depth (subst values k t) = recursive_spine_depth t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - intros shape. now rw (IHt2 _ shape).
  - intros shape. apply andb_and in shape as [_ body]. now rw (IHt3 _ body).
  - reflexivity.
Qed.

(** Substitution of block-free values preserves supported telescopes. *)
Lemma plain_tel_subst_values kn values k Δ :
  forallb (no_ind_occ kn) values -> plain_tel kn Δ ->
  plain_tel kn (subst_context values k Δ).
Proof.
  intros free. induction Δ as [|d Δ IH]; intros plain; [constructor|].
  inversion plain as [|? ? [body field] rest]; subst.
  rw subst_context_snoc. constructor; [|exact (IH rest)].
  destruct d as [na [value|] A sd]; cbn in *; split.
  - exact (no_ind_occ_subst _ _ _ _ free body).
  - discriminate.
  - reflexivity.
  - intros _. specialize (field eq_refl). apply orb_true_iff in field as [absent|shape]; apply orb_true_iff.
    + left. exact (no_ind_occ_subst _ _ _ _ free absent).
    + right. exact (prod_ind_shape_subst _ _ _ _ free shape).
Qed.
