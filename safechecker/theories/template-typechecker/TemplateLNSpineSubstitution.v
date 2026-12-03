(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateLNClosing.
Import ListNotations.

(** * Substituting the arguments of a spine at once

    Substituting [x] after substituting [s] one binder deeper is the
    parallel substitution of [x :: s].  The reference substitution rebuilds
    applications, so the values of [s] have to be stable: lifting one of
    them over the binder of [x] and then substituting [x] must give the
    value back.  The body is arbitrary. *)
Module TemplateLNSpineSubstitution.

Definition stable_under (x : term) (v : term) : Prop :=
  forall k, subst [x] k ((lift0 (S k)) v) = (lift0 k) v.

Lemma subst_cons x s : Forall (stable_under x) s -> forall t k,
  subst (x :: s) k t = subst [x] k (subst s (S k) t).
Proof.
  intro stable. fix IH 1. intros t k.
  destruct t as [i|name|key args|u|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|y|str|u array default A|ind n|? ? ?];
    cbn [subst]; try reflexivity.
  - destruct (k <=? i) eqn:low.
    + apply Nat.leb_le in low. destruct (S k <=? i) eqn:above.
      * apply Nat.leb_le in above.
        replace (i - k) with (S (i - S k)) by lia. cbn [nth_error].
        destruct (nth_error s (i - S k)) as [b|] eqn:found.
        -- symmetry. exact (proj1 (Forall_forall _ _) stable b (nth_error_In _ _ found) k).
        -- apply nth_error_None in found. cbn [subst length].
           rewrite (proj2 (Nat.leb_le k (i - length s)) ltac:(lia)).
           replace (i - length s - k) with (S (i - length s - S k)) by lia.
           cbn [nth_error]. destruct (i - length s - S k); cbn [nth_error]; f_equal; lia.
      * apply Nat.leb_gt in above. assert (i = k) as -> by lia.
        rewrite Nat.sub_diag. cbn [nth_error subst].
        now rewrite Nat.leb_refl, Nat.sub_diag.
    + assert (S k <=? i = false) as -> by (apply Nat.leb_gt; apply Nat.leb_gt in low; lia).
      cbn [subst]. now rewrite low.
  - f_equal. rewrite map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite !IH.
  - now rewrite !IH.
  - now rewrite !IH.
  - now rewrite !IH.
  - rewrite TemplateLNClosing.subst_mkApps, IH. f_equal. rewrite map_map.
    induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - rewrite IH. f_equal.
    + destruct p as [instance params context ret].
      unfold map_predicate. cbn. f_equal.
      * rewrite map_map. induction params as [|param params tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
      * rewrite Nat.add_succ_r. apply IH.
      * destruct pinvert as [inverted|]; unfold option_map; [|reflexivity]. f_equal. rewrite map_map.
        induction inverted as [|arg inverted tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
    + unfold map_branches_k.
      induction branches as [|[context body] branches tail]; [reflexivity|].
      cbn [map]. change (?f (?g (?b :: ?l))) with (f (g (b :: l))).
      cbn -[subst]. f_equal; [|exact tail]. unfold map_branch. cbn -[subst]. f_equal.
      rewrite Nat.add_succ_r. apply IH.
  - now rewrite IH.
  - f_equal. rewrite map_map, !length_map.
    generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold map_def. cbn. rewrite Nat.add_succ_r. now rewrite !IH.
  - f_equal. rewrite map_map, !length_map.
    generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold map_def. cbn. rewrite Nat.add_succ_r. now rewrite !IH.
  - rewrite !IH. f_equal. rewrite map_map.
    induction array as [|arg array tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite IH.
Qed.

End TemplateLNSpineSubstitution.
