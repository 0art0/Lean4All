(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Arith Lia BinPos.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax.
Import ListNotations.

Module TemplateLNClosing.
Import TemplateLN.

(** These two reference-syntax identities are proved locally so the M0 core
    does not depend on conversion-checker correctness or its assumptions. *)
Lemma lift_mkApps n k f args :
  Ast.lift n k (Ast.mkApps f args) =
  Ast.mkApps (Ast.lift n k f) (map (Ast.lift n k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  now rewrite map_app.
Qed.

Lemma subst_mkApps values k f args :
  Ast.subst values k (Ast.mkApps f args) =
  Ast.mkApps (Ast.subst values k f) (map (Ast.subst values k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  rewrite map_app. now rewrite <- AstUtils.mkApps_app.
Qed.

(** Locally closed arguments can move under binders without touching their
    free names. Closing performs exactly the reference de Bruijn lifting. *)
Lemma close_lift t : forall k n rho,
  scoped k t ->
  close_at (k + n) rho t = Ast.lift n k (close_at k rho t).
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros k n rho H;
    cbn [scoped close_at Ast.lift] in *; try reflexivity.
  - assert (Nat.leb k i = false) as small by (apply Nat.leb_gt; lia).
    now rewrite small.
  - assert (Nat.leb k (k + rho fv) = true) as large by (apply Nat.leb_le; lia).
    rewrite large. f_equal. lia.
  - destruct H as [HA HB]. f_equal; [apply IHA; assumption|].
    replace (S (k + n)) with (S k + n) by lia. now apply IHB.
  - destruct H as [HA Hb]. f_equal; [apply IHA; assumption|].
    replace (S (k + n)) with (S k + n) by lia. now apply IHB.
  - destruct H as [Hv [HA Hb]]. f_equal; try (apply IHv; assumption);
      try (apply IHA; assumption).
    replace (S (k + n)) with (S k + n) by lia. now apply IHB.
  - destruct H as [Hf Hargs]. apply fold_scoped_Forall in Hargs. rewrite lift_mkApps. f_equal.
    + now apply IHf.
    + rewrite map_map. apply map_ext_in. intros a present.
      pose proof ((proj1 (Forall_forall _ _) IHargs) a present) as IH.
      apply IH. now apply (proj1 (Forall_forall _ _) Hargs).
  - f_equal. now apply IHc.
Qed.

(** Main M0 substitution identity. The source closing depth reserves the
    binders removed by parallel substitution; values are newest binder first.
    Local closure of values is essential, but free names are allowed. *)
Theorem close_instantiate_at t : forall k values rho,
  Forall locally_closed values ->
  close_at k rho (instantiate_at k values t) =
  Ast.subst (map (close rho) values) k
    (close_at (k + length values) rho t).
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros k values rho Hclosed;
    cbn [instantiate_at close_at Ast.subst]; try reflexivity.
  - destruct (Nat.leb k i) eqn:inside; [|reflexivity].
    rewrite nth_error_map.
    destruct (nth_error values (i - k)) eqn:found; cbn.
    + apply nth_error_In in found as present.
      apply (proj1 (Forall_forall _ _) Hclosed) in present.
      exact (close_lift t 0 k rho present).
    + now rewrite length_map.
  - assert (Nat.leb k (k + length values + rho fv) = true) as large
      by (apply Nat.leb_le; lia).
    rewrite large.
    assert (nth_error (map (close rho) values)
      (k + length values + rho fv - k) = None) as outside.
    { apply nth_error_None. rewrite length_map. lia. }
    rewrite outside, length_map. f_equal. lia.
  - f_equal; [now apply IHA|].
    replace (S (k + length values)) with (S k + length values) by lia.
    now apply IHB.
  - f_equal; [now apply IHA|].
    replace (S (k + length values)) with (S k + length values) by lia.
    now apply IHB.
  - f_equal; try (now apply IHv); try (now apply IHA).
    replace (S (k + length values)) with (S k + length values) by lia.
    now apply IHB.
  - rewrite subst_mkApps. f_equal; [now apply IHf|].
    rewrite !map_map. apply map_ext_in. intros a present.
    pose proof ((proj1 (Forall_forall _ _) IHargs) a present) as IH.
    now apply IH.
  - f_equal. now apply IHc.
Qed.

Corollary close_instantiate_spine body args rho :
  Forall locally_closed args ->
  close rho (instantiate_spine args body) =
  Ast.subst (rev (map (close rho) args)) 0 (close_at (length args) rho body).
Proof.
  intro closed. unfold instantiate_spine, instantiate, close.
  rewrite close_instantiate_at.
  - now rewrite length_rev, map_rev.
  - now apply Forall_rev.
Qed.

(** Single beta and zeta substitution use exactly the reference operation.
    This is a syntactic identity, not yet the typed PCUIC [reaches] theorem. *)
Corollary close_single_substitution body value rho :
  locally_closed value ->
  close rho (instantiate [value] body) =
  Ast.subst [close rho value] 0 (close_at 1 rho body).
Proof.
  intro closed. apply (close_instantiate_at body 0 [value] rho).
  now constructor; [|constructor].
Qed.

Theorem close_abstract t : forall x k rho,
  close_at (S k) rho (abstract_at x k t) = close_at k (extend x rho) t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros x k rho;
    cbn [abstract_at close_at]; try reflexivity.
  - unfold extend. destruct (Pos.eqb x fv); cbn; f_equal; lia.
  - f_equal; [apply IHA|apply IHB].
  - f_equal; [apply IHA|apply IHB].
  - f_equal; [apply IHv|apply IHA|apply IHB].
  - f_equal; [apply IHf|].
    rewrite map_map. apply map_ext_in. intros a present.
    exact ((proj1 (Forall_forall _ _) IHargs) a present x k rho).
  - f_equal. apply IHc.
Qed.

Theorem instantiate_abstract t : forall x k,
  scoped k t -> instantiate_at k [fvar x] (abstract_at x k t) = t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros x k closed;
    cbn [scoped abstract_at instantiate_at] in *; try reflexivity.
  - assert (Nat.leb k i = false) as small by (apply Nat.leb_gt; lia).
    now rewrite small.
  - destruct (Pos.eqb x fv) eqn:same; [|reflexivity].
    apply Pos.eqb_eq in same; subst. cbn [instantiate_at].
    now rewrite Nat.leb_refl, Nat.sub_diag.
  - destruct closed. f_equal; [now apply IHA|now apply IHB].
  - destruct closed. f_equal; [now apply IHA|now apply IHB].
  - destruct closed as [? [? ?]]. f_equal;
      [now apply IHv|now apply IHA|now apply IHB].
  - destruct closed as [Hf Hargs]. apply fold_scoped_Forall in Hargs. f_equal; [now apply IHf|].
    rewrite map_map. transitivity (map (fun a => a) args).
    + apply map_ext_in. intros a present.
      pose proof ((proj1 (Forall_forall _ _) IHargs) a present) as IH.
      apply IH. now apply (proj1 (Forall_forall _ _) Hargs).
    + apply map_id.
  - f_equal. now apply IHc.
Qed.

Lemma instantiate_empty t : forall k, instantiate_at k [] t = t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intro k;
    cbn [instantiate_at]; try reflexivity.
  - destruct (Nat.leb k i); [destruct (i - k); cbn; f_equal; lia|reflexivity].
  - now rewrite IHA, IHB.
  - now rewrite IHA, IHB.
  - now rewrite IHv, IHA, IHB.
  - rewrite IHf. f_equal. transitivity (map (fun a => a) args).
    + apply map_ext_in. intros a present.
      exact ((proj1 (Forall_forall _ _) IHargs) a present k).
    + apply map_id.
  - now rewrite IHc.
Qed.

(** Closing already canonicalizes application spines. This matters because
    the reference beta-spine algorithm applies empty substitution to earlier
    arguments while accumulating a simultaneous substitution. *)
Lemma close_subst_empty t rho : Ast.subst [] 0 (close rho t) = close rho t.
Proof.
  pose proof (close_instantiate_at t 0 [] rho (Forall_nil _)) as same.
  cbn [length map] in same. rewrite instantiate_empty in same.
  now symmetry.
Qed.

Theorem abstract_instantiate_fresh t : forall x k,
  scoped (S k) t -> fresh x t ->
  abstract_at x k (instantiate_at k [fvar x] t) = t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros x k bounded unused;
    cbn [scoped fresh instantiate_at abstract_at] in *; try reflexivity.
  - destruct (Nat.leb k i) eqn:inside; [|reflexivity].
    apply Nat.leb_le in inside. assert (i = k) by lia. subst i.
    rewrite Nat.sub_diag. cbn [nth_error abstract_at]. now rewrite Pos.eqb_refl.
  - assert (Pos.eqb x fv = false) as different by (apply Pos.eqb_neq; assumption).
    now rewrite different.
  - destruct bounded, unused. f_equal; [now apply IHA|now apply IHB].
  - destruct bounded, unused. f_equal; [now apply IHA|now apply IHB].
  - destruct bounded as [? [? ?]], unused as [? [? ?]]. f_equal;
      [now apply IHv|now apply IHA|now apply IHB].
  - destruct bounded as [Hf Hargs], unused as [Uf Uargs].
    apply fold_scoped_Forall in Hargs. apply fold_fresh_Forall in Uargs.
    f_equal; [now apply IHf|].
    rewrite map_map. transitivity (map (fun a => a) args).
    + apply map_ext_in. intros a present.
      apply ((proj1 (Forall_forall _ _) IHargs) a present).
      * exact ((proj1 (Forall_forall _ _) Hargs) a present).
      * exact ((proj1 (Forall_forall _ _) Uargs) a present).
    + apply map_id.
  - f_equal. now apply IHc.
Qed.

(** Entering a binder with a fresh free variable and closing in the extended
    assignment recovers precisely the original body under that binder. *)
Theorem close_open_fresh t x k rho : scoped (S k) t -> fresh x t ->
  close_at k (extend x rho) (instantiate_at k [fvar x] t) = close_at (S k) rho t.
Proof.
  intros bounded unused. rewrite <- close_abstract.
  now rewrite abstract_instantiate_fresh.
Qed.

Fixpoint extend_many (names : list positive) (rho : closing) : closing :=
  match names with
  | [] => rho
  | x :: older => extend x (extend_many older rho)
  end.

Lemma extend_many_found names rho i x :
  NoDup names -> nth_error names i = Some x -> extend_many names rho x = i.
Proof.
  revert i. induction names as [|a older IH]; intros [|i] unique found;
    cbn [nth_error] in found; try discriminate.
  - injection found as <-. change ((if Pos.eqb a a then 0 else S (extend_many older rho a)) = 0). now rewrite Pos.eqb_refl.
  - inversion unique as [|? ? absent older_unique]; subst.
    assert (different : a <> x) by (intro same; subst x; apply absent; now apply nth_error_In in found).
    change ((if Pos.eqb a x then 0 else S (extend_many older rho x)) = S i).
    rewrite (proj2 (Pos.eqb_neq a x) different).
    now rewrite (IH i older_unique found).
Qed.

Lemma extend_many_absent names rho x :
  ~ In x names -> extend_many names rho x = length names + rho x.
Proof.
  induction names as [|a older IH]; cbn [extend_many extend length]; [reflexivity|].
  intros absent. assert (different : a <> x) by (intro same; apply absent; now left).
  change ((if Pos.eqb a x then 0 else S (extend_many older rho x)) = S (length older + rho x)).
  rewrite (proj2 (Pos.eqb_neq a x) different).
  rewrite IH by (intro present; apply absent; now right). reflexivity.
Qed.

(** Names and substitutions are both newest binder first. *)
Lemma close_open_many t : forall names k rho,
  NoDup names -> scoped (k + length names) t -> Forall (fun x => fresh x t) names ->
  close_at k (extend_many names rho) (instantiate_at k (map fvar names) t) =
  close_at (k + length names) rho t.
Proof.
  induction t as [i|x|s|key u|ind u|ind j u|ind n|
    na A B IH_A IH_B|na A b IH_A IH_b|na v A b IH_v IH_A IH_b|
    f args IH_f IH_args|p c IH_c] using term_induction;
    intros names k rho unique scoped_t fresh_t;
    cbn [scoped instantiate_at close_at] in *; try reflexivity.
  - destruct (Nat.leb k i) eqn:inside; [|reflexivity].
    apply Nat.leb_le in inside.
    rewrite nth_error_map.
    destruct (nth_error names (i - k)) as [name|] eqn:found.
    + cbn [option_map close_at].
      rewrite (extend_many_found names rho (i - k) name unique found).
      f_equal. lia.
    + apply nth_error_None in found. lia.
  - assert (absent : ~ In x names).
    { intro present.
      pose proof ((proj1 (Forall_forall _ _) fresh_t) x present) as different.
      exact (different eq_refl). }
    rewrite extend_many_absent by exact absent. now rewrite Nat.add_assoc.
  - destruct scoped_t as [scoped_A scoped_B].
    rewrite (IH_A names k rho unique scoped_A), (IH_B names (S k) rho unique scoped_B).
    all: try reflexivity; apply Forall_forall; intros x occurs;
      pose proof ((proj1 (Forall_forall _ _) fresh_t) x occurs) as H; cbn [fresh] in H; tauto.
  - destruct scoped_t as [scoped_A scoped_b].
    rewrite (IH_A names k rho unique scoped_A), (IH_b names (S k) rho unique scoped_b).
    all: try reflexivity; apply Forall_forall; intros x occurs;
      pose proof ((proj1 (Forall_forall _ _) fresh_t) x occurs) as H; cbn [fresh] in H; tauto.
  - destruct scoped_t as [scoped_v [scoped_A scoped_b]].
    rewrite (IH_v names k rho unique scoped_v), (IH_A names k rho unique scoped_A),
      (IH_b names (S k) rho unique scoped_b).
    all: try reflexivity; apply Forall_forall; intros x occurs;
      pose proof ((proj1 (Forall_forall _ _) fresh_t) x occurs) as H; cbn [fresh] in H; tauto.
  - destruct scoped_t as [scoped_f scoped_args]. apply fold_scoped_Forall in scoped_args.
    rewrite (IH_f names k rho unique scoped_f).
    2:{ apply Forall_forall. intros x occurs.
        pose proof ((proj1 (Forall_forall _ _) fresh_t) x occurs) as [H _]. exact H. }
    f_equal. rewrite map_map. apply map_ext_in. intros a present.
    apply ((proj1 (Forall_forall _ _) IH_args) a present names k rho unique).
    + exact ((proj1 (Forall_forall _ _) scoped_args) a present).
    + apply Forall_forall. intros x occurs.
      pose proof ((proj1 (Forall_forall _ _) fresh_t) x occurs) as [_ H].
      apply fold_fresh_Forall in H. exact ((proj1 (Forall_forall _ _) H) a present).
  - f_equal. now apply IH_c.
Qed.

End TemplateLNClosing.
