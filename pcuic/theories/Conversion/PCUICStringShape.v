(** * The shape of a string literal's expansion

    The expansion a string literal carries ([PCUICTyping.type_Str]) keeps
    its shape ([PCUICEraseAnnotations.string_shape]) under renamings,
    substitutions and universe instances: the heads of the shape are closed
    and, the names being universe closed, unchanged. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICSigmaCalculus PCUICEraseAnnotations PCUICRenameConv PCUICInstConv PCUICClosed.
From Stdlib Require Import ssreflect ssrbool.

Lemma spine_of_rename f t h args : spine_of t h args ->
  spine_of (rename f t) (rename f h) (map (rename f) args).
Proof.
  induction 1; cbn [rename]; try constructor; auto.
  rw map_app. now constructor.
Qed.

Lemma string_list_shape_rename f n p l :
  string_list_shape n p l -> string_list_shape n p (rename f l).
Proof.
  induction p as [|c p IH] in l |- *; cbn [string_list_shape].
  - intros [ch [hl hch]]. exists (rename f ch). split.
    + exact (spine_of_rename f _ _ _ hl).
    + exact (spine_of_rename f _ _ _ hch).
  - intros [ch [x [v [rest [hl [hch [hx [hv hr]]]]]]]].
    exists (rename f ch), (rename f x), (rename f v), (rename f rest). repeat split.
    + exact (spine_of_rename f _ _ _ hl).
    + exact (spine_of_rename f _ _ _ hch).
    + exact (spine_of_rename f _ _ _ hx).
    + exact (spine_of_rename f _ _ _ hv).
    + exact (IH _ hr).
Qed.

Lemma string_shape_rename f n p e :
  string_shape n p e -> string_shape n p (rename f e).
Proof.
  intros [l [hl hs]]. exists (rename f l). split.
  - exact (spine_of_rename f _ _ _ hl).
  - exact (string_list_shape_rename f n p l hs).
Qed.

Lemma spine_of_inst σ t h args : spine_of t h args ->
  spine_of (inst σ t) (inst σ h) (map (inst σ) args).
Proof.
  induction 1; cbn [inst]; try constructor; auto.
  rw map_app. now constructor.
Qed.

Lemma string_list_shape_inst σ n p l :
  string_list_shape n p l -> string_list_shape n p (inst σ l).
Proof.
  induction p as [|c p IH] in l |- *; cbn [string_list_shape].
  - intros [ch [hl hch]]. exists (inst σ ch). split.
    + exact (spine_of_inst σ _ _ _ hl).
    + exact (spine_of_inst σ _ _ _ hch).
  - intros [ch [x [v [rest [hl [hch [hx [hv hr]]]]]]]].
    exists (inst σ ch), (inst σ x), (inst σ v), (inst σ rest). repeat split.
    + exact (spine_of_inst σ _ _ _ hl).
    + exact (spine_of_inst σ _ _ _ hch).
    + exact (spine_of_inst σ _ _ _ hx).
    + exact (spine_of_inst σ _ _ _ hv).
    + exact (IH _ hr).
Qed.

Lemma string_shape_inst σ n p e :
  string_shape n p e -> string_shape n p (inst σ e).
Proof.
  intros [l [hl hs]]. exists (inst σ l). split.
  - exact (spine_of_inst σ _ _ _ hl).
  - exact (string_list_shape_inst σ n p l hs).
Qed.

Lemma spine_of_subst_instance u t h args : spine_of t h args ->
  spine_of t@[u] h@[u] (map (subst_instance u) args).
Proof.
  induction 1; cbn [subst_instance subst_instance_constr]; try constructor; auto.
  rw map_app. now constructor.
Qed.

Lemma string_list_shape_instance u n p l : closedu_string 0 n ->
  string_list_shape n p l -> string_list_shape n p l@[u].
Proof.
  unfold closedu_string. intros hn.
  have hu : subst_instance_instance u n.(sn_list_univ) = n.(sn_list_univ)
    by apply closedu_subst_instance_instance.
  induction p as [|c p IH] in l |- *; cbn [string_list_shape].
  - intros [ch [hl hch]]. exists ch@[u]. split.
    + pose proof (spine_of_subst_instance u _ _ _ hl) as h'. cbn in h'. now rw hu in h'.
    + exact (spine_of_subst_instance u _ _ _ hch).
  - intros [ch [x [v [rest [hl [hch [hx [hv hr]]]]]]]].
    exists ch@[u], x@[u], v@[u], rest@[u]. repeat split.
    + pose proof (spine_of_subst_instance u _ _ _ hl) as h'. cbn in h'. now rw hu in h'.
    + exact (spine_of_subst_instance u _ _ _ hch).
    + exact (spine_of_subst_instance u _ _ _ hx).
    + exact (spine_of_subst_instance u _ _ _ hv).
    + exact (IH _ hr).
Qed.

Lemma string_shape_instance u n p e : closedu_string 0 n ->
  string_shape n p e -> string_shape n p e@[u].
Proof.
  intros h [l [hl hs]]. exists l@[u]. split.
  - exact (spine_of_subst_instance u _ _ _ hl).
  - exact (string_list_shape_instance u n p l h hs).
Qed.

(** The type of a literal is closed and universe free. *)
Lemma string_type_rename f n : rename f (string_type n) = string_type n.
Proof. reflexivity. Qed.

Lemma string_type_inst σ n : inst σ (string_type n) = string_type n.
Proof. reflexivity. Qed.

Lemma string_type_instance u n : (string_type n)@[u] = string_type n.
Proof. reflexivity. Qed.
