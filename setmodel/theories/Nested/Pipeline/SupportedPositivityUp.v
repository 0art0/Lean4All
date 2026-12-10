(* Distributed under the terms of the MIT license. *)
(** * Run 103 (D99-1): recursive spines under explicit lifts

    [prod_ind_shape] (SupportedSpec.v) refuses every [tUp]-headed term, so
    the structural positivity readers ([mpos_of_positive],
    [mpos_of_comparison], [postel_of]) cannot accept a lifted recursive
    field [tUp s s' (.. tInd target ..)].  This file adds a parallel,
    strictly larger shape: [prod_ind_shape_u] additionally reads through
    explicit universe lifts [tUp s s' A] (at the top and under product
    codomains / let bodies).  [tUpA] (arity lifts) stays refused.
    The predicate is a boolean fixpoint, hence decidable.  The existing
    [prod_ind_shape] / [plain_tel] are unchanged; every old shape is a new
    shape ([prod_ind_shape_u_of], [plain_tel_u_of]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SupportedSpec SupportedPositivity.
From Stdlib Require Import ssreflect.
Import PCUICEnvironment.

Fixpoint prod_ind_shape_u (kn : kername) (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => prod_ind_shape_u kn B
  | tLetIn _ _ b A B _ => no_ind_occ kn b && no_ind_occ kn A && prod_ind_shape_u kn B
  | tInd ind _ _ => ind.(inductive_mind) == kn
  | tUp _ _ A => prod_ind_shape_u kn A
  | _ => false
  end.

Definition plain_tel_u (kn : kername) (Δ : context) : Prop :=
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true /\
    (d.(decl_body) = None -> is_true (no_ind_occ kn d.(decl_type) || prod_ind_shape_u kn d.(decl_type)))) Δ.

Lemma prod_ind_shape_u_of kn t : prod_ind_shape kn t -> prod_ind_shape_u kn t.
Proof.
  induction t; cbn; intros h; try discriminate; try exact h.
  all: try exact (IHt2 h).
  apply andb_and in h as [h hB]. rw h /=. exact (IHt3 hB).
Qed.

Lemma plain_tel_u_of kn Δ : plain_tel kn Δ -> plain_tel_u kn Δ.
Proof.
  intros h. eapply Forall_impl; [exact h|]. intros d [h1 h2]. split; [exact h1|].
  intros hb. have h3 := h2 hb. apply orb_true_iff in h3 as [h4|h4]; apply orb_true_iff; [now left|right].
  exact (prod_ind_shape_u_of _ _ h4).
Qed.

Lemma prod_ind_shape_u_up kn s s' A : prod_ind_shape_u kn (tUp s s' A) = prod_ind_shape_u kn A.
Proof. reflexivity. Qed.

Lemma prod_ind_shape_u_mkApps_app kn f l :
  l <> [] -> prod_ind_shape_u kn (mkApps f l) = false.
Proof.
  induction l as [|a l IH] in f |- *; [congruence|]. intros _. cbn.
  destruct l as [|b l]; [reflexivity|]. apply IH. discriminate.
Qed.

Lemma prod_ind_shape_u_mkApps_fix kn mfix idx l :
  prod_ind_shape_u kn (mkApps (tFix mfix idx) l) = false.
Proof. destruct l as [|a l]; [reflexivity|]. apply prod_ind_shape_u_mkApps_app. discriminate. Qed.

Lemma prod_ind_shape_u_subst kn s k t :
  forallb (no_ind_occ kn) s -> prod_ind_shape_u kn t -> prod_ind_shape_u kn (subst s k t).
Proof.
  intros hs. induction t in k |- *; cbn; try discriminate; try solve [trivial].
  all: try solve [apply IHt2].
  all: try solve [apply IHt].
  intros h. apply andb_and in h as [h hB]. apply andb_and in h as [hb hA].
  rw (no_ind_occ_subst kn t1 s k hs hb) (no_ind_occ_subst kn t2 s k hs hA).
  cbn. exact (IHt3 _ hB).
Qed.

Lemma prod_ind_shape_u_zeta kn na s b A B T :
  prod_ind_shape_u kn (tLetIn na s b A B T) -> prod_ind_shape_u kn (subst [b] 0 B).
Proof.
  cbn. intros h. apply andb_and in h as [h hB]. apply andb_and in h as [hb hA].
  apply prod_ind_shape_u_subst; [cbn; now rw hb|exact hB].
Qed.

Lemma plain_tel_u_subst_values kn values k Δ :
  forallb (no_ind_occ kn) values -> plain_tel_u kn Δ ->
  plain_tel_u kn (subst_context values k Δ).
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
    + right. exact (prod_ind_shape_u_subst _ _ _ _ free shape).
Qed.
