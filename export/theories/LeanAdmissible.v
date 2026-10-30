(* Distributed under the terms of the MIT license. *)
(** * Lean exports whose round trip is proved

    [lean_admissible f], computed from the input alone, is the hypothesis
    of [TemplateLeanRoundtrip.lean_roundtrip_proved]; [lean_admissible_spec]
    states what it gives to the proof.  The conditions, and the fixtures
    that witness them, are explained in export/FORMAT.md section 15. *)
From Stdlib Require Import List NArith Bool.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanNorm LeanBack LeanBackInj LeanTranslateRun LeanReadback.
From MetaRocq.Export Require LeanNormProps.
Import ListNotations.

Set Default Goal Selector "!".

(** No projection: required of the types of inductive types,
    constructors and recursors and of the rules of recursors
    ([core_decl], [ctor_ok], [rec_ok]), not of constants. *)
Fixpoint core_x (e : xexpr) : bool :=
  match e with
  | XApp f a => core_x f && core_x a
  | XLam _ a b | XPi _ a b => core_x a && core_x b
  | XLet _ a v b => core_x a && core_x v && core_x b
  | XProj _ _ _ => false
  | _ => true
  end.

Lemma core_x_e e : core_x e = true -> core_e e.
Proof. induction e; cbn [core_x core_e]; rewrite ?andb_true_iff; try tauto; intros h; discriminate h. Qed.

Definition ctor_ok (c : xctor) : bool := core_x (xk_type c) && xclosed 0 (xk_type c).

Lemma ctor_ok_spec c : ctor_ok c = true -> core_e (xk_type c) /\ xclosed 0 (xk_type c) = true.
Proof. unfold ctor_ok. rewrite andb_true_iff. intros [h1 h2]. split; [exact (core_x_e _ h1)|exact h2]. Qed.

(** The last product of the recursor's type, its major premise, is the
    inductive at its own universe parameters. *)
Definition rec_major_ok (i : xind) (r : xrec) : bool :=
  match pi_dom (major_index r) (xrec_type r) with
  | Some d =>
    match fst (deapp_x d []) with
    | XConst n us => name_eqb n (xi_name i) && list_eqb xlev_eqb us (map LvParam (xi_univs i))
    | _ => false
    end
  | None => false
  end.

(** The name check repeats [r_rec] (implied by [resolve f = IOk ds]);
    the proof uses it directly. *)
Definition rec_ok (i : xind) (r : xrec) : bool :=
  core_x (xrec_type r) && xclosed 0 (xrec_type r) &&
  forallb (fun q => core_x (xru_rhs q) && xclosed 0 (xru_rhs q)) (xrec_rules r) && rec_major_ok i r &&
  name_eqb (xrec_name r) (xi_name i ++ [NStr "rec"]).

(** A quotient primitive with the name and universe arity [r_quot]
    checks; these repeat [r_quot] (implied by [resolve f = IOk ds]) and
    are kept because the proof uses them directly. *)
Definition quot_ok (q : xquot) : bool :=
  name_eqb (xq_name q) (NStr "Quot" :: fst (quot_shape (xq_kind q))) &&
  Nat.eqb (List.length (xq_univs q)) (snd (quot_shape (xq_kind q))).

Definition core_decl (d : xdecl) : bool :=
  match d with
  | XDConst c => negb (is_quot_primitive_name (xc_name c))
  | XDInd i =>
    negb (is_quot_primitive_name (xi_name i)) && core_x (xi_type i) && forallb ctor_ok (xi_ctors i) &&
    forallb (rec_ok i) (xi_recs i)
  | XDQuot q => quot_ok q
  end.

(** The side condition of the proved round trip of a Lean export,
    computed from the input alone. *)
Definition lean_admissible (f : lfile) : bool :=
  match resolve f with
  | IOk ds => match canon_x ds with Some _ => forallb core_decl ds | None => false end
  | _ => false
  end.

(** The existing read-back theorem applies to ordinary recursors. Nested
    exports are checked, but do not claim that ordinary-recursor read-back. *)
Lemma lean_admissible_ordinary f : lean_admissible f = true ->
  forall ds, resolve f = IOk ds -> ordinary_recursors ds = true.
Proof.
  unfold lean_admissible. destruct (resolve f) as [decls| |] eqn:hr; try discriminate.
  destruct (canon_x decls); try discriminate. intros h ds [= <-].
  unfold ordinary_recursors. apply forallb_forall. intros d hd.
  apply forallb_forall with (x := d) in h; [|exact hd].
  destruct d as [c|i|q]; [reflexivity| |reflexivity].
  unfold core_decl in h. apply andb_prop in h as [_ h].
  unfold ordinary_inductive_recursors. apply forallb_forall. intros r hin.
  apply forallb_forall with (x := r) in h; [|exact hin].
  unfold rec_ok in h. now apply andb_prop in h as [_ h].
Qed.

Lemma rec_ok_spec i r : rec_ok i r = true ->
  (core_e (xrec_type r) /\ Forall (fun q => core_e (xru_rhs q)) (xrec_rules r)) /\ rec_shape i r /\
  xrec_name r <> eq_name.
Proof.
  unfold rec_ok. rewrite !andb_true_iff. intros [[[[h1 h2] h3] h4] h5].
  apply name_eqb_eq in h5.
  assert (hn : xrec_name r <> eq_name) by (rewrite h5; destruct (xi_name i) as [|a [|b l]]; cbn; intros e;
    inversion e).
  enough (h : (core_e (xrec_type r) /\ Forall (fun q => core_e (xru_rhs q)) (xrec_rules r)) /\ rec_shape i r)
    by (destruct h as [h h']; split; [exact h|split; [exact h'|exact hn]]).
  pose proof (proj1 (forallb_forall _ _) h3) as h3'.
  split; [split; [exact (core_x_e _ h1)|]|split; [exact h2|split]].
  - apply Forall_forall. intros q hq. specialize (h3' q hq). apply andb_prop in h3' as [h _]. exact (core_x_e _ h).
  - apply Forall_forall. intros q hq. specialize (h3' q hq). now apply andb_prop in h3' as [_ h].
  - unfold rec_major_ok in h4. destruct pi_dom as [d|]; [|discriminate]. exists d. split; [reflexivity|].
    destruct (fst (deapp_x d [])); try discriminate. apply andb_prop in h4 as [e1 e2].
    apply name_eqb_eq in e1. apply (list_eqb_eq _ _ _ xlev_eqb_eq) in e2. now subst.
Qed.

Lemma quot_ok_spec ds xs q : canon_x ds = Some xs -> In (XDQuot q) ds -> quot_ok q = true -> quot_named q.
Proof.
  intros hc hq. unfold quot_ok. rewrite !andb_true_iff. intros [hn hl].
  split; [now apply name_eqb_eq|split; [now apply Nat.eqb_eq|]].
  destruct (LeanReadbackTerm.canon_x_parts _ _ hc) as (xs0 & ho & _ & _).
  apply LeanNormProps.omap_Forall2 in ho.
  destruct (LeanNormProps.Forall2_In_l _ _ _ _ ho hq) as (y0 & _ & hy0). cbn [canon_decl_at] in hy0.
  destruct (cenv_at (xq_univs q) 0) as [ce|] eqn:hce; [|discriminate].
  pose proof (LeanReadback.cenv_unique _ _ _ hce) as hu. apply LeanNormProps.names_unique_spec in hu.
  rewrite map_map in hu. exact (NoDup_map_inv _ _ hu).
Qed.

(** What admissibility gives to the proof. *)
Theorem lean_admissible_spec f :
  lean_admissible f = true ->
  exists ds xs, resolve f = IOk ds /\ canon_x ds = Some xs /\
    (forall d, In d ds -> decl_shape d) /\
    (forall i, In (XDInd i) ds -> core_e (xi_type i) /\ Forall (fun c => core_e (xk_type c)) (xi_ctors i)) /\
    (forall d, In d ds ->
      match d with XDQuot _ => True | _ => is_quot_primitive_name (xdecl_name d) = false end) /\
    (forall i, In (XDInd i) ds -> Forall (fun c => xclosed 0 (xk_type c) = true) (xi_ctors i)) /\
    (forall i r, rec_in ds i r -> core_e (xrec_type r) /\ Forall (fun q => core_e (xru_rhs q)) (xrec_rules r)) /\
    (forall i r, rec_in ds i r -> rec_shape i r) /\
    (forall i r, rec_in ds i r -> xrec_name r <> eq_name) /\
    NoDup (map name_key (all_names ds)).
Proof.
  unfold lean_admissible. destruct (resolve f) as [ds| |]; try discriminate.
  destruct (canon_x ds) as [xs|] eqn:hc; [|discriminate]. intros h.
  pose proof (proj1 (forallb_forall _ _) h) as hall.
  assert (hind : forall i, In (XDInd i) ds -> is_quot_primitive_name (xi_name i) = false /\
    core_x (xi_type i) = true /\
    forallb ctor_ok (xi_ctors i) = true /\ forallb (rec_ok i) (xi_recs i) = true).
  { intros i hi. specialize (hall _ hi). cbn [core_decl] in hall. rewrite !andb_true_iff in hall.
    destruct hall as [[[h1 h2] h3] h4]. apply negb_true_iff in h1. now repeat split. }
  assert (hrec : forall i r, rec_in ds i r -> rec_ok i r = true).
  { intros i r [hi hr]. destruct (hind i hi) as (_ & _ & _ & hrs).
      exact (proj1 (forallb_forall _ _) hrs r hr). }
  exists ds, xs. split; [reflexivity|]. split; [exact hc|].
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - intros d hd. destruct d as [c|i|q]; [exact I| |].
    + intros e. destruct (hind i hd) as (hq & _). rewrite e in hq. discriminate hq.
    + exact (quot_ok_spec ds xs q hc hd (hall _ hd)).
  - intros i hi. destruct (hind i hi) as (_ & ht & hcs & _).
    split; [exact (core_x_e _ ht)|]. apply Forall_forall. intros c hc'.
    exact (proj1 (ctor_ok_spec c (proj1 (forallb_forall _ _) hcs c hc'))).
  - intros d hd. destruct d as [c|i|q]; [|exact (proj1 (hind i hd))|exact I].
    specialize (hall _ hd). cbn [core_decl] in hall. now apply negb_true_iff in hall.
  - intros i hi. destruct (hind i hi) as (_ & _ & hcs & _). apply Forall_forall. intros c hc'.
    exact (proj2 (ctor_ok_spec c (proj1 (forallb_forall _ _) hcs c hc'))).
  - intros i r hr. exact (proj1 (rec_ok_spec i r (hrec i r hr))).
  - intros i r hr. exact (proj1 (proj2 (rec_ok_spec i r (hrec i r hr)))).
  - intros i r hr. exact (proj2 (proj2 (rec_ok_spec i r (hrec i r hr)))).
  - exact (names_of_canon _ _ hc).
Qed.
