From Stdlib Require Import Utf8 RelationClasses Init.Wf.
From Partial Require Import Util Monad Partial.
Import MonadNotations.

Set Default Goal Selector "!".
(* Set Universe Polymorphism. *)
(* Set Polymorphic Inductive Cumulativity. *)
Set Primitive Projections.
Local Unset Allow StrictProp.

(** General recursion by recording call tree *)

Inductive orec A B C :=
| o_ret (x : C)
| o_grd (P : hProp) (k : P → orec A B C)
| o_rec (x : A) (k : B x → orec A B C).

Arguments o_ret {A B C}.
Arguments o_grd {A B C}.
Arguments o_rec {A B C}.

Section Fix.

  Context {A B} (f : ∀ (x : A), orec A B (B x)).

  Inductive orec_graph {a} : orec A B (B a) → B a → Prop :=
  | ret_graph x :
      orec_graph (o_ret x) x

  | grd_graph (P : hProp) k v (h : P) :
      orec_graph (k h) v →
      orec_graph (o_grd P k) v

  | rec_graph x k v w :
      orec_graph (f x) v →
      orec_graph (k v) w →
      orec_graph (o_rec x k) w.

  Definition graph x v :=
    orec_graph (f x) v.

  Inductive orec_lt {a} : A → orec A B (B a) → Prop :=
  | guard_lt P k h x :
      orec_lt x (k h) →
      orec_lt x (o_grd P k)

  | top_lt x k :
      orec_lt x (o_rec x k)

  | rec_lt x k v y :
        graph x v →
        orec_lt y (k v) →
        orec_lt y (o_rec x k).


  Definition partial_lt x y :=
    orec_lt x (f y).

  Definition domain x :=
    ∃ v, graph x v.

  Lemma orec_graph_ret_inv {a} {v w : B a} :
    orec_graph (o_ret v) w → v = w.
  Proof.
    intro h.
    refine (match h in orec_graph o w return
              match o with o_ret v => v = w | _ => True end
            with ret_graph _ => eq_refl | _ => I end).
  Qed.

  Lemma orec_graph_guard_inv {a} {P : hProp} {k : P → orec A B (B a)} {w} :
    orec_graph (o_grd P k) w → ProofPair P (λ h, orec_graph (k h) w).
  Proof.
    intro h.
    refine (match h in orec_graph o w return
              match o with
              | o_grd P k => ProofPair P (λ h, orec_graph (k h) w)
              | _ => True
              end
            with grd_graph _ _ _ p hp => proof_pair p hp | _ => I end).
  Qed.

  Lemma orec_graph_rec_inv {a x k} {w : B a} :
    orec_graph (o_rec x k) w → ∃ v, orec_graph (f x) v ∧ orec_graph (k v) w.
  Proof.
    intro h.
    refine (match h in orec_graph o w return
              match o with
              | o_rec x k => ∃ v, orec_graph (f x) v ∧ orec_graph (k v) w
              | _ => True
              end
            with rec_graph _ _ v _ hv hw => ex_intro _ v (conj hv hw) | _ => I end).
  Qed.

  Lemma orec_lt_ret_inv {a x} {v : B a} : orec_lt x (o_ret v) → False.
  Proof.
    intro h.
    refine (match h in orec_lt _ o return
              match o with o_ret _ => False | _ => True end
            with guard_lt _ _ _ _ _ | top_lt _ _ | rec_lt _ _ _ _ _ _ => I end).
  Qed.

  Lemma orec_lt_guard_inv {a x} {P : hProp} {k : P → orec A B (B a)} :
    orec_lt x (o_grd P k) → ProofPair P (λ h, orec_lt x (k h)).
  Proof.
    intro h.
    refine (match h in orec_lt x o return
              match o with
              | o_grd P k => ProofPair P (λ h, orec_lt x (k h))
              | _ => True
              end
            with guard_lt _ _ p _ hp => proof_pair p hp | _ => I end).
  Qed.

  Lemma orec_lt_rec_inv {a x y} {k : B x → orec A B (B a)} :
    orec_lt y (o_rec x k) → x = y ∨ ∃ v, graph x v ∧ orec_lt y (k v).
  Proof.
    intro h.
    refine (match h in orec_lt y o return
              match o with
              | o_rec x k => x = y ∨ ∃ v, graph x v ∧ orec_lt y (k v)
              | _ => True
              end
            with
            | top_lt _ _ => or_introl eq_refl
            | rec_lt _ _ v _ hv hw => or_intror (ex_intro _ v (conj hv hw))
            | _ => I
            end).
  Qed.

  Lemma orec_graph_functional :
    ∀ a o v w,
      orec_graph (a := a) o v →
      orec_graph o w →
      v = w.
  Proof.
    intros a o v w hv hw.
    induction hv as [a v | a P k v h hv ih | a x k v next hv ihv hn ihn] in w, hw |- *.
    - now apply orec_graph_ret_inv.
    - destruct (orec_graph_guard_inv hw) as [h' hw'].
      rewrite (proof_irrelevance P h' h) in hw'.
      now apply ih.
    - destruct (orec_graph_rec_inv hw) as [v' [hv' hw']].
      rewrite <- (ihv v' hv') in hw'.
      now apply ihn.
  Qed.

  Lemma graph_functional x v w :
    graph x v →
    graph x w →
    v = w.
  Proof.
    intros hv hw.
    eapply orec_graph_functional. all: eassumption.
  Qed.

  Lemma partial_lt_acc :
    ∀ x,
      domain x →
      Acc partial_lt x.
  Proof.
    intros x h.
    destruct h as [v h].
    constructor. intros x' h'.
    red in h. red in h'.
    set (o := f _) in *. clearbody o.
    induction h in x', h' |- *.
    - now apply orec_lt_ret_inv in h'.
    - destruct (orec_lt_guard_inv h') as [h1 edge].
      rewrite (proof_irrelevance P h1 h) in edge.
      now apply IHh.
    - destruct (orec_lt_rec_inv h') as [<- | [v0 [hv0 edge]]].
      + constructor. intros y h.
        apply IHh1. assumption.
      + assert (v = v0).
        { eapply orec_graph_functional. all: eassumption. }
        subst.
        apply IHh2. assumption.
  Qed.

  Lemma lt_preserves_domain :
    ∀ x y,
      domain x →
      partial_lt y x →
      domain y.
  Proof.
    intros x y h hlt.
    destruct h as [v h].
    red in hlt. red in h.
    set (o := f _) in *. clearbody o.
    induction h in y, hlt |- *.
    - now apply orec_lt_ret_inv in hlt.
    - destruct (orec_lt_guard_inv hlt) as [h1 edge].
      rewrite (proof_irrelevance P h1 h) in edge.
      now apply IHh.
    - destruct (orec_lt_rec_inv hlt) as [<- | [v0 [hv0 edge]]].
      + eexists. eassumption.
      + assert (v = v0).
        { eapply orec_graph_functional. all: eassumption. }
        subst.
        apply IHh2. assumption.
  Qed.

  Lemma wf_partial :
    well_founded (λ (x y : { x | domain x }), partial_lt (proj1_sig x) (proj1_sig y)).
  Proof.
    intros [x h].
    pose proof (partial_lt_acc x h) as hacc.
    induction hacc as [x hacc ih] in h |- *.
    constructor. intros [y h'] hlt.
    apply ih. assumption.
  Qed.

  Definition image x :=
    { v | graph x v }.

  Definition oimage {a} (o : orec A B (B a)) :=
    { v | orec_graph o v }.

  Definition orec_domain {a} (o : orec A B (B a)) :=
    ∃ v, orec_graph o v.

  Lemma guard_domain_proof {a} (P : hProp) (k : P → orec A B (B a)) :
    orec_domain (o_grd P k) → P.
  Proof.
    intros [v hv]. now destruct (orec_graph_guard_inv hv).
  Qed.

  Lemma guard_body_domain {a} (P : hProp) (k : P → orec A B (B a)) (h : P) :
    orec_domain (o_grd P k) → orec_domain (k h).
  Proof.
    intros [v hv]. destruct (orec_graph_guard_inv hv) as [h' hv'].
    rewrite (proof_irrelevance P h' h) in hv'. now exists v.
  Qed.

  Lemma recursive_body_domain {a} x (k : B x → orec A B (B a))
    (s : oimage (f x)) : orec_domain (o_rec x k) → orec_domain (k (proj1_sig s)).
  Proof.
    intros [w hw]. destruct (orec_graph_rec_inv hw) as [v [hv hk]].
    destruct s as [v' hv']. simpl.
    assert (v = v') by (eapply orec_graph_functional; eassumption).
    subst v'. now exists w.
  Qed.

  Fixpoint orec_inst {a} (e : orec A B (B a)) (de : orec_domain e)
    (da : domain a)
    (ha : ∀ x, orec_lt x e → partial_lt x a)
    (r : ∀ y, domain y → partial_lt y a → oimage (f y)) {struct e} : oimage e.
  Proof.
    destruct e as [v | P k | x k].
    - exact (exist _ v (ret_graph v)).
    - pose (h := guard_domain_proof P k de).
      pose (s := orec_inst a (k h) (guard_body_domain P k h de) da
        (λ y hy, ha y (guard_lt P k h y hy)) r).
      exact (exist _ (proj1_sig s) (grd_graph P k _ h (proj2_sig s))).
    - pose (hx := ha x (top_lt x k)).
      pose (s := r x (lt_preserves_domain a x da hx) hx).
      pose (t := orec_inst a (k (proj1_sig s)) (recursive_body_domain x k s de) da
        (λ y hy, ha y (rec_lt x k _ y (proj2_sig s) hy)) r).
      exact (exist _ (proj1_sig t) (rec_graph x k _ _ (proj2_sig s) (proj2_sig t))).
  Defined.

  Definition def_p (x : A) (h : domain x) : oimage (f x) :=
    @Fix { x | domain x } _ wf_partial
      (λ p, oimage (f (proj1_sig p)))
      (λ p recurse,
        orec_inst (f (proj1_sig p)) (proj2_sig p) (proj2_sig p)
          (λ _ edge, edge)
          (λ y hy edge, recurse (exist _ y hy) edge))
      (exist _ x h).

  Definition def x h :=
    (def_p x h) ∙1.

  Lemma def_graph_sound :
    ∀ x h,
      graph x (def x h).
  Proof.
    intros x h.
    unfold def. destruct def_p. assumption.
  Qed.

  Scheme orec_graph_ind_dep := Induction for orec_graph Sort Prop.

  Definition rec_pack {a} x (k : B x → orec A B (B a)) (s : oimage (f x))
  (t : oimage (k (proj1_sig s))) : oimage (o_rec x k) :=
    exist _ (proj1_sig t)
      (rec_graph x k (proj1_sig s) (proj1_sig t) (proj2_sig s) (proj2_sig t)).

  Lemma rec_pack_eq {a} x (k : B x → orec A B (B a)) (s s' : oimage (f x)) t t' :
    s = s' →
    (∀ t'' : oimage (k (proj1_sig s)), t = t'') →
    rec_pack x k s t = rec_pack x k s' t'.
  Proof. intros E H. destruct E. f_equal. apply H. Qed.

  Lemma oimage_prop_aux {a} (o : orec A B (B a)) v (d : orec_graph o v) :
    ∀ s' : oimage o, ⟨ v | d ⟩ = s'.
  Proof.
    intros [w e].
    assert (v = w) as <- by (eapply orec_graph_functional; eassumption).
    f_equal. apply proof_irrelevance.
  Qed.

  Lemma oimage_prop a (o : orec A B (B a)) (s s' : oimage o) : s = s'.
  Proof. destruct s as [v d]. apply oimage_prop_aux. Qed.

  (** Functional induction on fixed points *)

  Abbreviation precond := (A → Prop).
  Abbreviation postcond := (∀ x, B x → Prop).

  Fixpoint orec_ind_step a (pre : precond) (post : postcond) (o : orec A B _) :=
    match o with
    | o_ret v => post a v
    | o_grd P k => ∀ h, orec_ind_step a pre post (k h)
    | o_rec x k => pre x ∧ ∀ v, post x v → orec_ind_step a pre post (k v)
    end.

  Definition funind (pre : precond) post :=
    ∀ x, pre x → orec_ind_step x pre post (f x).

  Lemma orec_graph_inst_ind_step pre post x o v :
    funind pre post →
    orec_ind_step x pre post o →
    pre x →
    orec_graph o v →
    post x v.
  Proof.
    intros hind h hpre hgraph.
    induction hgraph as [x v | x P k v hP hh ih | x y k v w hy ihy hk ihk].
    all: cbn in *.
    - assumption.
    - apply ih. all: eauto.
    - destruct h as [hpy hv].
      apply ihk. 2: assumption.
      apply hv. apply ihy. 2: assumption.
      apply hind. assumption.
  Qed.

  Lemma funind_graph pre post x v :
    funind pre post →
    pre x →
    graph x v →
    post x v.
  Proof.
    intros h hpre hgraph.
    eapply orec_graph_inst_ind_step.
    all: eauto.
  Qed.

  Lemma def_ind pre post x h :
    funind pre post →
    pre x →
    post x (def x h).
  Proof.
    intros ho hpre.
    pose proof def_graph_sound.
    eapply funind_graph. all: eauto.
  Qed.

  (** Computing the domain, easier than using the graph *)

  Fixpoint comp_domain {a} (o : orec A B a) :=
    match o with
    | o_ret v => True
    | o_grd P k => P ∧ ∀ h, comp_domain (k h)
    | o_rec x k => domain x ∧ ∀ v, graph x v → comp_domain (k v)
    end.

  Lemma comp_domain_orec_domain a (o : orec A B (B a)) :
    comp_domain o →
    orec_domain o.
  Proof.
    intros h.
    induction o as [w | P k ih | x k ih] in h |- *.
    - eexists. constructor.
    - simpl in h. destruct h as [hP h].
      specialize (h hP). apply ih in h. destruct h as [w h].
      eexists. econstructor. eassumption.
    - simpl in h. destruct h as [[v hx] hk].
      specialize (hk v hx). apply ih in hk. destruct hk as [w h].
      eexists. econstructor. all: eassumption.
  Qed.

  Lemma compute_domain x :
    comp_domain (f x) →
    domain x.
  Proof.
    apply comp_domain_orec_domain.
  Qed.

End Fix.

Definition pfix {A B} (f : ∀ (x : A), orec A B (B x)) (a : A) : partial (B a) :=
  guarded (mkprop (domain f a)) (def _ _).

Lemma pfix_graph A B f a h :
  graph f a (value (@pfix A B f a) h).
Proof.
  cbn in *. apply def_graph_sound.
Qed.

Lemma graph_pfix A B f a v :
  graph f a v →
  @pfix A B f a ↦ v.
Proof.
  intros h.
  split.
  - cbn. exists v. assumption.
  - cbn. intros p.
    pose proof (def_graph_sound _ _ p) as h'.
    eapply graph_functional. all: eassumption.
Qed.

Fixpoint orec_apply {A B C} (e : orec A B C) f :=
  match e with
  | o_ret v => p_ret v
  | o_grd P k => p_bind (guard P) (λ '(guard_witness h), orec_apply (k h) f)
  | o_rec a k => p_bind (f a) (λ x, orec_apply (k x) f)
  end.

Lemma orec_graph_apply A B (f : ∀ x, orec A B (B x)) a o (v : B a) :
  orec_graph f o v →
  orec_apply o (pfix f) ↦ v.
Proof.
  induction 1 as [a x | a P k v h hk ih | a a' k b' b hf ihf hk ihk].
  - cbn. apply hasdef_ret.
  - cbn [orec_apply]. eapply hasdef_bind with (w := guard_witness h).
    + apply hasdef_guard.
    + exact ih.
  - cbn. eapply hasdef_bind.
    + apply graph_pfix. eassumption.
    + assumption.
Qed.

Lemma pfix_unfold A B f a :
  @pfix A B f a ≲ orec_apply (f a) (pfix f).
Proof.
  split.
  - intros [v h]. unfold graph in h.
    eapply orec_graph_apply in h.
    apply h.
  - cbn. intros [v h] q.
    unfold graph in h. apply orec_graph_apply in h as e.
    destruct e as [p e]. rewrite e.
    eapply graph_functional. 2: eassumption.
    apply def_graph_sound.
Qed.

(** orec is a monad *)

Fixpoint orec_bind {A B C D} (o : orec A B C) (d : C → orec A B D) :=
  match o with
  | o_ret c => d c
  | o_grd P k => o_grd P (λ h, orec_bind (k h) d)
  | o_rec x k => o_rec x (λ v, orec_bind (k v) d)
  end.

#[export] Instance Monad_orec {A B} : Monad (orec A B) := {|
  ret C c := o_ret c ;
  bind C D m k := orec_bind m k
|}.

(** Partial functions compose through orec *)

Definition o_lift {A B C} (u : partial C) : orec A B C :=
  o_grd (defined u) (λ h, o_ret (value u h)).

#[export] Instance Lift_partial_orec {A B} : MonadLift partial (orec A B) :=
  λ C u, o_lift u.

(** Tactics for functional induction *)

Lemma pfix_ind {A B} (f : ∀ x, orec A B (B x)) pre post a v :
  funind f pre post → pre a → pfix f a ↦ v → post a v.
Proof.
  intros hf hpre [hd ev].
  eapply funind_graph. 1,2: eassumption.
  rewrite <- (ev hd). exact (pfix_graph _ _ _ _ hd).
Qed.

Tactic Notation "funind" constr(p) "in" hyp(h) :=
  lazymatch type of h with
  | graph ?f ?x ?v =>
    lazymatch type of p with
    | context [ funind _ _ _ ] =>
      eapply funind_graph with (1 := p) in h ; [| try (exact I)]
    | _ => fail "Argument should be of type funind"
    end
  | _ => fail "Hypothesis should be about graph"
  end.

Tactic Notation "funind" constr(p) "in" hyp(h) "as" ident(na) :=
  lazymatch type of h with
  | graph ?f ?x ?v =>
    lazymatch type of p with
    | context [ funind _ _ _ ] =>
      eapply funind_graph with (1 := p) in h as na ; [| try (exact I)]
    | _ => fail "Argument should be of type funind"
    end
  | _ => fail "Hypothesis should be about graph"
  end.
