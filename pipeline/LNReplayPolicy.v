(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
Import ListNotations.

(** The same branches run in the native hooks. State tokens sequence table
    operations even when the native implementation uses unit and mutation. *)
Definition replay {A S R} (known : option A) (verify : bool)
    (reference : S -> A) (store : A -> S -> S) (hit : S -> S)
    (check : A -> A -> S -> S) (finish : A -> S -> R) (s : S) : R :=
  match known with
  | None => let fresh := reference s in finish fresh (store fresh s)
  | Some old =>
      let s := hit s in
      if verify then let fresh := reference s in finish fresh (check old fresh s)
      else finish old s
  end.

Definition retain {A S} (owner_matches full : S -> bool) (keep : A -> bool)
    (clear : S -> S) (put : A -> S -> S) (a : A) (s : S) :=
  if owner_matches s && keep a then put a (if full s then clear s else s) else s.

Definition at_capacity (capacity size : nat) := capacity <=? size.

(** A finite-map replacement adds at most one entry, while clear empties
    the table. Disabled retention and scope changes preserve the bound. *)
Lemma retain_bounded {A State} (measure : State -> nat) capacity owner_matches keep
    (clear : State -> State) (put : A -> State -> State) a s :
  0 < capacity -> measure s <= capacity ->
  (forall s', measure (clear s') = 0) ->
  (forall x s', measure (put x s') <= S (measure s')) ->
  measure (retain owner_matches (fun s' => at_capacity capacity (measure s'))
    keep clear put a s) <= capacity.
Proof.
  intros P B C I. unfold retain. destruct (owner_matches s && keep a); auto.
  unfold at_capacity. destruct (capacity <=? measure s) eqn:E.
  - specialize (I a (clear s)). rewrite C in I. lia.
  - apply Nat.leb_gt in E. specialize (I a s). lia.
Qed.

(** The lookup and store have the usual finite-map contract. [observed] may
    be a partial computation's graph: this proof assumes no totality.
    Clear, scope change, eviction and replacement by a nested request can all
    occur between lookups. *)
Section Table.
  Context {K A : Type}.
  Variable observed : K -> A -> Prop.
  Definition valid (t : K -> option A) :=
    forall k a, t k = Some a -> observed k a.

  Lemma empty_valid : valid (fun _ => None).
  Proof. intros k a H; discriminate. Qed.

  Lemma forget_valid t t' :
    valid t -> (forall k a, t' k = Some a -> t k = Some a) -> valid t'.
  Proof. intros V F k a E. exact (V _ _ (F _ _ E)). Qed.

  Variable eq_key : K -> K -> bool.
  Hypothesis eq_key_sound : forall x y, eq_key x y = true -> x = y.
  Definition insert t k (a : A) k' := if eq_key k' k then Some a else t k'.

  Lemma insert_valid t k a :
    valid t -> observed k a -> valid (insert t k a).
  Proof.
    intros V H k' a'. unfold insert. destruct (eq_key k' k) eqn:E.
    - intros [= <-]. now rewrite (eq_key_sound _ _ E).
    - apply V.
  Qed.

  Inductive history : (K -> option A) -> Prop :=
  | start : history (fun _ => None)
  | evict t t' : history t -> (forall k a, t' k = Some a -> t k = Some a) -> history t'
  | complete t k a : history t -> observed k a -> history (insert t k a).

  Definition last_lookup (entry : option (K * A)) k :=
    match entry with Some (old, a) => if eq_key k old then Some a else None | None => None end.

  Lemma last_history entry :
    (forall k a, entry = Some (k,a) -> observed k a) -> history (last_lookup entry).
  Proof.
    intros O. destruct entry as [[k a]|]; [|apply start].
    change (history (insert (fun _ => None) k a)). apply complete; [apply start|].
    apply O. reflexivity.
  Qed.

  Theorem history_valid t : history t -> valid t.
  Proof. induction 1; eauto using empty_valid, forget_valid, insert_valid. Qed.

  Theorem retain_history t k a owner_matches full keep :
    history t -> observed k a ->
    history (retain owner_matches full keep (fun _ _ => None)
      (fun ans t' => insert t' k ans) a t).
  Proof.
    intros H O. unfold retain. destruct (owner_matches t && keep a); auto.
    apply complete; auto. destruct (full t); auto using start.
  Qed.

  Theorem replay_observed {S} t k verify (reference : S -> A) store hit check s :
    valid t -> (forall s', observed k (reference s')) ->
    observed k (replay (t k) verify reference store hit check (fun a _ => a) s).
  Proof.
    intros V H. unfold replay. destruct (t k) as [a|] eqn:E; [destruct verify|]; auto.
  Qed.
End Table.

(** Native identifiers distinguish scopes and their interned environments and
    contexts. Each equality parameter only needs positive answers to be sound. *)
Section Keys.
  Context {Scope Id Param N Term : Type}.
  Record request := Request {
    owner : Scope; environment : Id; context : Id; options : list Param;
    opening : option (N * N * option Id); subject : Term; other : option Term
  }.
  Definition opt_eq {X} (eq : X -> X -> bool) (x y : option X) :=
    match x,y with Some a,Some b => eq a b | None,None => true | _,_ => false end.
  Fixpoint params_eq (eq : Param -> Param -> bool) (xs ys : list Param) :=
    match xs,ys with
    | [],[] => true | x::xs,y::ys => eq x y && params_eq eq xs ys | _,_ => false end.
  Variables (scope_eq : Scope -> Scope -> bool) (id_eq : Id -> Id -> bool)
    (param_eq : Param -> Param -> bool) (n_eq : N -> N -> bool) (term_eq : Term -> Term -> bool).
  Definition opening_eq (x y : N * N * option Id) :=
    let '(s,d,c) := x in let '(s',d',c') := y in
    n_eq s s' && n_eq d d' && opt_eq id_eq c c'.
  Definition matches x y :=
    term_eq (subject x) (subject y) && opt_eq term_eq (other x) (other y) &&
    scope_eq (owner x) (owner y) && id_eq (environment x) (environment y) &&
    id_eq (context x) (context y) && opt_eq opening_eq (opening x) (opening y) &&
    params_eq param_eq (options x) (options y).
  Definition sound {X} (eq : X -> X -> bool) := forall x y, eq x y = true -> x = y.
  Lemma opt_sound {X} (eq : X -> X -> bool) : sound eq -> sound (opt_eq eq).
  Proof. intros H [x|] [y|]; simpl; intros E; try discriminate; auto. now rewrite (H _ _ E). Qed.
  Lemma params_sound : sound param_eq -> sound (params_eq param_eq).
  Proof.
    intros H xs. induction xs as [|x xs IH]; intros [|y ys]; simpl; try discriminate; auto.
    rewrite andb_true_iff. intros [E F]. now rewrite (H _ _ E), (IH _ F).
  Qed.
  Lemma matches_sound :
    sound scope_eq -> sound id_eq -> sound param_eq -> sound n_eq -> sound term_eq -> sound matches.
  Proof.
    intros Sc Ids Pa Ns Te.
    assert (O : sound opening_eq).
    { intros [[s d] c] [[s' d'] c']. unfold opening_eq. rewrite !andb_true_iff.
      intros [[E F] G]. now rewrite (Ns _ _ E), (Ns _ _ F), (opt_sound _ Ids _ _ G). }
    intros [s e c p o a b] [s' e' c' p' o' a' b']. unfold matches; simpl.
    rewrite !andb_true_iff. intros [[[[[[A B] S] E] C] D] P].
    now rewrite (Sc _ _ S), (Ids _ _ E), (Ids _ _ C), (params_sound Pa _ _ P),
      (opt_sound _ O _ _ D), (Te _ _ A), (opt_sound _ Te _ _ B).
  Qed.
End Keys.

(** Both producers retain their validators and the current staged view. *)
Definition producer_eq {P} (eq : P -> P -> bool)
    (x y : (bool * (P * P)) * option P) :=
  let '((shortcut,(s,i)),g) := x in let '((shortcut',(s',i')),g') := y in
  Bool.eqb shortcut shortcut' && eq s s' && eq i i' && opt_eq eq g g'.
Lemma producer_eq_sound {P} (eq : P -> P -> bool) :
  sound eq -> sound (producer_eq eq).
Proof.
  intros H [[b [s i]] g] [[b' [s' i']] g']. unfold producer_eq.
  rewrite !andb_true_iff. intros [[[B E] F] G].
  apply Bool.eqb_prop in B. now rewrite B, (H _ _ E), (H _ _ F), (opt_sound _ H _ _ G).
Qed.

Record registration_key (P Name : Type) := RegistrationKey {
  producer : (bool * (P * P)) * option P;
  reg_environment : P; reg_universes : P; natural : Name; boolean : Name
}.
Arguments producer {_ _}. Arguments reg_environment {_ _}. Arguments reg_universes {_ _}.
Arguments natural {_ _}. Arguments boolean {_ _}.
Definition registration_matches {P Name} (ptr : P -> P -> bool) (name : Name -> Name -> bool)
    (x y : registration_key P Name) :=
  producer_eq ptr (producer x) (producer y) && ptr (reg_environment x) (reg_environment y) &&
  ptr (reg_universes x) (reg_universes y) && name (natural x) (natural y) &&
  name (boolean x) (boolean y).
Lemma registration_matches_sound {P Name} (ptr : P -> P -> bool) (name : Name -> Name -> bool) :
  sound ptr -> sound name -> sound (registration_matches ptr name).
Proof.
  intros Poke N [p d u i b] [p' d' u' i' b']. unfold registration_matches; simpl.
  rewrite !andb_true_iff. intros [[[[A B] C] D] E].
  now rewrite (producer_eq_sound _ Poke _ _ A), (Poke _ _ B), (Poke _ _ C), (N _ _ D), (N _ _ E).
Qed.

(** Direct metadata lookup vs the previous bounded binary search. [None]
    represents a disabled summary, noncanonical syntax or overflow. *)
Definition word_cutoff (unknown summary : Z) :=
  if (summary <? 0)%Z || (summary =? unknown)%Z then None else Some summary.
Lemma word_cutoff_exact unknown summary cutoff :
  word_cutoff unknown summary = Some cutoff <->
  (0 <= summary)%Z /\ summary <> unknown /\ cutoff = summary.
Proof.
  unfold word_cutoff. destruct ((summary <? 0)%Z || (summary =? unknown)%Z) eqn:E.
  - apply orb_true_iff in E. split; [discriminate|]. intros [H [U _]].
    destruct E as [N|B]; [apply Z.ltb_lt in N; lia|apply Z.eqb_eq in B; contradiction].
  - apply orb_false_iff in E as [N U]. apply Z.ltb_ge in N. apply Z.eqb_neq in U.
    split; [intros [= ->]; auto|intros [_ [_ ->]]; reflexivity].
Qed.
Definition closed_at (summary : option nat) bound :=
  match summary with Some n => n <=? bound | None => false end.
Fixpoint search fuel (test : nat -> bool) lo hi :=
  match fuel with
  | 0 => lo
  | S f => if lo <? hi then
      let mid := (lo + hi) / 2 in
      if test mid then search f test lo mid else search f test (S mid) hi
    else lo
  end.
Lemma search_exact fuel n lo hi :
  lo <= n <= hi -> hi - lo <= fuel ->
  search fuel (closed_at (Some n)) lo hi = n.
Proof.
  revert lo hi. induction fuel as [|f IH]; intros lo hi H B; cbn [search closed_at]; [lia|].
  destruct (lo <? hi) eqn:E; [apply Nat.ltb_lt in E|apply Nat.ltb_ge in E; lia].
  assert (M := Nat.div_mod (lo+hi) 2 ltac:(lia)).
  assert (R := Nat.mod_upper_bound (lo+hi) 2 ltac:(lia)).
  destruct (n <=? (lo+hi)/2) eqn:C; [apply Nat.leb_le in C|apply Nat.leb_gt in C];
    apply IH; lia.
Qed.

Definition cover {X} (size : unit -> nat) (drop : nat -> X -> X) (empty locals : X)
    (left right : option nat) :=
  match left,right with
  | Some l,Some r =>
      let wanted := Nat.pred (Nat.max l r) in
      if wanted =? 0 then empty else drop (size tt - wanted) locals
  | _,_ => locals
  end.
Definition old_cover {X} (locals : list X) l r :=
  let size := length locals in let bound := S size in
  if (size =? 0) || negb (closed_at l bound && closed_at r bound) then locals
  else let cutoff s := search bound (closed_at s) 0 bound in
       let wanted := Nat.pred (Nat.max (cutoff l) (cutoff r)) in
       if size <=? wanted then locals else skipn (size-wanted) locals.

Theorem cover_exact {X} (locals : list X) l r :
  cover (fun _ => length locals) (@skipn X) [] locals l r = old_cover locals l r.
Proof.
  unfold old_cover, cover. destruct locals as [|x xs].
  - destruct l as [l|], r as [r|]; simpl; auto. destruct (Nat.pred (Nat.max l r) =? 0); auto.
  - set (size := length (x::xs)). assert (Hsize : size <> 0) by (unfold size; simpl; lia).
    rewrite (proj2 (Nat.eqb_neq _ _) Hsize). simpl orb.
    destruct l as [l|], r as [r|]; cbn [closed_at]; try reflexivity.
    2: now rewrite andb_false_r.
    destruct ((l <=? S size) && (r <=? S size)) eqn:B; simpl negb.
    + apply andb_true_iff in B as [L R]. apply Nat.leb_le in L,R.
      rewrite !search_exact by lia.
      destruct (Nat.pred (Nat.max l r) =? 0) eqn:Z.
      * apply Nat.eqb_eq in Z. rewrite Z, Nat.sub_0_r.
        rewrite (proj2 (Nat.leb_gt size 0) ltac:(lia)). symmetry. apply skipn_all.
      * destruct (size <=? Nat.pred (Nat.max l r)) eqn:C; auto.
        apply Nat.leb_le in C. rewrite (proj2 (Nat.sub_0_le _ _) C). reflexivity.
    + apply andb_false_iff in B. assert (size <= Nat.pred (Nat.max l r)).
      { destruct B as [B|B]; apply Nat.leb_gt in B; lia. }
      rewrite (proj2 (Nat.eqb_neq (Nat.pred (Nat.max l r)) 0) ltac:(lia)), (proj2 (Nat.sub_0_le _ _) H). reflexivity.
Qed.

Definition chain {S} (cleanup previous : S -> S) (s : S) := previous (cleanup s).
Fixpoint callbacks {S} (registered : list (S -> S)) (s : S) :=
  match registered with [] => s | f::fs => callbacks fs (f s) end.
Lemma register_cleanup {S} (cleanup : S -> S) previous registered :
  (forall s, previous s = callbacks registered s) ->
  forall s, chain cleanup previous s = callbacks (cleanup::registered) s.
Proof. unfold chain; simpl; auto. Qed.
