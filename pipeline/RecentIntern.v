(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ZArith Lia List.

Definition capacity : Z := 16384.
Definition slot (hash : Z) : Z :=
  Z.land (Z.lxor hash (Z.shiftr hash 16)) 16383.

Lemma slot_in_bounds hash : (0 <= slot hash < capacity)%Z.
Proof.
  unfold slot. change 16383%Z with (Z.ones 14).
  rewrite Z.land_ones by lia. apply Z.mod_pos_bound. compute; reflexivity.
Qed.

(** Only input bits 0 through 29 can affect the slot. Truncating a hash
    to either OCaml word width, including a negative hash, preserves it. *)
Lemma slot_word width hash : (30 <= width)%Z ->
  slot (hash mod 2 ^ width)%Z = slot hash.
Proof.
  intro W. apply Z.bits_inj'. intros bit B.
  unfold slot. change 16383%Z with (Z.ones 14).
  rewrite !Z.land_ones by lia.
  destruct (Z_lt_ge_dec bit 14) as [L|H].
  - rewrite !Z.mod_pow2_bits_low by lia.
    rewrite !Z.lxor_spec, !Z.shiftr_spec by lia.
    now rewrite !Z.mod_pow2_bits_low by lia.
  - now rewrite !Z.mod_pow2_bits_high by lia.
Qed.

Definition probe {Node} (same : Node -> Node -> bool) node (recent : option Node) :=
  match recent with
  | Some old => if same old node then recent else None
  | None => None
  end.

Lemma probe_hit {Node} same (n old : Node) recent :
  probe same n recent = Some old -> recent = Some old /\ same old n = true.
Proof.
  destruct recent as [x|]; simpl; [destruct (same x n) eqn:E|];
    intros H; inversion H; subst; auto.
Qed.

(** A state token sequences the primitives. The proof interprets it as the
    two tables; the native checker uses unit and imperative table primitives.
    [finish] lets the native caller return just the representative. *)
Definition intern {Node State Result : Type}
    (same : Node -> Node -> bool) (node : Node) (i : Z)
    (recent : Z -> State -> option Node) (find : Node -> State -> option Node)
    (full : State -> bool) (clear_table clear_recent : State -> State)
    (add : Node -> State -> State) (remember : Z -> option Node -> State -> State)
    (finish : Node -> State -> Result) (s : State) : Result :=
  match probe same node (recent i s) with
  | Some old => finish old s
  | None =>
    match find node s with
    | Some old => finish old (remember i (Some old) s)
    | None =>
        let s := if full s then clear_recent (clear_table s) else s in
        let s := add node s in
        finish node (remember i (Some node) s)
    end
  end.

Section Refinement.
  Context {Node Key : Type}.
  (** [key] denotes an equivalence class of the original Weak.Make table.
      [Node] distinguishes individual allocations, even within a class. *)
  Variable key : Node -> Key.
  Variable key_eq : forall x y : Key, {x = y} + {x <> y}.
  Variable same : Node -> Node -> bool.
  Hypothesis same_key : forall x y, same x y = true -> key x = key y.
  Variable index : Node -> Z.
  Variable limit : nat.

  Record table := Table {
    lookup : Key -> option Node;
    writes : nat;
    clears : nat
  }.
  Definition empty_table := Table (fun _ => None) 0 0.
  Definition reset t := Table (fun _ => None) 0 (S (clears t)).
  Definition insert t n := Table
    (fun k => if key_eq k (key n) then Some n else lookup t k)
    (S (writes t)) (clears t).

  (** Reference interner before the recent-node optimization. *)
  Definition reference t n : Node * table :=
    match lookup t (key n) with
    | Some old => (old, t)
    | None => (n, insert (if Nat.leb limit (writes t) then reset t else t) n)
    end.

  Definition slots := Z -> option Node.
  Definition empty_slots : slots := fun _ => None.
  Definition put (r : slots) i (entry : option Node) : slots :=
    fun j => if Z.eq_dec j i then entry else r j.
  Definition coherent t (r : slots) :=
    forall i n, r i = Some n -> lookup t (key n) = Some n.
  Definition well_keyed t :=
    forall k n, lookup t k = Some n -> key n = k.

  (** State interpretation of the native primitives. Both weak structures are
      cleared in a reset. Only a full-table insertion increments [writes]. *)
  Definition run t r n : Node * table * slots :=
    intern same n (index n)
      (fun i s => snd s i) (fun x s => lookup (fst s) (key x))
      (fun s => Nat.leb limit (writes (fst s)))
      (fun s => (reset (fst s), snd s)) (fun s => (fst s, empty_slots))
      (fun x s => (insert (fst s) x, snd s))
      (fun i entry s => (fst s, put (snd s) i entry))
      (fun old s => (old, fst s, snd s)) (t, r).

  Lemma empty_valid : well_keyed empty_table /\ coherent empty_table empty_slots.
  Proof. split; intros ? ? H; discriminate. Qed.

  Lemma put_coherent t r i n :
    coherent t r -> lookup t (key n) = Some n -> coherent t (put r i (Some n)).
  Proof.
    intros Hr Hn j x. unfold put. destruct (Z.eq_dec j i).
    - intros [= <-]. exact Hn.
    - apply Hr.
  Qed.

  Lemma insert_keyed t n : well_keyed t -> well_keyed (insert t n).
  Proof.
    intros H k x. simpl. destruct (key_eq k (key n)) as [->|Hk].
    - intros [= <-]. reflexivity.
    - apply H.
  Qed.

  Lemma insert_coherent t r n :
    lookup t (key n) = None -> coherent t r ->
    coherent (insert t n) (put r (index n) (Some n)).
  Proof.
    intros Hnone Hr. apply put_coherent.
    - intros i x Hx. specialize (Hr i x Hx). simpl.
      destruct (key_eq (key x) (key n)) as [H|H]; auto.
      rewrite H, Hnone in Hr. discriminate.
    - simpl. destruct (key_eq (key n) (key n)); congruence.
  Qed.

  (** Equality includes the actual representative returned and the entire
      backing table (including write and clear counters). The slot function
      [index] is completely arbitrary: even a constant slot is safe. *)
  Theorem intern_refines t r n :
    well_keyed t -> coherent t r ->
    let '(answer, t', r') := run t r n in
    (answer, t') = reference t n /\ well_keyed t' /\ coherent t' r'.
  Proof.
    intros Ht Hr. unfold run, intern, reference. cbn [fst snd].
    destruct (probe same n (r (index n))) as [old|] eqn:E.
    - apply probe_hit in E as [He Hsame].
      pose proof (Hr _ _ He) as Hlookup. rewrite (same_key _ _ Hsame) in Hlookup.
      rewrite Hlookup. auto.
    - destruct (lookup t (key n)) as [old|] eqn:Hlookup.
      + repeat split; auto. apply put_coherent; auto. rewrite (Ht _ _ Hlookup). exact Hlookup.
      + destruct (Nat.leb limit (writes t)); repeat split.
        * apply insert_keyed. intros ? ? H; discriminate.
        * apply insert_coherent; [reflexivity|intros ? ? H; discriminate].
        * now apply insert_keyed.
        * now apply insert_coherent.
  Qed.

  (** Weak references to dead objects may disappear. A live object in a
      recent slot has the same liveness in the full table. Recent slots can
      additionally be forgotten at any time. *)
  Definition surviving (live : Node -> bool) (entry : option Node) :=
    match entry with Some n => if live n then Some n else None | None => None end.
  Definition collect live t :=
    Table (fun k => surviving live (lookup t k)) (writes t) (clears t).
  Definition collect_slots live (keep : Z -> bool) (r : slots) : slots :=
    fun i => if keep i then surviving live (r i) else None.

  Lemma surviving_some live entry n :
    surviving live entry = Some n -> entry = Some n /\ live n = true.
  Proof.
    destruct entry as [x|]; simpl; [destruct (live x) eqn:E|];
      intros H; inversion H; subst; auto.
  Qed.

  Theorem collect_valid t r live keep :
    well_keyed t -> coherent t r ->
    well_keyed (collect live t) /\ coherent (collect live t) (collect_slots live keep r).
  Proof.
    intros Ht Hr. split.
    - intros k n H. apply surviving_some in H as [H _]. now apply Ht.
    - intros i n H. unfold collect_slots in H. destruct (keep i); [|discriminate].
      apply surviving_some in H as [He Hl]. simpl. rewrite (Hr _ _ He). simpl. now rewrite Hl.
  Qed.

  Inductive event := Request (n : Node) | Collect (live : Node -> bool) (keep : Z -> bool).
  Fixpoint baseline_trace events t : list Node * table :=
    match events with
    | nil => (nil, t)
    | cons (Collect live _) rest => baseline_trace rest (collect live t)
    | cons (Request n) rest =>
        let '(answer, t') := reference t n in
        let '(answers, final) := baseline_trace rest t' in (cons answer answers, final)
    end.
  Fixpoint cached_trace events t r : list Node * table :=
    match events with
    | nil => (nil, t)
    | cons (Collect live keep) rest => cached_trace rest (collect live t) (collect_slots live keep r)
    | cons (Request n) rest =>
        let '(answer, t', r') := run t r n in
        let '(answers, final) := cached_trace rest t' r' in (cons answer answers, final)
    end.

  Theorem trace_refines events t r :
    well_keyed t -> coherent t r ->
    cached_trace events t r = baseline_trace events t.
  Proof.
    revert t r. induction events as [|[n|live keep] rest IH]; intros t r Ht Hr; simpl; auto.
    - pose proof (intern_refines t r n Ht Hr) as H.
      destruct (run t r n) as [[answer t'] r']. destruct H as [<- [Ht' Hr']].
      now rewrite IH by assumption.
    - apply IH; apply (collect_valid t r live keep Ht Hr).
  Qed.

  Corollary from_empty events :
    cached_trace events empty_table empty_slots = baseline_trace events empty_table.
  Proof. apply trace_refines; apply empty_valid. Qed.

  (** The GC schedules of two native executions can differ. The exact table
      state above is compared at the same schedule. The equivalence class of
      every answer below is independent of the schedule. *)
  Fixpoint request_keys events : list Key :=
    match events with
    | nil => nil
    | cons (Collect _ _) rest => request_keys rest
    | cons (Request n) rest => cons (key n) (request_keys rest)
    end.

  Lemma baseline_keys events t :
    well_keyed t -> map key (fst (baseline_trace events t)) = request_keys events.
  Proof.
    revert t. induction events as [|[n|live keep] rest IH]; intros t Ht; simpl; auto.
    - unfold reference. destruct (lookup t (key n)) as [old|] eqn:E.
      + specialize (IH t Ht). destruct (baseline_trace rest t); simpl in *. now rewrite (Ht _ _ E), IH.
      + set (t' := insert _ n).
        assert (Ht' : well_keyed t').
        { unfold t'. apply insert_keyed. destruct (Nat.leb limit (writes t)); auto.
          intros ? ? H; discriminate. }
        specialize (IH t' Ht'). destruct (baseline_trace rest t'); simpl in *. now rewrite IH.
    - apply IH. intros k x H. apply surviving_some in H as [H _]. now apply Ht.
  Qed.

  Corollary answer_keys events :
    map key (fst (cached_trace events empty_table empty_slots)) = request_keys events.
  Proof. rewrite from_empty. apply baseline_keys, empty_valid. Qed.

  Corollary different_gc_schedules cached_events reference_events :
    request_keys cached_events = request_keys reference_events ->
    map key (fst (cached_trace cached_events empty_table empty_slots)) =
    map key (fst (baseline_trace reference_events empty_table)).
  Proof. rewrite answer_keys, baseline_keys by apply empty_valid. auto. Qed.

  (** Collision regression: interleave two different keys with the same slot.
      Both lookups after displacement recover the first allocation for the key.
      The two requests may use newly allocated nodes carrying those keys. *)
  Corollary displacement a b a' b' :
    2 <= limit -> index a = index b -> key a <> key b ->
    key a' = key a -> key b' = key b ->
    fst (cached_trace (Request a :: Request b :: Request a' :: Request b' :: nil)
             empty_table empty_slots) = a :: b :: a :: b :: nil.
  Proof.
    intros Hlim _ Hab Ha Hb. rewrite from_empty.
    cbv [baseline_trace reference lookup empty_table insert writes fst].
    destruct limit as [|[|rest]]; try lia. simpl.
    destruct (key_eq (key b) (key a)); [congruence|]. simpl.
    rewrite Ha, Hb.
    destruct (key_eq (key a) (key b)); [congruence|].
    destruct (key_eq (key a) (key a)); [|congruence].
    destruct (key_eq (key b) (key b)); congruence.
  Qed.
End Refinement.
