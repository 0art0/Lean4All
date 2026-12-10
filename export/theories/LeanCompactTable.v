(* Distributed under the terms of the MIT license. *)
(** A table keyed by export ids, backed by primitive persistent arrays.

    Export ids are dense: nearly every record defines the id that follows
    the previous one.  [tbl A] stores the entries of the ids [0 .. count-1]
    in a directory of pages of 16384 cells ([PrimArray] holds at most
    [max_length] = 4194303 cells, hence two levels), and every other entry
    in a [ParseTable].  The functions are total: an id that is not the next
    dense one, or lies beyond the capacity of the directory, takes the
    [ParseTable].

    The laws are those of a finite map ([tbl_find_empty],
    [tbl_find_set_same], [tbl_find_set_other]) under the invariant [twf]
    that every started page has 16384 cells.  They rest on the primitive
    integers and on the array primitives with [ArrayAxioms]. *)
From Stdlib Require Import ZArith Lia Uint63 PArray.
From MetaRocq.Export Require Import LeanTranslate.
From MetaRocq.Export Require LeanCompactMatcher.
Set Default Goal Selector "!".
Local Open Scope uint63_scope.

(** ** Ids as machine integers *)

(** The answer for a positive of more than 40 bits; no count reaches it. *)
Definition far : int := 4611686018427387904.

Fixpoint pos_key (n : nat) (p : positive) (bit acc : int) : int :=
  match n with
  | O => far
  | S n =>
    match p with
    | xH => acc + bit
    | xO p => pos_key n p (bit + bit) acc
    | xI p => pos_key n p (bit + bit) (acc + bit)
    end
  end.

Definition key (id : N) : int :=
  match id with
  | N0 => 0
  | Npos p => pos_key 40 p 1 0
  end.

Lemma pos_key_spec n p bit acc k :
  (0 <= k)%Z -> (k + Z.of_nat n <= 61)%Z -> to_Z bit = (2 ^ k)%Z -> (to_Z acc < 2 ^ k)%Z ->
  pos_key n p bit acc = far \/ to_Z (pos_key n p bit acc) = (to_Z acc + 2 ^ k * Zpos p)%Z.
Proof.
  revert p bit acc k. induction n as [|n ih]; intros p bit acc k hk hn hb ha; [now left|].
  assert (hp : (2 ^ k * 2 = 2 ^ (k + 1))%Z) by (rewrite Z.pow_add_r by lia; reflexivity).
  assert (hlt : (2 ^ (k + 1) <= 2 ^ 61)%Z) by (apply Z.pow_le_mono_r; lia).
  assert (h61 : (2 ^ 61 < wB)%Z) by reflexivity.
  pose proof (to_Z_bounded acc) as hacc.
  assert (hbb : to_Z (bit + bit) = (2 ^ (k + 1))%Z).
  { rewrite add_spec, hb, Z.mod_small; lia. }
  assert (hab : to_Z (acc + bit) = (to_Z acc + 2 ^ k)%Z).
  { rewrite add_spec, hb, Z.mod_small; lia. }
  destruct p as [p|p|]; cbn [pos_key].
  - destruct (ih p (bit + bit) (acc + bit) (k + 1)%Z ltac:(lia) ltac:(lia) hbb ltac:(lia)) as [e|e]; [now left|right].
    rewrite e, hab, <- hp. lia.
  - destruct (ih p (bit + bit) acc (k + 1)%Z ltac:(lia) ltac:(lia) hbb ltac:(lia)) as [e|e]; [now left|right].
    rewrite e, <- hp. lia.
  - right. rewrite hab. lia.
Qed.

(** Either the id itself or [far]. *)
Lemma key_spec id : key id = far \/ to_Z (key id) = Z.of_N id.
Proof.
  destruct id as [|p]; [now right|]. cbn [key].
  destruct (pos_key_spec 40 p 1 0 0 ltac:(lia) ltac:(lia) eq_refl eq_refl) as [e|e]; [now left|right].
  rewrite e. change (to_Z 0) with 0%Z. cbn [Z.of_N]. lia.
Qed.

(** ** The table *)

Record tbl (A : Type) := {
  t_pages : array (array A);
  t_count : int;
  t_sparse : ParseTable.t A;
  t_dummy : A }.
Arguments t_pages {A}. Arguments t_count {A}. Arguments t_sparse {A}. Arguments t_dummy {A}.

Definition tbl_empty {A} (d : A) : tbl A :=
  {| t_pages := make 16 (make 0 d); t_count := 0; t_sparse := ParseTable.empty A; t_dummy := d |}.

Definition tbl_find {A} (t : tbl A) (id : N) : option A :=
  let k := key id in
  if k <? t_count t then Some (t_pages t).[k >> 14].[k land 16383]
  else ParseTable.find (N.succ_pos id) (t_sparse t).

Fixpoint copy_into {A} (n : nat) (i : int) (src dst : array A) : array A :=
  match n with
  | O => dst
  | S n => copy_into n (i + 1) src dst.[i <- src.[i]]
  end.

(** A directory twice as long with the same pages. *)
Definition grow {A} (ps : array (array A)) : array (array A) :=
  let n := length ps in
  copy_into (Z.to_nat (to_Z n)) 0 ps (make (2 * n) (default ps)).

Definition tbl_sparse_set {A} (t : tbl A) (id : N) (v : A) : tbl A :=
  {| t_pages := t_pages t; t_count := t_count t;
     t_sparse := ParseTable.add (N.succ_pos id) v (t_sparse t); t_dummy := t_dummy t |}.

(** [tbl_set t id v] is meant for an [id] absent from [t]. *)
Definition tbl_set {A} (t : tbl A) (id : N) (v : A) : tbl A :=
  let k := key id in
  if k =? t_count t then
    let p := k >> 14 in
    let s := k land 16383 in
    let ps := if p =? length (t_pages t) then grow (t_pages t) else t_pages t in
    if p <? length ps then
      let page := if s =? 0 then make 16384 (t_dummy t) else ps.[p] in
      {| t_pages := ps.[p <- page.[s <- v]]; t_count := k + 1;
         t_sparse := t_sparse t; t_dummy := t_dummy t |}
    else tbl_sparse_set t id v
  else tbl_sparse_set t id v.

(** ** Arithmetic of the two levels *)

Lemma split_idx k :
  to_Z (k land 16383) = (to_Z k mod 16384)%Z /\ to_Z (k >> 14) = (to_Z k / 16384)%Z.
Proof.
  split.
  - change 16383 with ((1 << 14) - 1).
    rewrite (land_spec' k ((1 << 14) - 1)).
    change (to_Z ((1 << 14) - 1)) with (Z.ones 14). rewrite Z.land_ones by lia. reflexivity.
  - rewrite lsr_spec. reflexivity.
Qed.

Lemma max_length_val : to_Z max_length = 4194303%Z.
Proof. reflexivity. Qed.

Lemma length_bound {A} (t : array A) : (to_Z (length t) <= 4194303)%Z.
Proof. rewrite <- max_length_val. apply leb_spec, leb_length. Qed.

Lemma page_length {A} (d : A) : length (make 16384 d) = 16384.
Proof. rewrite length_make. reflexivity. Qed.

Lemma int_neq (i j : int) : to_Z i <> to_Z j -> i <> j.
Proof. intros h e. apply h. now rewrite e. Qed.

(** ** Growing the directory *)

Lemma copy_into_length {A} n i (src dst : array A) : length (copy_into n i src dst) = length dst.
Proof.
  revert i dst. induction n as [|n ih]; intros i dst; cbn [copy_into]; [reflexivity|].
  now rewrite ih, length_set.
Qed.

Lemma copy_into_get {A} n i (src dst : array A) q :
  (to_Z i + Z.of_nat n <= to_Z (length dst))%Z ->
  (copy_into n i src dst).[q] =
  if ((to_Z i <=? to_Z q) && (to_Z q <? to_Z i + Z.of_nat n))%Z%bool then src.[q] else dst.[q].
Proof.
  revert i dst. induction n as [|n ih]; intros i dst hb; cbn [copy_into].
  - destruct (to_Z i <=? to_Z q)%Z eqn:e1; cbn [andb]; [|reflexivity].
    destruct (to_Z q <? to_Z i + Z.of_nat 0)%Z eqn:e2; [|reflexivity].
    apply Z.leb_le in e1. apply Z.ltb_lt in e2. lia.
  - pose proof (to_Z_bounded i) as bi. pose proof (to_Z_bounded (length dst)) as bl.
    assert (hi : to_Z (i + 1) = (to_Z i + 1)%Z).
    { rewrite add_spec. change (to_Z 1) with 1%Z. rewrite Z.mod_small; lia. }
    rewrite ih by (rewrite length_set, hi; lia). rewrite hi.
    destruct (Z.eq_dec (to_Z q) (to_Z i)) as [e|ne].
    + apply to_Z_inj in e. subst q.
      replace (to_Z i + 1 <=? to_Z i)%Z with false by (symmetry; apply Z.leb_gt; lia).
      replace (to_Z i <=? to_Z i)%Z with true by (symmetry; apply Z.leb_le; lia).
      replace (to_Z i <? to_Z i + Z.of_nat (S n))%Z with true by (symmetry; apply Z.ltb_lt; lia).
      cbn [andb]. apply get_set_same. apply ltb_spec. lia.
    + rewrite get_set_other by (apply int_neq; lia).
      replace (to_Z i + 1 <=? to_Z q)%Z with (to_Z i <=? to_Z q)%Z.
      2:{ destruct (to_Z i <=? to_Z q)%Z eqn:e1; symmetry;
            [apply Z.leb_le; apply Z.leb_le in e1|apply Z.leb_gt; apply Z.leb_gt in e1]; lia. }
      replace (to_Z q <? to_Z i + 1 + Z.of_nat n)%Z with (to_Z q <? to_Z i + Z.of_nat (S n))%Z
        by (f_equal; lia).
      reflexivity.
Qed.

Lemma grow_get {A} (ps : array (array A)) q :
  (to_Z q < to_Z (length ps))%Z -> (grow ps).[q] = ps.[q].
Proof.
  intros hq. unfold grow.
  pose proof (to_Z_bounded (length ps)) as bl. pose proof (to_Z_bounded q) as bq.
  pose proof (length_bound ps) as hl.
  rewrite copy_into_get.
  - change (to_Z 0) with 0%Z. rewrite Z2Nat.id by lia.
    replace (0 <=? to_Z q)%Z with true by (symmetry; apply Z.leb_le; lia).
    replace (to_Z q <? 0 + to_Z (length ps))%Z with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
  - change (to_Z 0) with 0%Z. rewrite Z2Nat.id by lia. rewrite length_make.
    assert (h2 : to_Z (2 * length ps) = (2 * to_Z (length ps))%Z).
    { rewrite mul_spec. change (to_Z 2) with 2%Z. rewrite Z.mod_small; [reflexivity|].
      change wB with 9223372036854775808%Z. lia. }
    destruct (2 * length ps <=? max_length) eqn:e.
    + rewrite h2. lia.
    + apply leb_spec, leb_length.
Qed.

(** ** The invariant *)

(** The dense ids fit the directory and every started page is complete. *)
Definition twf {A} (t : tbl A) : Prop :=
  (to_Z (t_count t) <= to_Z (length (t_pages t)) * 16384)%Z /\
  forall p, (to_Z p * 16384 < to_Z (t_count t))%Z -> length (t_pages t).[p] = 16384.

Lemma twf_empty {A} (d : A) : twf (tbl_empty d).
Proof.
  split; cbn [tbl_empty t_count t_pages].
  - change (to_Z 0) with 0%Z. pose proof (to_Z_bounded (length (make 16 (make 0 d)))). lia.
  - intros p h. change (to_Z 0) with 0%Z in h. pose proof (to_Z_bounded p). lia.
Qed.

Lemma tbl_find_empty {A} (d : A) id : tbl_find (tbl_empty d) id = None.
Proof.
  unfold tbl_find. cbn [tbl_empty t_count t_sparse].
  destruct (key id <? 0) eqn:e; [|reflexivity].
  apply ltb_spec in e. change (to_Z 0) with 0%Z in e. pose proof (to_Z_bounded (key id)). lia.
Qed.

Lemma twf_count {A} (t : tbl A) : twf t -> (to_Z (t_count t) < to_Z far)%Z.
Proof.
  intros [h _]. pose proof (length_bound (t_pages t)).
  change (to_Z far) with 4611686018427387904%Z. lia.
Qed.

(** A key below a count is the id. *)
Lemma key_below {A} (t : tbl A) id :
  twf t -> (to_Z (key id) <= to_Z (t_count t))%Z -> to_Z (key id) = Z.of_N id.
Proof.
  intros w h. destruct (key_spec id) as [e|e]; [|exact e].
  pose proof (twf_count t w). rewrite e in h. lia.
Qed.

(** What a dense insertion does, in one statement. *)
Lemma dense_set {A} (t : tbl A) (k : int) (v : A) ps :
  twf t -> k = t_count t ->
  ps = (if k >> 14 =? length (t_pages t) then grow (t_pages t) else t_pages t) ->
  (k >> 14 <? length ps) = true ->
  let page := if k land 16383 =? 0 then make 16384 (t_dummy t) else ps.[k >> 14] in
  let t' := {| t_pages := ps.[k >> 14 <- page.[k land 16383 <- v]]; t_count := k + 1;
               t_sparse := t_sparse t; t_dummy := t_dummy t |} in
  twf t' /\ to_Z (k + 1) = (to_Z k + 1)%Z /\
  (t_pages t').[k >> 14].[k land 16383] = v /\
  forall j, (to_Z j < to_Z k)%Z ->
    (t_pages t').[j >> 14].[j land 16383] = (t_pages t).[j >> 14].[j land 16383].
Proof.
  intros w -> eps lt page t'.
  destruct w as [hc hp].
  destruct (split_idx (t_count t)) as [hs hq].
  pose proof (to_Z_bounded (t_count t)) as bk.
  pose proof (length_bound (t_pages t)) as hl.
  pose proof (length_bound ps) as hl'.
  apply ltb_spec in lt.
  pose proof (Z.div_mod (to_Z (t_count t)) 16384 ltac:(lia)) as dm.
  pose proof (Z.mod_pos_bound (to_Z (t_count t)) 16384 ltac:(lia)) as mb.
  assert (h1 : to_Z (t_count t + 1) = (to_Z (t_count t) + 1)%Z).
  { rewrite add_spec. change (to_Z 1) with 1%Z. rewrite Z.mod_small; [reflexivity|].
    change wB with 9223372036854775808%Z. lia. }
  (* the old pages are the new ones below the page of the count *)
  assert (old : forall q, (to_Z q < to_Z (t_count t >> 14))%Z -> ps.[q] = (t_pages t).[q]).
  { intros q hq'. rewrite eps. destruct (t_count t >> 14 =? length (t_pages t)) eqn:e; [|reflexivity].
    apply eqb_spec in e. apply grow_get. rewrite <- e. exact hq'. }
  (* a started page is the old one *)
  assert (same : to_Z (t_count t land 16383) <> 0%Z -> ps = t_pages t).
  { intros nz. rewrite eps. destruct (t_count t >> 14 =? length (t_pages t)) eqn:e; [|reflexivity].
    apply eqb_spec in e. rewrite <- e, hq in hc. lia. }
  assert (plen : length page = 16384).
  { subst page. destruct (t_count t land 16383 =? 0) eqn:z.
    - apply page_length.
    - assert (nz : to_Z (t_count t land 16383) <> 0%Z).
      { intros e. change 0%Z with (to_Z 0) in e. apply to_Z_inj in e. rewrite e in z. discriminate. }
      rewrite (same nz). apply hp. rewrite hq. lia. }
  assert (inb : (t_count t land 16383 <? length page) = true).
  { apply ltb_spec. rewrite plen, hs. change (to_Z 16384) with 16384%Z. lia. }
  assert (inp : (t_count t >> 14 <? length ps) = true) by now apply ltb_spec.
  subst t'. split; [|split; [exact h1|split]].
  - split; cbn [t_count t_pages].
    + rewrite length_set, h1. rewrite hq in lt. lia.
    + intros p hlt. rewrite h1 in hlt.
      destruct (Z.eq_dec (to_Z p) (to_Z (t_count t >> 14))) as [e|ne].
      * apply to_Z_inj in e. subst p. rewrite get_set_same by exact inp.
        now rewrite length_set.
      * rewrite get_set_other by (apply int_neq; lia).
        assert (to_Z p < to_Z (t_count t >> 14))%Z by (rewrite hq in *; nia).
        rewrite old by assumption. apply hp. rewrite hq in *. nia.
  - cbn [t_pages]. rewrite get_set_same by exact inp. now apply get_set_same.
  - intros j hj. cbn [t_pages].
    destruct (split_idx j) as [js jq].
    pose proof (to_Z_bounded j) as bj.
    pose proof (Z.div_mod (to_Z j) 16384 ltac:(lia)) as jdm.
    pose proof (Z.mod_pos_bound (to_Z j) 16384 ltac:(lia)) as jmb.
    destruct (Z.eq_dec (to_Z (j >> 14)) (to_Z (t_count t >> 14))) as [e|ne].
    + pose proof e as e'. apply to_Z_inj in e'. rewrite e'.
      rewrite get_set_same by exact inp.
      rewrite get_set_other by (apply int_neq; rewrite hs, js; rewrite hq, jq in e; lia).
      assert (nz : to_Z (t_count t land 16383) <> 0%Z) by (rewrite hs; rewrite hq, jq in e; lia).
      subst page. destruct (t_count t land 16383 =? 0) eqn:z.
      * apply eqb_spec in z. rewrite z in nz. now elim nz.
      * now rewrite (same nz).
    + rewrite get_set_other by (apply int_neq; lia).
      rewrite old; [reflexivity|].
      assert (to_Z j / 16384 <= to_Z (t_count t) / 16384)%Z by (apply Z.div_le_mono; lia).
      rewrite hq, jq in *. lia.
Qed.

(** ** The laws *)

Lemma twf_sparse_set {A} (t : tbl A) id v : twf t -> twf (tbl_sparse_set t id v).
Proof. intros w. exact w. Qed.

Lemma tbl_set_wf {A} (t : tbl A) id v : twf t -> twf (tbl_set t id v).
Proof.
  intros w. unfold tbl_set.
  destruct (key id =? t_count t) eqn:e; [|exact w].
  set (ps := if _ =? _ then _ else _).
  destruct (key id >> 14 <? length ps) eqn:lt; [|exact w].
  apply eqb_spec in e.
  exact (proj1 (dense_set t (key id) v ps w e eq_refl lt)).
Qed.

Lemma tbl_find_set_same {A} (t : tbl A) id v :
  twf t -> tbl_find t id = None -> tbl_find (tbl_set t id v) id = Some v.
Proof.
  intros w absent.
  assert (sp : tbl_find (tbl_sparse_set t id v) id = Some v).
  { unfold tbl_find in *. cbn [tbl_sparse_set t_count t_pages t_sparse].
    destruct (key id <? t_count t); [discriminate|]. apply ParseTable.gss. }
  unfold tbl_set.
  destruct (key id =? t_count t) eqn:e; [|exact sp].
  set (ps := if _ =? _ then _ else _).
  destruct (key id >> 14 <? length ps) eqn:lt; [|exact sp].
  apply eqb_spec in e.
  destruct (dense_set t (key id) v ps w e eq_refl lt) as (_ & h1 & hv & _).
  unfold tbl_find. cbn [t_count].
  replace (key id <? key id + 1) with true by (symmetry; apply ltb_spec; lia).
  f_equal. exact hv.
Qed.

Lemma tbl_find_set_other {A} (t : tbl A) id j v :
  twf t -> j <> id -> tbl_find (tbl_set t id v) j = tbl_find t j.
Proof.
  intros w ne.
  assert (sp : tbl_find (tbl_sparse_set t id v) j = tbl_find t j).
  { unfold tbl_find. cbn [tbl_sparse_set t_count t_pages t_sparse].
    destruct (key j <? t_count t); [reflexivity|].
    apply ParseTable.gso. intros e. apply ne. apply N.succ_inj. rewrite <- !N.succ_pos_spec. now f_equal. }
  unfold tbl_set.
  destruct (key id =? t_count t) eqn:e; [|exact sp].
  set (ps := if _ =? _ then _ else _).
  destruct (key id >> 14 <? length ps) eqn:lt; [|exact sp].
  apply eqb_spec in e.
  destruct (dense_set t (key id) v ps w e eq_refl lt) as (_ & h1 & _ & ho).
  unfold tbl_find. cbn [t_count t_sparse]. cbv zeta in ho.
  destruct (key j <? t_count t) eqn:lj.
  - apply ltb_spec in lj.
    replace (key j <? key id + 1) with true by (symmetry; apply ltb_spec; rewrite h1, e; lia).
    f_equal. apply ho. rewrite e. exact lj.
  - destruct (key j <? key id + 1) eqn:lj'; [|reflexivity].
    exfalso. apply ltb_spec in lj'. rewrite h1, e in lj'.
    assert (nlt : ~ (to_Z (key j) < to_Z (t_count t))%Z).
    { intros h. apply ltb_spec in h. rewrite h in lj. discriminate. }
    assert (ej : to_Z (key j) = to_Z (t_count t)) by lia.
    apply ne. apply N2Z.inj.
    rewrite <- (key_below t j w) by lia. rewrite <- (key_below t id w) by (rewrite e; lia).
    now rewrite e.
Qed.

(** An id is present after an insertion when it is the inserted one or was
    present. *)
Lemma tbl_find_set {A} (t : tbl A) id j v :
  twf t -> tbl_find t id = None ->
  tbl_find (tbl_set t id v) j = if N.eqb j id then Some v else tbl_find t j.
Proof.
  intros w absent. destruct (N.eqb_spec j id) as [->|ne].
  - now apply tbl_find_set_same.
  - now apply tbl_find_set_other.
Qed.

(** ** Machine integer keys

    The same accessors for an id that is already a machine integer
    [k], standing for the id [n_of_int k].  On the dense path (a lookup
    below the count, an insertion at the count) the integer indexes the
    pages directly; every other case is the accessor above on
    [n_of_int k]. *)

Notation n_of_int := LeanCompactMatcher.n_of_int.

Lemma pos_key_small n p bit acc k :
  (0 <= k)%Z -> (k + Z.of_nat n <= 61)%Z -> to_Z bit = (2 ^ k)%Z -> (to_Z acc < 2 ^ k)%Z ->
  (Zpos p < 2 ^ Z.of_nat n)%Z ->
  to_Z (pos_key n p bit acc) = (to_Z acc + 2 ^ k * Zpos p)%Z.
Proof.
  revert p bit acc k. induction n as [|n ih]; intros p bit acc k hk hn hb ha hp'.
  { change (2 ^ Z.of_nat 0)%Z with 1%Z in hp'. lia. }
  assert (hp : (2 ^ k * 2 = 2 ^ (k + 1))%Z) by (rewrite Z.pow_add_r by lia; reflexivity).
  assert (hlt : (2 ^ (k + 1) <= 2 ^ 61)%Z) by (apply Z.pow_le_mono_r; lia).
  assert (h61 : (2 ^ 61 < wB)%Z) by reflexivity.
  assert (hs : (2 ^ Z.of_nat (S n) = 2 * 2 ^ Z.of_nat n)%Z).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  pose proof (to_Z_bounded acc) as hacc.
  assert (hbb : to_Z (bit + bit) = (2 ^ (k + 1))%Z).
  { rewrite add_spec, hb, Z.mod_small; lia. }
  assert (hab : to_Z (acc + bit) = (to_Z acc + 2 ^ k)%Z).
  { rewrite add_spec, hb, Z.mod_small; lia. }
  destruct p as [p|p|]; cbn [pos_key].
  - rewrite (ih p (bit + bit) (acc + bit) (k + 1)%Z ltac:(lia) ltac:(lia) hbb ltac:(lia) ltac:(lia)).
    rewrite hab, <- hp. lia.
  - rewrite (ih p (bit + bit) acc (k + 1)%Z ltac:(lia) ltac:(lia) hbb ltac:(lia) ltac:(lia)).
    rewrite <- hp. lia.
  - rewrite hab. lia.
Qed.

(** The key of an id of at most 40 bits is the id. *)
Lemma key_small id : (Z.of_N id < 2 ^ 40)%Z -> to_Z (key id) = Z.of_N id.
Proof.
  destruct id as [|p]; [reflexivity|]. intros h. cbn [key].
  rewrite (pos_key_small 40 p 1 0 0 ltac:(lia) ltac:(lia) eq_refl eq_refl h).
  change (to_Z 0) with 0%Z. cbn [Z.of_N]. lia.
Qed.

(** An integer up to the count is the key of its id. *)
Lemma key_n_of_int {A} (t : tbl A) (k : int) :
  twf t -> (to_Z k <= to_Z (t_count t))%Z -> key (n_of_int k) = k.
Proof.
  intros [h _] le. pose proof (length_bound (t_pages t)) as hl. apply to_Z_inj.
  rewrite key_small; rewrite LeanCompactMatcher.n_of_int_spec; [reflexivity|].
  change (2 ^ 40)%Z with 1099511627776%Z. lia.
Qed.

Definition tbl_find_int {A} (t : tbl A) (k : int) : option A :=
  if k <? t_count t then Some (t_pages t).[k >> 14].[k land 16383]
  else tbl_find t (n_of_int k).

Lemma tbl_find_int_spec {A} (t : tbl A) (k : int) :
  twf t -> tbl_find_int t k = tbl_find t (n_of_int k).
Proof.
  intros w. unfold tbl_find_int. destruct (k <? t_count t) eqn:e; [|reflexivity].
  unfold tbl_find. apply ltb_spec in e. rewrite (key_n_of_int t k w) by lia.
  replace (k <? t_count t) with true by (symmetry; now apply ltb_spec). reflexivity.
Qed.

Definition tbl_set_int {A} (t : tbl A) (k : int) (v : A) : tbl A :=
  if k =? t_count t then
    let p := k >> 14 in
    let s := k land 16383 in
    let ps := if p =? length (t_pages t) then grow (t_pages t) else t_pages t in
    if p <? length ps then
      let page := if s =? 0 then make 16384 (t_dummy t) else ps.[p] in
      {| t_pages := ps.[p <- page.[s <- v]]; t_count := k + 1;
         t_sparse := t_sparse t; t_dummy := t_dummy t |}
    else tbl_sparse_set t (n_of_int k) v
  else tbl_set t (n_of_int k) v.

Lemma tbl_set_int_spec {A} (t : tbl A) (k : int) (v : A) :
  twf t -> tbl_set_int t k v = tbl_set t (n_of_int k) v.
Proof.
  intros w. unfold tbl_set_int. destruct (k =? t_count t) eqn:e; [|reflexivity].
  unfold tbl_set. pose proof e as e'. apply eqb_spec in e'.
  rewrite (key_n_of_int t k w) by (rewrite e'; lia). rewrite e. reflexivity.
Qed.

(** The next dense id of a table without sparse entries: it is absent. *)
Definition tbl_fresh {A} (t : tbl A) (k : int) : bool :=
  if k =? t_count t then
    match t_sparse t with ParseTable.Leaf => true | _ => false end
  else false.

Lemma tbl_fresh_spec {A} (t : tbl A) (k : int) :
  twf t -> tbl_fresh t k = true -> tbl_find t (n_of_int k) = None.
Proof.
  intros w. unfold tbl_fresh. destruct (k =? t_count t) eqn:e; [|discriminate].
  apply eqb_spec in e. destruct (t_sparse t) eqn:es; try discriminate. intros _.
  unfold tbl_find. rewrite (key_n_of_int t k w) by (rewrite e; lia). rewrite es.
  replace (k <? t_count t) with false; [reflexivity|].
  symmetry. apply Bool.not_true_is_false. intros h. apply ltb_spec in h. rewrite e in h. lia.
Qed.
