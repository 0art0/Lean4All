(* Distributed under the terms of the MIT license. *)
(** * Export format: JSON codecs

    A codec is a printer to JSON values and a parser from JSON values
    together with their round trip; the line structure is [ExportJson]'s.

    - [jcodec R]: [jenc : B -> json], [jdec : json -> option A] and
      [jenc_dec : R b a -> jdec (jenc b) = Some a].
    - [fcodec R]: the fields of an object.  [fkeys] is the static list of
      keys the codec may print, strictly sorted by byte order (= the
      order of Lean's [String], so printed objects agree with
      [Lean.Json.compress], which sorts keys); [keys_sorted] checks it by
      [eq_refl] when a codec is built.  [fenc b] prints a sublist of the
      keys, in that order ([fenc_keys]), hence sorted and without
      duplicates.  [fdec] reads keys with [assoc], i.e. the first
      occurrence, and [fdec_ext] says that it only looks at the keys of
      [fkeys]: an object is read back whatever the order of its members,
      whatever unknown keys it carries (lean4export readers ignore unknown
      keys inside a tag's object, which is how the [rocq4all] dialect adds
      data to shared records) and whatever repeated keys follow the first.

    The printed value [b] and the parsed value [a] are related by a
    relation [R b a] rather than equal (as in the former token codecs): references are
    printed as ids and parsed as what the parser's table holds for them,
    and AVL sets are read back up to [Equal].  Exact codecs use [eq]
    ([ljcodec], [lfcodec]).

    Combinators: [c_field], [c_ofield] (a key printed only when the value
    is not the default, read as the default when absent), [c_fpair]
    (disjoint fields, merged in key order), [c_object], [c_tagged] (an
    object with exactly one key), [c_list], [c_option] ([null] for
    [None]), [c_enum] (strings), [c_N], [c_nat], [c_string], [c_bool],
    [c_unit] ([null]), and the views [c_view], [c_iso], [c_lview],
    [c_canon], [c_weaken] (and [c_fview], [c_fiso], [c_fweaken] for
    fields).

    Extraction: the printers and parsers of lists are tail recursive; the
    field lists of objects are bounded by the static key lists, so the
    merge of [c_fpair] recurses in the number of keys only. *)
From Stdlib Require Import List NArith Bool Lia Sorted Permutation RelationClasses.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Export Require Export ExportJson.
Import ListNotations.

(** ** Keys *)

(** [String.compare] is byte order; [StringOT] states its properties. *)
Lemma string_compare_refl k : String.compare k k = Eq.
Proof. exact (StringOT.compare_refl k). Qed.

Lemma string_compare_eq k k' : String.compare k k' = Eq -> k = k'.
Proof. exact (proj1 (StringOT.compare_eq k k')). Qed.

Lemma string_compare_sym k k' : String.compare k k' = CompOpp (String.compare k' k).
Proof. exact (StringOT.compare_sym k k'). Qed.

Definition key_lt (k k' : string) : Prop := String.compare k k' = Lt.

Lemma key_lt_irrefl k : ~ key_lt k k.
Proof. unfold key_lt. rewrite string_compare_refl. discriminate. Qed.

#[local] Instance key_lt_trans : Transitive key_lt.
Proof. intros x y z. unfold key_lt. exact (StringOT.compare_trans x y z Lt). Qed.

Lemma key_lt_gt k k' : String.compare k k' = Gt -> key_lt k' k.
Proof. unfold key_lt. intros e. now rewrite string_compare_sym, e. Qed.

Lemma string_eqb_spec k k' : String.eqb k k' = true <-> k = k'.
Proof.
  rewrite String.eqb_compare. split.
  - destruct (String.compare k k') eqn:e; try discriminate. intros _. now apply string_compare_eq.
  - intros ->. now rewrite string_compare_refl.
Qed.

Lemma string_eqb_refl k : String.eqb k k = true.
Proof. now apply string_eqb_spec. Qed.

(** Strictly sorted, checked by computation. *)
Fixpoint keys_sorted (ks : list string) : bool :=
  match ks with
  | k :: ((k' :: _) as ks) =>
    match String.compare k k' with
    | Lt => keys_sorted ks
    | _ => false
    end
  | _ => true
  end.

Lemma keys_sorted_spec ks : keys_sorted ks = true -> StronglySorted key_lt ks.
Proof.
  intros h. apply Sorted_StronglySorted; [exact key_lt_trans|].
  induction ks as [|k ks ih]; [constructor|].
  destruct ks as [|k' ks]; [repeat constructor|].
  cbn in h. destruct (String.compare k k') eqn:e; try discriminate.
  constructor; [now apply ih|]. constructor. exact e.
Qed.

(** The first value of key [k]. *)
Fixpoint assoc (k : string) (kvs : list (string * json)) : option json :=
  match kvs with
  | [] => None
  | (k', v) :: kvs => if String.eqb k k' then Some v else assoc k kvs
  end.

Lemma assoc_cons k k' v kvs : assoc k ((k', v) :: kvs) = if String.eqb k k' then Some v else assoc k kvs.
Proof. reflexivity. Qed.

Lemma assoc_not_in k kvs : ~ In k (map fst kvs) -> assoc k kvs = None.
Proof.
  induction kvs as [|[k' v] kvs ih]; cbn; intros h; [reflexivity|].
  destruct (String.eqb k k') eqn:e.
  - apply string_eqb_spec in e. subst. tauto.
  - apply ih. tauto.
Qed.

(** *** Sublists *)

Inductive sublist {A} : list A -> list A -> Prop :=
| sublist_nil : sublist [] []
| sublist_skip x l l' : sublist l l' -> sublist l (x :: l')
| sublist_keep x l l' : sublist l l' -> sublist (x :: l) (x :: l').

Lemma sublist_nil_l {A} (l : list A) : sublist [] l.
Proof. induction l; constructor; assumption. Qed.

Lemma sublist_refl {A} (l : list A) : sublist l l.
Proof. induction l; constructor; assumption. Qed.

Lemma sublist_incl {A} (l l' : list A) : sublist l l' -> incl l l'.
Proof.
  induction 1 as [|x l l' _ ih|x l l' _ ih]; intros y hy; [exact hy|right; now apply ih|].
  destruct hy as [<-|hy]; [now left|right; now apply ih].
Qed.

Lemma sublist_sorted l l' : sublist l l' -> StronglySorted key_lt l' -> StronglySorted key_lt l.
Proof.
  induction 1 as [|x l l' _ ih|x l l' hs ih]; intros h; [constructor| |].
  - apply ih. now inversion h.
  - inversion h as [|? ? h' hf]; subst. constructor; [now apply ih|].
    apply Forall_forall. intros y hy. apply (sublist_incl _ _ hs) in hy.
    rewrite Forall_forall in hf. now apply hf.
Qed.

(** Sublists of a strictly sorted list are the sorted lists of its elements. *)
Lemma sorted_incl_sublist a k :
  StronglySorted key_lt a -> StronglySorted key_lt k -> incl a k -> sublist a k.
Proof.
  intros ha hk. revert a ha. induction hk as [|y k hk ih hf]; intros a ha hi.
  { destruct a as [|x a]; [constructor|]. exfalso. exact (hi x (or_introl eq_refl)). }
  destruct a as [|x a]; [apply sublist_nil_l|].
  inversion ha as [|? ? ha' hfa]; subst. rewrite Forall_forall in hf, hfa.
  destruct (String.eqb x y) eqn:e.
  - apply string_eqb_spec in e. subst. apply sublist_keep. apply ih; [exact ha'|].
    intros z hz. destruct (hi z (or_intror hz)) as [<-|hz']; [|exact hz'].
    exfalso. exact (key_lt_irrefl _ (hfa _ hz)).
  - assert (x <> y) as hne by (intros ->; now rewrite (string_eqb_refl y) in e).
    apply sublist_skip. apply ih; [exact ha|].
    intros z hz. destruct (hi z hz) as [<-|hz']; [|exact hz'].
    exfalso. destruct hz as [<-|hz]; [now apply hne|].
    (* y is in a, so x < y; x is in k, so y < x *)
    destruct (hi x (or_introl eq_refl)) as [->|hx]; [now apply hne|].
    apply (key_lt_irrefl x). transitivity y; [exact (hfa _ hz)|exact (hf _ hx)].
Qed.

(** *** Merging by key *)

Definition merge_by {X} (key : X -> string) : list X -> list X -> list X :=
  fix merge l1 :=
    match l1 with
    | [] => fun l2 => l2
    | x1 :: l1' =>
      fix merge_aux l2 :=
        match l2 with
        | [] => l1
        | x2 :: l2' =>
          match String.compare (key x1) (key x2) with
          | Gt => x2 :: merge_aux l2'
          | _ => x1 :: merge l1' l2
          end
        end
    end.

Lemma merge_by_nil_r {X} (key : X -> string) l : merge_by key l [] = l.
Proof. destruct l; reflexivity. Qed.

Lemma merge_by_cons {X} (key : X -> string) x1 l1 x2 l2 :
  merge_by key (x1 :: l1) (x2 :: l2) =
  match String.compare (key x1) (key x2) with
  | Gt => x2 :: merge_by key (x1 :: l1) l2
  | _ => x1 :: merge_by key l1 (x2 :: l2)
  end.
Proof. reflexivity. Qed.

Definition merge_keys : list string -> list string -> list string := merge_by (fun k => k).

Lemma map_merge_by {X} (key : X -> string) l1 l2 :
  map key (merge_by key l1 l2) = merge_keys (map key l1) (map key l2).
Proof.
  unfold merge_keys. revert l2. induction l1 as [|x1 l1 ih1]; intros l2; [reflexivity|].
  induction l2 as [|x2 l2 ih2]; [now rewrite !merge_by_nil_r|].
  cbn [map]. rewrite !merge_by_cons.
  destruct (String.compare (key x1) (key x2)); cbn [map]; now rewrite ?ih1, ?ih2.
Qed.

Lemma merge_by_perm {X} (key : X -> string) l1 l2 : Permutation (merge_by key l1 l2) (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|x1 l1 ih1]; intros l2; [reflexivity|].
  induction l2 as [|x2 l2 ih2]; [rewrite merge_by_nil_r, app_nil_r; reflexivity|].
  rewrite merge_by_cons. destruct (String.compare (key x1) (key x2)).
  1, 2: cbn; constructor; apply ih1.
  cbn. rewrite ih2. cbn. apply Permutation_cons_app with (l1 := x1 :: l1) (l2 := l2).
  reflexivity.
Qed.

Lemma merge_keys_sorted ks1 ks2 :
  StronglySorted key_lt ks1 -> StronglySorted key_lt ks2 ->
  (forall k, In k ks1 -> In k ks2 -> False) -> StronglySorted key_lt (merge_keys ks1 ks2).
Proof.
  unfold merge_keys. revert ks2. induction ks1 as [|x1 ks1 ih1]; intros ks2 h1 h2 hd; [exact h2|].
  induction ks2 as [|x2 ks2 ih2]; [now rewrite merge_by_nil_r|].
  inversion h1 as [|? ? h1' hf1]; inversion h2 as [|? ? h2' hf2]; subst.
  rewrite Forall_forall in hf1, hf2.
  rewrite merge_by_cons. destruct (String.compare x1 x2) eqn:e.
  - exfalso. apply string_compare_eq in e. subst. exact (hd x2 (or_introl eq_refl) (or_introl eq_refl)).
  - constructor.
    + apply ih1; [exact h1'|exact h2|]. intros k hk hk'. exact (hd k (or_intror hk) hk').
    + apply Forall_forall. intros k hk. apply (Permutation_in _ (merge_by_perm _ _ _)) in hk.
      apply in_app_or in hk as [hk|[<-|hk]]; [now apply hf1|exact e|].
      transitivity x2; [exact e|now apply hf2].
  - pose proof (key_lt_gt _ _ e) as e'.
    constructor.
    + apply ih2; [exact h2'|]. intros k hk hk'. exact (hd k hk (or_intror hk')).
    + apply Forall_forall. intros k hk. apply (Permutation_in _ (merge_by_perm _ _ _)) in hk.
      apply in_app_or in hk as [[<-|hk]|hk]; [exact e'| |now apply hf2].
      transitivity x1; [exact e'|now apply hf1].
Qed.

Lemma merge_keys_disjoint ks1 ks2 :
  StronglySorted key_lt (merge_keys ks1 ks2) -> forall k, In k ks1 -> In k ks2 -> False.
Proof.
  intros h k h1 h2.
  assert (NoDup (merge_keys ks1 ks2)) as hn.
  { clear -h. induction h as [|x l _ ih hf]; constructor; [|exact ih].
    intros hx. rewrite Forall_forall in hf. exact (key_lt_irrefl _ (hf x hx)). }
  apply (Permutation_NoDup (merge_by_perm _ _ _)) in hn. clear h.
  induction ks1 as [|x ks1 ih]; [exact h1|].
  inversion hn as [|? ? hx hn']; subst. destruct h1 as [<-|h1].
  - apply hx. apply in_or_app. now right.
  - now apply ih.
Qed.

Lemma assoc_merge k l1 l2 :
  ~ (In k (map fst l1) /\ In k (map fst l2)) ->
  assoc k (merge_by fst l1 l2) = match assoc k l1 with Some v => Some v | None => assoc k l2 end.
Proof.
  revert l2. induction l1 as [|[k1 v1] l1 ih1]; intros l2 h; [reflexivity|].
  induction l2 as [|[k2 v2] l2 ih2].
  { rewrite merge_by_nil_r. now destruct (assoc k ((k1, v1) :: l1)). }
  rewrite merge_by_cons. cbn [fst]. destruct (String.compare k1 k2).
  1, 2: cbn [assoc]; destruct (String.eqb k k1); [reflexivity|]; apply ih1;
    intros [h1 h2]; apply h; split; [now right|exact h2].
  rewrite (assoc_cons k k2 v2 (merge_by fst _ l2)), (assoc_cons k k2 v2 l2).
  destruct (String.eqb k k2) eqn:e2.
  - apply string_eqb_spec in e2. subst.
    rewrite (assoc_not_in k2 ((k1, v1) :: l1)); [reflexivity|].
    intros hk. apply h. split; [exact hk|now left].
  - rewrite ih2; [reflexivity|]. intros [h1 h2]. apply h. split; [exact h1|now right].
Qed.

(** ** Codecs *)

Record jcodec {B A : Type} (R : B -> A -> Prop) := mk_jcodec {
  jenc : B -> json;
  jdec : json -> option A;
  jenc_dec : forall b a, R b a -> jdec (jenc b) = Some a }.

Arguments jcodec {B A} R.
Arguments mk_jcodec {B A R}.
Arguments jenc {B A R} c b : rename.
Arguments jdec {B A R} c j : rename.
Arguments jenc_dec {B A R} c b a : rename.

Record fcodec {B A : Type} (R : B -> A -> Prop) := mk_fcodec {
  fkeys : list string;
  fenc : B -> list (string * json);
  fdec : list (string * json) -> option A;
  fkeys_sorted : keys_sorted fkeys = true;
  fenc_keys : forall b, sublist (map fst (fenc b)) fkeys;
  fdec_ext : forall b a kvs, R b a ->
    (forall k, In k fkeys -> assoc k kvs = assoc k (fenc b)) -> fdec kvs = Some a }.

Arguments fcodec {B A} R.
Arguments mk_fcodec {B A R}.
Arguments fkeys {B A R} c : rename.
Arguments fenc {B A R} c b : rename.
Arguments fdec {B A R} c kvs : rename.
Arguments fkeys_sorted {B A R} c : rename.
Arguments fenc_keys {B A R} c b : rename.
Arguments fdec_ext {B A R} c b a kvs : rename.

Abbreviation ljcodec A := (@jcodec A A (@eq A)).
Abbreviation lfcodec A := (@fcodec A A (@eq A)).

Lemma jenc_dec_eq {A} (c : ljcodec A) a : jdec c (jenc c a) = Some a.
Proof. now apply jenc_dec. Qed.

Lemma fenc_dec {B A} {R : B -> A -> Prop} (c : fcodec R) b a : R b a -> fdec c (fenc c b) = Some a.
Proof. intros h. now apply (fdec_ext c b a). Qed.

(** Printed fields are strictly sorted, hence without duplicates. *)
Lemma fenc_sorted {B A} {R : B -> A -> Prop} (c : fcodec R) b : StronglySorted key_lt (map fst (fenc c b)).
Proof. eapply sublist_sorted; [apply fenc_keys|apply keys_sorted_spec, fkeys_sorted]. Qed.

(** ** Relations used by the combinators *)

Definition prod_rel {B1 A1 B2 A2} (R1 : B1 -> A1 -> Prop) (R2 : B2 -> A2 -> Prop)
  (b : B1 * B2) (a : A1 * A2) : Prop :=
  R1 (fst b) (fst a) /\ R2 (snd b) (snd a).

Definition option_rel {B A} (R : B -> A -> Prop) (b : option B) (a : option A) : Prop :=
  match b, a with
  | None, None => True
  | Some b, Some a => R b a
  | _, _ => False
  end.

(** [b] is printed only when it is not the default; an absent key is read
    as [dflt]. *)
Definition ofield_rel {B A} (R : B -> A -> Prop) (is_dflt : B -> bool) (dflt : A) (b : B) (a : A) : Prop :=
  if is_dflt b then a = dflt else R b a.

Lemma Forall2_eq {A} (l l' : list A) : l = l' -> Forall2 eq l l'.
Proof. intros ->. induction l'; constructor; auto. Qed.

Lemma option_rel_eq {A} (o o' : option A) : o = o' -> option_rel eq o o'.
Proof. intros ->. destruct o'; cbn; auto. Qed.

Lemma prod_rel_eq {A1 A2} (p p' : A1 * A2) : p = p' -> prod_rel eq eq p p'.
Proof. intros ->. split; reflexivity. Qed.

(** ** Weakening and views *)

Definition c_weaken {B A} {R R' : B -> A -> Prop} (c : jcodec R)
  (h : forall b a, R' b a -> R b a) : jcodec R' :=
  mk_jcodec (jenc c) (jdec c) (fun b a hr => jenc_dec c b a (h b a hr)).

Definition dec_view {X A0 A} (d : X -> option A0) (gA : A0 -> option A) (x : X) : option A :=
  match d x with
  | Some a0 => gA a0
  | None => None
  end.

Lemma c_view_enc_dec {B0 A0 B A} {R0 : B0 -> A0 -> Prop} (c : jcodec R0)
  (fB : B -> B0) (gA : A0 -> option A) b a :
  (exists a0, R0 (fB b) a0 /\ gA a0 = Some a) -> dec_view (jdec c) gA (jenc c (fB b)) = Some a.
Proof. intros (a0 & hr & hg). unfold dec_view. now rewrite (jenc_dec c _ _ hr). Qed.

(** Print through [fB], parse through a partial [gA]. *)
Definition c_view {B0 A0 B A} {R0 : B0 -> A0 -> Prop} (c : jcodec R0)
  (fB : B -> B0) (gA : A0 -> option A) :
  jcodec (fun b a => exists a0, R0 (fB b) a0 /\ gA a0 = Some a) :=
  mk_jcodec (fun b => jenc c (fB b)) (dec_view (jdec c) gA) (c_view_enc_dec c fB gA).

(** An isomorphism on both sides, e.g. records viewed as tuples. *)
Definition c_iso {B0 A0 B A} {R0 : B0 -> A0 -> Prop} (c : jcodec R0)
  (fB : B -> B0) (fA : A -> A0) (gA : A0 -> A) (h : forall a, gA (fA a) = a) :
  jcodec (fun b a => R0 (fB b) (fA a)) :=
  c_weaken (c_view c fB (fun a0 => Some (gA a0)))
    (fun b a hr => ex_intro _ (fA a) (conj hr (f_equal Some (h a)))).

Lemma c_lview_rel {B0 B} (fB : B -> B0) (gA : B0 -> option B)
  (h : forall b, gA (fB b) = Some b) b a :
  b = a -> exists a0, fB b = a0 /\ gA a0 = Some a.
Proof. intros <-. exists (fB b). split; [reflexivity|apply h]. Qed.

(** Exact codecs through a section/retraction pair. *)
Definition c_lview {B0 B} (c : ljcodec B0) (fB : B -> B0) (gA : B0 -> option B)
  (h : forall b, gA (fB b) = Some b) : ljcodec B :=
  c_weaken (c_view c fB gA) (c_lview_rel fB gA h).

Lemma c_canon_rel {B0 B} (fB : B -> B0) (gA : B0 -> B) b a :
  a = gA (fB b) -> exists a0, fB b = a0 /\ Some (gA a0) = Some a.
Proof. intros ->. exists (fB b). split; reflexivity. Qed.

(** Parse back to a canonical representative [gA (fB b)]. *)
Definition c_canon {B0 B} (c : ljcodec B0) (fB : B -> B0) (gA : B0 -> B) :
  jcodec (fun b a => a = gA (fB b)) :=
  c_weaken (c_view c fB (fun a0 => Some (gA a0))) (c_canon_rel fB gA).

(** The same for fields; the keys do not change. *)
Definition c_fweaken {B A} {R R' : B -> A -> Prop} (c : fcodec R)
  (h : forall b a, R' b a -> R b a) : fcodec R' :=
  mk_fcodec (fkeys c) (fenc c) (fdec c) (fkeys_sorted c) (fenc_keys c)
    (fun b a kvs hr hk => fdec_ext c b a kvs (h b a hr) hk).

Lemma c_fview_ext {B0 A0 B A} {R0 : B0 -> A0 -> Prop} (c : fcodec R0)
  (fB : B -> B0) (gA : A0 -> option A) b a kvs :
  (exists a0, R0 (fB b) a0 /\ gA a0 = Some a) ->
  (forall k, In k (fkeys c) -> assoc k kvs = assoc k (fenc c (fB b))) ->
  dec_view (fdec c) gA kvs = Some a.
Proof. intros (a0 & hr & hg) hk. unfold dec_view. now rewrite (fdec_ext c _ _ _ hr hk). Qed.

Definition c_fview {B0 A0 B A} {R0 : B0 -> A0 -> Prop} (c : fcodec R0)
  (fB : B -> B0) (gA : A0 -> option A) :
  fcodec (fun b a => exists a0, R0 (fB b) a0 /\ gA a0 = Some a) :=
  mk_fcodec (fkeys c) (fun b => fenc c (fB b)) (dec_view (fdec c) gA) (fkeys_sorted c)
    (fun b => fenc_keys c (fB b)) (c_fview_ext c fB gA).

Definition c_fiso {B0 A0 B A} {R0 : B0 -> A0 -> Prop} (c : fcodec R0)
  (fB : B -> B0) (fA : A -> A0) (gA : A0 -> A) (h : forall a, gA (fA a) = a) :
  fcodec (fun b a => R0 (fB b) (fA a)) :=
  c_fweaken (c_fview c fB (fun a0 => Some (gA a0)))
    (fun b a hr => ex_intro _ (fA a) (conj hr (f_equal Some (h a)))).

(** ** Atoms *)

Definition c_N : ljcodec N :=
  mk_jcodec JNum (fun j => match j with JNum n => Some n | _ => None end)
    (fun b a (e : b = a) => f_equal Some e).

(** [N.to_nat] on a parsed number allocates a unary [nat], also for a
    bogus number in a malformed file; use [c_nat] only for quantities that
    the Ast stores as [nat] and that are small in legitimate files. *)
Definition c_nat : ljcodec nat :=
  c_lview c_N N.of_nat (fun n => Some (N.to_nat n)) (fun n => f_equal Some (Nat2N.id n)).

Definition c_string : ljcodec string :=
  mk_jcodec JStr (fun j => match j with JStr s => Some s | _ => None end)
    (fun b a (e : b = a) => f_equal Some e).

Definition c_bool : ljcodec bool :=
  mk_jcodec JBool (fun j => match j with JBool b => Some b | _ => None end)
    (fun b a (e : b = a) => f_equal Some e).

(** [null]. *)
Definition c_unit : ljcodec unit :=
  mk_jcodec (fun _ => JNull) (fun j => match j with JNull => Some tt | _ => None end)
    (fun b a (_ : b = a) => match a with tt => eq_refl end).

(** Enumerated types, one string per constructor. *)
Definition c_enum {A} (to : A -> string) (from : string -> option A)
  (h : forall a, from (to a) = Some a) : ljcodec A :=
  c_lview c_string to from h.

(** ** Options: [null] for [None]

    [c] must not print [null] itself; [h] is usually [fun _ => eq_refl]. *)
Definition is_null (j : json) : bool := match j with JNull => true | _ => false end.

Definition jenc_option {B} (e : B -> json) (b : option B) : json :=
  match b with
  | None => JNull
  | Some b => e b
  end.

Definition jdec_option {A} (d : json -> option A) (j : json) : option (option A) :=
  match j with
  | JNull => Some None
  | j => option_map Some (d j)
  end.

Lemma c_option_enc_dec {B A} {R : B -> A -> Prop} (c : jcodec R)
  (h : forall b, is_null (jenc c b) = false) b a :
  option_rel R b a -> jdec_option (jdec c) (jenc_option (jenc c) b) = Some a.
Proof.
  destruct b as [b|], a as [a|]; cbn; try contradiction; [|reflexivity].
  intros hr. specialize (h b). destruct (jenc c b) eqn:e; try discriminate;
    cbn; rewrite <- e, (jenc_dec c _ _ hr); reflexivity.
Qed.

Definition c_option {B A} {R : B -> A -> Prop} (c : jcodec R)
  (h : forall b, is_null (jenc c b) = false) : jcodec (option_rel R) :=
  mk_jcodec (jenc_option (jenc c)) (jdec_option (jdec c)) (c_option_enc_dec c h).

Definition c_loption {A} (c : ljcodec A) (h : forall a, is_null (jenc c a) = false) : ljcodec (option A) :=
  c_weaken (c_option c h) option_rel_eq.

(** ** Lists: arrays

    Printing and parsing are tail recursive in the length of the list. *)
Definition map_tr {X Y} (f : X -> Y) (l : list X) : list Y :=
  List.rev' (fold_left (fun acc x => f x :: acc) l []).

Lemma map_tr_spec {X Y} (f : X -> Y) l : map_tr f l = map f l.
Proof.
  unfold map_tr, List.rev'. rewrite <- List.rev_alt.
  enough (forall acc, fold_left (fun acc x => f x :: acc) l acc = List.rev (map f l) ++ acc) as h.
  { now rewrite h, app_nil_r, rev_involutive. }
  induction l as [|x l ih]; intros acc; cbn; [reflexivity|].
  rewrite ih, <- app_assoc. reflexivity.
Qed.

Fixpoint dec_all {A} (d : json -> option A) (js : list json) (acc : list A) : option (list A) :=
  match js with
  | [] => Some (List.rev' acc)
  | j :: js =>
    match d j with
    | Some a => dec_all d js (a :: acc)
    | None => None
    end
  end.

Definition jdec_list {A} (d : json -> option A) (j : json) : option (list A) :=
  match j with
  | JArr js => dec_all d js []
  | _ => None
  end.

Lemma dec_all_map {B A} {R : B -> A -> Prop} (c : jcodec R) bs as_ acc :
  Forall2 R bs as_ -> dec_all (jdec c) (map (jenc c) bs) acc = Some (List.rev acc ++ as_).
Proof.
  intros hr. revert acc. induction hr as [|b a bs as_ hr _ ih]; intros acc; cbn.
  - unfold List.rev'. now rewrite <- List.rev_alt, app_nil_r.
  - rewrite (jenc_dec c _ _ hr), ih. cbn. now rewrite <- app_assoc.
Qed.

Lemma c_list_enc_dec {B A} {R : B -> A -> Prop} (c : jcodec R) b a :
  Forall2 R b a -> jdec_list (jdec c) (JArr (map_tr (jenc c) b)) = Some a.
Proof. intros h. cbn. now rewrite map_tr_spec, (dec_all_map c _ _ _ h). Qed.

Definition c_list {B A} {R : B -> A -> Prop} (c : jcodec R) : jcodec (Forall2 R) :=
  mk_jcodec (fun b => JArr (map_tr (jenc c) b)) (jdec_list (jdec c)) (c_list_enc_dec c).

Definition c_llist {A} (c : ljcodec A) : ljcodec (list A) := c_weaken (c_list c) Forall2_eq.

(** ** Fields *)

(** A mandatory field. *)
Definition fdec_field {A} (k : string) (d : json -> option A) (kvs : list (string * json)) : option A :=
  match assoc k kvs with
  | Some j => d j
  | None => None
  end.

Lemma c_field_ext {B A} {R : B -> A -> Prop} (k : string) (c : jcodec R) b a kvs :
  R b a -> (forall k', In k' [k] -> assoc k' kvs = assoc k' [(k, jenc c b)]) ->
  fdec_field k (jdec c) kvs = Some a.
Proof.
  intros hr hk. unfold fdec_field. rewrite (hk k (or_introl eq_refl)). cbn.
  rewrite string_eqb_refl. exact (jenc_dec c _ _ hr).
Qed.

Definition c_field {B A} {R : B -> A -> Prop} (k : string) (c : jcodec R) : fcodec R :=
  mk_fcodec [k] (fun b => [(k, jenc c b)]) (fdec_field k (jdec c)) eq_refl
    (fun b => sublist_refl [k]) (c_field_ext k c).

(** An optional field: absent exactly when the value is the default. *)
Definition fenc_ofield {B} (k : string) (e : B -> json) (is_dflt : B -> bool) (b : B) :
  list (string * json) :=
  if is_dflt b then [] else [(k, e b)].

Definition fdec_ofield {A} (k : string) (d : json -> option A) (dflt : A) (kvs : list (string * json)) :
  option A :=
  match assoc k kvs with
  | Some j => d j
  | None => Some dflt
  end.

Lemma c_ofield_keys {B} (k : string) (e : B -> json) (is_dflt : B -> bool) b :
  sublist (map fst (fenc_ofield k e is_dflt b)) [k].
Proof. unfold fenc_ofield. destruct (is_dflt b); [apply sublist_nil_l|apply sublist_refl]. Qed.

Lemma c_ofield_ext {B A} {R : B -> A -> Prop} (k : string) (c : jcodec R) (is_dflt : B -> bool) (dflt : A)
  b a kvs :
  ofield_rel R is_dflt dflt b a ->
  (forall k', In k' [k] -> assoc k' kvs = assoc k' (fenc_ofield k (jenc c) is_dflt b)) ->
  fdec_ofield k (jdec c) dflt kvs = Some a.
Proof.
  unfold ofield_rel, fenc_ofield, fdec_ofield. intros hr hk.
  rewrite (hk k (or_introl eq_refl)). destruct (is_dflt b).
  - cbn. now subst.
  - cbn. rewrite string_eqb_refl. exact (jenc_dec c _ _ hr).
Qed.

Definition c_ofield {B A} {R : B -> A -> Prop} (k : string) (c : jcodec R) (is_dflt : B -> bool) (dflt : A) :
  fcodec (ofield_rel R is_dflt dflt) :=
  mk_fcodec [k] (fenc_ofield k (jenc c) is_dflt) (fdec_ofield k (jdec c) dflt) eq_refl
    (c_ofield_keys k (jenc c) is_dflt) (c_ofield_ext k c is_dflt dflt).

Lemma ofield_rel_eq {A} (is_dflt : A -> bool) (dflt : A) (h : forall a, is_dflt a = true -> a = dflt)
  (a a' : A) : a = a' -> ofield_rel eq is_dflt dflt a a'.
Proof. intros <-. unfold ofield_rel. destruct (is_dflt a) eqn:e; [now apply h|reflexivity]. Qed.

Definition c_lofield {A} (k : string) (c : ljcodec A) (is_dflt : A -> bool) (dflt : A)
  (h : forall a, is_dflt a = true -> a = dflt) : lfcodec A :=
  c_fweaken (c_ofield k c is_dflt dflt) (ofield_rel_eq is_dflt dflt h).

(** Two disjoint sets of fields, merged in key order; [h] is checked by
    [eq_refl] and implies that the key lists are disjoint. *)
Definition fdec_pair {A1 A2} (d1 : list (string * json) -> option A1) (d2 : list (string * json) -> option A2)
  (kvs : list (string * json)) : option (A1 * A2) :=
  match d1 kvs with
  | Some a1 =>
    match d2 kvs with
    | Some a2 => Some (a1, a2)
    | None => None
    end
  | None => None
  end.

Section Pair.
  Context {B1 A1 B2 A2} {R1 : B1 -> A1 -> Prop} {R2 : B2 -> A2 -> Prop}
    (c1 : fcodec R1) (c2 : fcodec R2) (h : keys_sorted (merge_keys (fkeys c1) (fkeys c2)) = true).

  Let hdisj := merge_keys_disjoint _ _ (keys_sorted_spec _ h).

  Definition fenc_pair (b : B1 * B2) : list (string * json) :=
    merge_by fst (fenc c1 (fst b)) (fenc c2 (snd b)).

  Lemma fenc_pair_keys b : sublist (map fst (fenc_pair b)) (merge_keys (fkeys c1) (fkeys c2)).
  Proof.
    unfold fenc_pair. rewrite map_merge_by.
    pose proof (sublist_incl _ _ (fenc_keys c1 (fst b))) as hi1.
    pose proof (sublist_incl _ _ (fenc_keys c2 (snd b))) as hi2.
    apply sorted_incl_sublist; [| apply keys_sorted_spec, h|].
    - apply merge_keys_sorted; [apply fenc_sorted|apply fenc_sorted|].
      intros k hk1 hk2. exact (hdisj k (hi1 k hk1) (hi2 k hk2)).
    - intros k hk. apply (Permutation_in _ (merge_by_perm _ _ _)) in hk.
      apply (Permutation_in _ (Permutation_sym (merge_by_perm _ _ _))).
      apply in_app_or in hk as [hk|hk]; apply in_or_app; [left|right]; auto.
  Qed.

  Lemma assoc_fenc_pair_l b k : In k (fkeys c1) -> assoc k (fenc_pair b) = assoc k (fenc c1 (fst b)).
  Proof.
    intros hk. unfold fenc_pair.
    assert (~ In k (map fst (fenc c2 (snd b)))) as hn.
    { intros hk2. exact (hdisj k hk (sublist_incl _ _ (fenc_keys c2 (snd b)) k hk2)). }
    rewrite assoc_merge by tauto. rewrite (assoc_not_in k _ hn). now destruct (assoc k _).
  Qed.

  Lemma assoc_fenc_pair_r b k : In k (fkeys c2) -> assoc k (fenc_pair b) = assoc k (fenc c2 (snd b)).
  Proof.
    intros hk. unfold fenc_pair.
    assert (~ In k (map fst (fenc c1 (fst b)))) as hn.
    { intros hk1. exact (hdisj k (sublist_incl _ _ (fenc_keys c1 (fst b)) k hk1) hk). }
    rewrite assoc_merge by tauto. now rewrite (assoc_not_in k _ hn).
  Qed.

  Lemma in_merge_keys_l k : In k (fkeys c1) -> In k (merge_keys (fkeys c1) (fkeys c2)).
  Proof. intros hk. apply (Permutation_in _ (Permutation_sym (merge_by_perm _ _ _))). now apply in_or_app; left. Qed.

  Lemma in_merge_keys_r k : In k (fkeys c2) -> In k (merge_keys (fkeys c1) (fkeys c2)).
  Proof. intros hk. apply (Permutation_in _ (Permutation_sym (merge_by_perm _ _ _))). now apply in_or_app; right. Qed.

  Lemma c_fpair_ext b a kvs :
    prod_rel R1 R2 b a ->
    (forall k, In k (merge_keys (fkeys c1) (fkeys c2)) -> assoc k kvs = assoc k (fenc_pair b)) ->
    fdec_pair (fdec c1) (fdec c2) kvs = Some a.
  Proof.
    intros [h1 h2] hk. unfold fdec_pair.
    rewrite (fdec_ext c1 (fst b) (fst a) kvs h1).
    - rewrite (fdec_ext c2 (snd b) (snd a) kvs h2); [now destruct a|].
      intros k hk2. rewrite hk by now apply in_merge_keys_r. now apply assoc_fenc_pair_r.
    - intros k hk1. rewrite hk by now apply in_merge_keys_l. now apply assoc_fenc_pair_l.
  Qed.

  Definition c_fpair : fcodec (prod_rel R1 R2) :=
    mk_fcodec (merge_keys (fkeys c1) (fkeys c2)) fenc_pair (fdec_pair (fdec c1) (fdec c2)) h
      fenc_pair_keys c_fpair_ext.
End Pair.

Definition c_lfpair {A1 A2} (c1 : lfcodec A1) (c2 : lfcodec A2)
  (h : keys_sorted (merge_keys (fkeys c1) (fkeys c2)) = true) : lfcodec (A1 * A2) :=
  c_fweaken (c_fpair c1 c2 h) prod_rel_eq.

(** ** Objects *)

Definition jdec_object {A} (d : list (string * json) -> option A) (j : json) : option A :=
  match j with
  | JObj kvs => d kvs
  | _ => None
  end.

Definition c_object {B A} {R : B -> A -> Prop} (c : fcodec R) : jcodec R :=
  mk_jcodec (fun b => JObj (fenc c b)) (jdec_object (fdec c)) (fun b a hr => fenc_dec c b a hr).

(** What [c_object] accepts: any object that agrees with the printed one
    on the keys of the codec. *)
Lemma c_object_ext {B A} {R : B -> A -> Prop} (c : fcodec R) b a kvs :
  R b a -> (forall k, In k (fkeys c) -> assoc k kvs = assoc k (fenc c b)) ->
  jdec (c_object c) (JObj kvs) = Some a.
Proof. intros hr hk. exact (fdec_ext c b a kvs hr hk). Qed.

(** [{tag: payload}]: an object with exactly the key [tag].  Unlike
    [c_object (c_field tag c)], other keys are rejected, as lean4export's
    readers do for the top-level key set of a record. *)
Definition jdec_tagged {A} (tag : string) (d : json -> option A) (j : json) : option A :=
  match j with
  | JObj [(k, p)] => if String.eqb k tag then d p else None
  | _ => None
  end.

Lemma c_tagged_enc_dec {B A} {R : B -> A -> Prop} (tag : string) (c : jcodec R) b a :
  R b a -> jdec_tagged tag (jdec c) (JObj [(tag, jenc c b)]) = Some a.
Proof. intros hr. cbn. rewrite string_eqb_refl. exact (jenc_dec c _ _ hr). Qed.

Definition c_tagged {B A} {R : B -> A -> Prop} (tag : string) (c : jcodec R) : jcodec R :=
  mk_jcodec (fun b => JObj [(tag, jenc c b)]) (jdec_tagged tag (jdec c)) (c_tagged_enc_dec tag c).

(** ** Examples *)

Module Examples.
  Local Open Scope bs_scope.

  (** A binder [{"name":n,"relevance":"irrelevant"}], the relevance key
      printed only when it is not the default ["relevant"]. *)
  Definition c_relevance : ljcodec bool :=
    c_enum (fun b : bool => if b then "relevant" else "irrelevant")
      (fun s => if String.eqb s "relevant" then Some true
                else if String.eqb s "irrelevant" then Some false else None)
      ltac:(intros []; reflexivity).

  Definition c_binder : ljcodec (N * bool) :=
    c_object (c_lfpair (c_field "name" c_N) (c_lofield "relevance" c_relevance (fun b => b) true (fun b e => e))
      eq_refl).

  Example binder_keys : fkeys (c_lfpair (c_field "name" c_N)
    (c_lofield "relevance" c_relevance (fun b => b) true (fun b e => e)) eq_refl) = ["name"; "relevance"].
  Proof. reflexivity. Qed.

  Example binder_relevant : print_json (jenc c_binder (3%N, true)) "" = "{""name"":3}".
  Proof. vm_compute. reflexivity. Qed.

  Example binder_irrelevant :
    print_json (jenc c_binder (3%N, false)) "" = "{""name"":3,""relevance"":""irrelevant""}".
  Proof. vm_compute. reflexivity. Qed.

  (** Members in any order, unknown keys ignored, the first occurrence wins. *)
  Example binder_lenient :
    option_map (jdec c_binder)
      (option_map fst (parse_json "{""x"":[1],""relevance"":""irrelevant"",""name"":3,""name"":4}")) =
    Some (Some (3%N, false)).
  Proof. vm_compute. reflexivity. Qed.

  (** A key list out of order is refused by [eq_refl]. *)
  Example unsorted_keys : keys_sorted (merge_keys ["name"] ["name"]) = false.
  Proof. reflexivity. Qed.

  Example tagged_exact :
    (jdec (c_tagged "retro" c_N) (JObj [("retro", JNum 1)]),
     jdec (c_tagged "retro" c_N) (JObj [("retro", JNum 1); ("x", JNull)])) = (Some 1%N, None).
  Proof. reflexivity. Qed.
End Examples.

(** ** Alternatives and exact objects

    - [c_alt c1 c2 h] prints [inl b] with [c1] and [inr b] with [c2], and
      parses with [c1] first, then with [c2]; [h] says that [c1] refuses
      everything [c2] prints, so the alternatives are told apart by what
      they print (a string against an object, objects with other keys).
    - An alternative of field sets inside one object is not provided:
      under [c_object_exact], its key set would be the union of the
      alternatives, so an object with the keys of both would pass the
      key check.  Records with alternatives are [c_alt]s of exact objects
      (or dispatch on their keys, as the expression lines of
      [ExportJsonTerm]).
    - [c_object_exact c] is [c_object c] for the top level of a record
      line: an object with a key outside [fkeys c] or with a repeated key
      is refused, as lean4export's readers match the top-level key set of
      a record exactly.  Inside a record [c_object] stays lenient. *)

Definition sum_rel {B1 A1 B2 A2} (R1 : B1 -> A1 -> Prop) (R2 : B2 -> A2 -> Prop)
  (b : B1 + B2) (a : A1 + A2) : Prop :=
  match b, a with
  | inl b, inl a => R1 b a
  | inr b, inr a => R2 b a
  | _, _ => False
  end.

Lemma sum_rel_eq {A1 A2} (s s' : A1 + A2) : s = s' -> sum_rel eq eq s s'.
Proof. intros <-. destruct s; reflexivity. Qed.

Definition enc_alt {B1 B2 X} (e1 : B1 -> X) (e2 : B2 -> X) (b : B1 + B2) : X :=
  match b with
  | inl b => e1 b
  | inr b => e2 b
  end.

Definition dec_alt {X A1 A2} (d1 : X -> option A1) (d2 : X -> option A2) (x : X) : option (A1 + A2) :=
  match d1 x with
  | Some a => Some (inl a)
  | None => option_map inr (d2 x)
  end.

Lemma c_alt_enc_dec {B1 A1 B2 A2} {R1 : B1 -> A1 -> Prop} {R2 : B2 -> A2 -> Prop}
  (c1 : jcodec R1) (c2 : jcodec R2) (h : forall b, jdec c1 (jenc c2 b) = None) b a :
  sum_rel R1 R2 b a -> dec_alt (jdec c1) (jdec c2) (enc_alt (jenc c1) (jenc c2) b) = Some a.
Proof.
  destruct b as [b|b], a as [a|a]; cbn; try contradiction; intros hr; unfold dec_alt.
  - now rewrite (jenc_dec c1 _ _ hr).
  - now rewrite h, (jenc_dec c2 _ _ hr).
Qed.

Definition c_alt {B1 A1 B2 A2} {R1 : B1 -> A1 -> Prop} {R2 : B2 -> A2 -> Prop}
  (c1 : jcodec R1) (c2 : jcodec R2) (h : forall b, jdec c1 (jenc c2 b) = None) :
  jcodec (sum_rel R1 R2) :=
  mk_jcodec (enc_alt (jenc c1) (jenc c2)) (dec_alt (jdec c1) (jdec c2)) (c_alt_enc_dec c1 c2 h).

Definition c_lalt {A1 A2} (c1 : ljcodec A1) (c2 : ljcodec A2) (h : forall b, jdec c1 (jenc c2 b) = None) :
  ljcodec (A1 + A2) :=
  c_weaken (c_alt c1 c2 h) sum_rel_eq.

(** *** Exact objects *)

(** Every key of [kvs] is one of [ks]. *)
Definition keys_within (ks : list string) (kvs : list (string * json)) : bool :=
  forallb (fun kv => existsb (String.eqb (fst kv)) ks) kvs.

Lemma keys_within_spec ks kvs : keys_within ks kvs = true <-> incl (map fst kvs) ks.
Proof.
  unfold keys_within. rewrite forallb_forall. split.
  - intros hw k hk. apply in_map_iff in hk as ([k' v] & <- & hin).
    apply hw, existsb_exists in hin as (k'' & hk'' & e). apply string_eqb_spec in e. cbn in e. now subst.
  - intros hi [k v] hin. apply existsb_exists. exists k. split; [|apply string_eqb_refl].
    apply hi. now apply in_map_iff; exists (k, v).
Qed.

Fixpoint keys_nodup (ks : list string) : bool :=
  match ks with
  | [] => true
  | k :: ks => negb (existsb (String.eqb k) ks) && keys_nodup ks
  end.

Lemma keys_nodup_spec ks : keys_nodup ks = true <-> NoDup ks.
Proof.
  induction ks as [|k ks ih]; cbn; [split; constructor|].
  rewrite andb_true_iff, negb_true_iff, ih. split.
  - intros [hn hd]. constructor; [|exact hd]. intros hin.
    assert (existsb (String.eqb k) ks = true) as e by (apply existsb_exists; exists k; split; [exact hin|apply string_eqb_refl]).
    congruence.
  - intros hd. inversion hd as [|? ? hn hd']; subst. split; [|exact hd'].
    destruct (existsb (String.eqb k) ks) eqn:e; [|reflexivity].
    apply existsb_exists in e as (k' & hk' & e). apply string_eqb_spec in e. subst. contradiction.
Qed.

Lemma keys_nodup_fenc {B A} {R : B -> A -> Prop} (c : fcodec R) b : keys_nodup (map fst (fenc c b)) = true.
Proof.
  apply keys_nodup_spec. pose proof (fenc_sorted c b) as hs.
  induction hs as [|k l _ ih hf]; constructor; [|exact ih].
  intros hin. rewrite Forall_forall in hf. exact (key_lt_irrefl _ (hf k hin)).
Qed.

Lemma keys_within_fenc {B A} {R : B -> A -> Prop} (c : fcodec R) b : keys_within (fkeys c) (fenc c b) = true.
Proof. apply keys_within_spec, sublist_incl, fenc_keys. Qed.

Definition jdec_object_exact {A} (ks : list string) (d : list (string * json) -> option A) (j : json) :
  option A :=
  match j with
  | JObj kvs => if keys_within ks kvs && keys_nodup (map fst kvs) then d kvs else None
  | _ => None
  end.

Lemma c_object_exact_enc_dec {B A} {R : B -> A -> Prop} (c : fcodec R) b a :
  R b a -> jdec_object_exact (fkeys c) (fdec c) (JObj (fenc c b)) = Some a.
Proof. intros hr. cbn. rewrite keys_within_fenc, keys_nodup_fenc. exact (fenc_dec c b a hr). Qed.

Definition c_object_exact {B A} {R : B -> A -> Prop} (c : fcodec R) : jcodec R :=
  mk_jcodec (fun b => JObj (fenc c b)) (jdec_object_exact (fkeys c) (fdec c)) (c_object_exact_enc_dec c).

(** What [c_object_exact] accepts: an object with distinct keys among
    [fkeys c] that agrees with the printed one on them. *)
Lemma c_object_exact_ext {B A} {R : B -> A -> Prop} (c : fcodec R) b a kvs :
  R b a -> incl (map fst kvs) (fkeys c) -> NoDup (map fst kvs) ->
  (forall k, In k (fkeys c) -> assoc k kvs = assoc k (fenc c b)) ->
  jdec (c_object_exact c) (JObj kvs) = Some a.
Proof.
  intros hr hi hn hk. cbn. apply keys_within_spec in hi. apply keys_nodup_spec in hn.
  rewrite hi, hn. exact (fdec_ext c b a kvs hr hk).
Qed.

(** What it refuses: a key outside [fkeys c], or a repeated key. *)
Lemma c_object_exact_foreign {B A} {R : B -> A -> Prop} (c : fcodec R) kvs k :
  In k (map fst kvs) -> ~ In k (fkeys c) -> jdec (c_object_exact c) (JObj kvs) = None.
Proof.
  intros hin hout. cbn. destruct (keys_within (fkeys c) kvs) eqn:e; [|reflexivity].
  apply keys_within_spec in e. exfalso. exact (hout (e k hin)).
Qed.

Lemma c_object_exact_dup {B A} {R : B -> A -> Prop} (c : fcodec R) kvs :
  ~ NoDup (map fst kvs) -> jdec (c_object_exact c) (JObj kvs) = None.
Proof.
  intros hn. cbn. destruct (keys_nodup (map fst kvs)) eqn:e.
  - exfalso. now apply hn, keys_nodup_spec.
  - now rewrite andb_false_r.
Qed.
