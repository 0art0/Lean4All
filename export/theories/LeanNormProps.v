(* Distributed under the terms of the MIT license. *)
(** * Lean exports: properties of the normal form of the round trip

    The properties of [LeanNorm] that make
    [norm_lean] a genuine normal form, so that the comparison of a Lean
    file with the read-back of its checked translation does not trust
    [resolve] on the normal form.

    - [resolve_lfile_of_gen]: [resolve] reads [lfile_of xs] back to
      [xs], for every list of declarations that satisfies the checks of
      [resolve] ([resolvable]: no two reserved names render alike, no
      duplicate universe parameters, recursors and quotient primitives
      named as [resolve] requires, decimal [natVal] literals, a
      constant without a body is not a theorem).  The proof follows the
      serialiser: every table of [lfile_of] maps the key of a record to
      an id that [resolve] reads as the value of the record (the keys
      are injective, [name_rec_key_inj], [level_rec_key_inj],
      [expr_rec_key_res]).
    - [canon_x_idem]: the normal form
      is a fixpoint of [canon_x].  The sub-normalisers are idempotent:
      [norm_xlev_idem] (an evaluated level is sorted, without duplicates
      or [Set], and reads back to itself), [canon_name_idem],
      [contract_idem], [nat_chain_fixed], [sort_by_idem] (on distinct
      keys: the merge sort is not stable), [order_rules_idem] (on
      distinct constructors), [rename_idem]; the fixpoints of
      [canon_expr] are [cfix], those of [canon_term] [tfix].
    - [resolve_lfile_of]: the normal form of what [resolve] reads
      satisfies the checks of [resolve] ([canon_x_resolvable]; the
      quotient primitives keep the names and arities that [resolve]
      checked, [resolve_quot_ok]), so [resolve] reads [lfile_of] of it
      back.
    - [norm_lean_idem]: for a file with a normal form ([norm_lean f] is
      not the sentinel [no_normal_form]), [norm_lean] is idempotent, and
      [norm_lean_resolve]: [norm_lean f] is [lfile_of xs] for a fixpoint
      [xs] of [canon_x] that [resolve] reads back from it.  The sentinel
      itself is not a fixpoint ([norm_lean_no_normal_form]): its normal
      form is the empty file, which prints differently.
    - [lfile_of_inj], [print_lfile_of_inj]: the serialiser, and its
      printing, are injective on [resolvable] lists (from
      [resolve_lfile_of_gen]). *)
From Stdlib Require Import List NArith Bool Lia MSetPositive FMapPositive Permutation Sorting.
From MetaRocq.Utils Require Import utils bytestring ByteCompare.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec ExportMeta LeanAst LeanFormat LeanQuotient
  LeanTranslate LeanNorm.
Import ListNotations.
Local Open Scope bs_scope.

Set Default Goal Selector "!".

(** ** The keys of the serialiser are injective *)

Lemma str_app_nil (a : string) : a ++ String.EmptyString = a.
Proof. induction a as [|x a ih]; cbn; [reflexivity|]. now rewrite ih. Qed.

Lemma string_of_N_app n r : string_of_N n ++ r = print_N n r.
Proof. unfold string_of_N, print_N. now rewrite <- print_uint_app. Qed.

Lemma string_of_N_inj a b r1 r2 :
  no_digit_head r1 -> no_digit_head r2 -> string_of_N a ++ r1 = string_of_N b ++ r2 -> a = b /\ r1 = r2.
Proof.
  intros h1 h2 e. rewrite !string_of_N_app in e.
  pose proof (parse_number_print_N a r1 h1) as p. rewrite e, parse_number_print_N in p by exact h2.
  injection p as -> ->. split; reflexivity.
Qed.

Lemma string_of_N_inj' a b : string_of_N a = string_of_N b -> a = b.
Proof.
  intros e. apply (string_of_N_inj a b "" ""); [exact I|exact I|]. now rewrite !str_app_nil.
Qed.

Lemma string_of_N_nonempty a r : string_of_N a ++ r <> String.EmptyString.
Proof. rewrite string_of_N_app. destruct (print_N_head a r) as (b & s & d & -> & _). discriminate. Qed.

Definition ids_tail (l : list N) : string :=
  match l with [] => "" | _ => "," ++ ids_key l end.

Lemma ids_key_cons x l : ids_key (x :: l) = string_of_N x ++ ids_tail l.
Proof. destruct l; cbn [ids_key ids_tail map String.concat]; [now rewrite str_app_nil|reflexivity]. Qed.

Lemma ids_key_inj l l' : ids_key l = ids_key l' -> l = l'.
Proof.
  induction l as [|x l ih] in l' |- *; destruct l' as [|y l']; intros e; [reflexivity| | |].
  - rewrite ids_key_cons in e. symmetry in e. now apply string_of_N_nonempty in e.
  - rewrite ids_key_cons in e. now apply string_of_N_nonempty in e.
  - rewrite !ids_key_cons in e. apply string_of_N_inj in e as [-> e];
      [|destruct l; cbn; first [exact I|reflexivity]|destruct l'; cbn; first [exact I|reflexivity]].
    f_equal. destruct l as [|z l], l' as [|z' l']; [reflexivity|discriminate|discriminate|].
    apply ih. unfold ids_tail in e. cbn [String.append] in e. now injection e.
Qed.

Local Ltac key_split e :=
  first [apply string_of_N_inj in e as [? e]; [|cbn; first [exact I|reflexivity]|cbn; first [exact I|reflexivity]]
        |apply string_of_N_inj' in e].

Lemma name_rec_key_inj r r' : name_rec_key r = name_rec_key r' -> r = r'.
Proof.
  destruct r as [p s|p i], r' as [p' s'|p' i']; cbn; intros e; try discriminate; injection e as e;
    key_split e; subst; cbn in e; try injection e as e; try key_split e; subst; reflexivity.
Qed.

Lemma level_rec_key_inj r r' : level_rec_key r = level_rec_key r' -> r = r'.
Proof.
  destruct r, r'; cbn; intros e; try discriminate; injection e as e; key_split e; subst;
    try reflexivity; cbn in e; injection e as e; key_split e; subst; reflexivity.
Qed.

(** The key of an expression record determines its reading (binder
    infos, [nondep] and the data of [mdata] are not read). *)
Lemma expr_rec_key_res st r r' : expr_rec_key r = expr_rec_key r' -> r_expr_rec st r = r_expr_rec st r'.
Proof.
  destruct r, r'; cbn [expr_rec_key]; intros hk; try discriminate hk; cbn [String.append] in hk;
    injection hk as hk; try (apply ids_key_inj in hk; injection hk as e1 e2 e3 e4; subst; reflexivity);
    try (apply ids_key_inj in hk; injection hk as e1 e2 e3; subst; reflexivity);
    try (apply ids_key_inj in hk; injection hk as e1 e2; subst; reflexivity);
    try (subst; reflexivity).
  all: try (apply string_of_N_inj' in hk; now subst).
  key_split hk. cbn in hk. injection hk as hk. apply ids_key_inj in hk. now subst.
Qed.

(** ** What [resolve] reads from the lines of the serialiser *)

Local Open Scope ires_scope.

Lemma succ_pos_inj n m : N.succ_pos n = N.succ_pos m -> n = m.
Proof. intros e. apply (f_equal Npos) in e. rewrite !N.succ_pos_spec in e. lia. Qed.

Lemma tkey_eq k k' : KernameMap.E.eq (tkey k) (tkey k') -> k = k'.
Proof. intros e. apply Kername.compare_eq in e. now injection e. Qed.

(** The tables of [st] extend those of [st]. *)
Definition rs_le (st st' : rstate) : Prop :=
  (forall p n, ParseTable.find p (rs_names st) = Some n -> ParseTable.find p (rs_names st') = Some n) /\
  (forall p l, ParseTable.find p (rs_levels st) = Some l -> ParseTable.find p (rs_levels st') = Some l) /\
  (forall p e, ParseTable.find p (rs_exprs st) = Some e -> ParseTable.find p (rs_exprs st') = Some e).

Lemma rs_le_refl st : rs_le st st.
Proof. split; [|split]; auto. Qed.

Lemma rs_le_trans st1 st2 st3 : rs_le st1 st2 -> rs_le st2 st3 -> rs_le st1 st3.
Proof. intros (a1 & b1 & c1) (a2 & b2 & c2). split; [|split]; auto. Qed.

Lemma r_name_mono st st' i n : rs_le st st' -> r_name st i = IOk n -> r_name st' i = IOk n.
Proof.
  intros (h & _ & _). unfold r_name. destruct (ParseTable.find _ (rs_names st)) eqn:e; [|discriminate].
  now rewrite (h _ _ e).
Qed.

Lemma r_level_mono st st' i l : rs_le st st' -> r_level st i = IOk l -> r_level st' i = IOk l.
Proof.
  intros (_ & h & _). unfold r_level. destruct (ParseTable.find _ (rs_levels st)) eqn:e; [|discriminate].
  now rewrite (h _ _ e).
Qed.

Lemma r_expr_mono st st' i x : rs_le st st' -> r_expr st i = IOk x -> r_expr st' i = IOk x.
Proof.
  intros (_ & _ & h). unfold r_expr. destruct (ParseTable.find _ (rs_exprs st)) eqn:e; [|discriminate].
  now rewrite (h _ _ e).
Qed.

Lemma imap_mono {A B} (f g : A -> ires B) l v :
  (forall x y, f x = IOk y -> g x = IOk y) -> imap f l = IOk v -> imap g l = IOk v.
Proof.
  intros h. induction l as [|x l ih] in v |- *; cbn; [easy|].
  destruct (f x) as [y| |] eqn:e; cbn; try discriminate. rewrite (h _ _ e). cbn.
  destruct (imap f l) as [ys| |]; cbn; try discriminate. now rewrite (ih _ eq_refl).
Qed.

Lemma r_name_rec_mono st st' r n : rs_le st st' -> r_name_rec st r = IOk n -> r_name_rec st' r = IOk n.
Proof.
  intros h. destruct r; cbn; (destruct (r_name st _) eqn:e; cbn; try discriminate);
    now rewrite (r_name_mono _ _ _ _ h e).
Qed.

Lemma r_level_rec_mono st st' r l : rs_le st st' -> r_level_rec st r = IOk l -> r_level_rec st' r = IOk l.
Proof.
  intros h. destruct r; cbn;
    repeat match goal with
    | |- ibind (r_level st ?i) _ = _ -> _ =>
      destruct (r_level st i) eqn:?; cbn; try discriminate; erewrite (r_level_mono st st'); eauto; cbn
    | |- ibind (r_name st ?i) _ = _ -> _ =>
      destruct (r_name st i) eqn:?; cbn; try discriminate; erewrite (r_name_mono st st'); eauto; cbn
    end; auto.
Qed.

Lemma r_expr_rec_mono st st' r x : rs_le st st' -> r_expr_rec st r = IOk x -> r_expr_rec st' r = IOk x.
Proof.
  intros h. destruct r; cbn;
    repeat match goal with
    | |- ibind (r_level st ?i) _ = _ -> _ =>
      destruct (r_level st i) eqn:?; cbn; try discriminate; erewrite (r_level_mono st st'); eauto; cbn
    | |- ibind (r_name st ?i) _ = _ -> _ =>
      destruct (r_name st i) eqn:?; cbn; try discriminate; erewrite (r_name_mono st st'); eauto; cbn
    | |- ibind (r_expr st ?i) _ = _ -> _ =>
      destruct (r_expr st i) eqn:?; cbn; try discriminate; erewrite (r_expr_mono st st'); eauto; cbn
    | |- ibind (imap (r_level st) ?l) _ = _ -> _ =>
      destruct (imap (r_level st) l) eqn:?; cbn; try discriminate;
      erewrite (imap_mono (r_level st) (r_level st')); [|intros; eapply r_level_mono; eauto|eauto]; cbn
    end; auto.
  apply r_expr_mono. exact h.
Qed.

(** The tables of the serialiser [s] agree with those of [resolve]
    after reading its lines: a key maps to an id that holds the reading
    of a record with that key; ids from [t_next] on are free; the ids
    [0] of names and levels are the anonymous name and zero. *)
Record rel (s : ser) (st : rstate) : Prop := {
  rel_n0 : ParseTable.find (N.succ_pos 0) (rs_names st) = Some [];
  rel_l0 : ParseTable.find (N.succ_pos 0) (rs_levels st) = Some LvZero;
  rel_nnext : (1 <= t_next (s_names s))%N;
  rel_lnext : (1 <= t_next (s_levels s))%N;
  rel_nfree : forall i, (t_next (s_names s) <= i)%N -> ParseTable.find (N.succ_pos i) (rs_names st) = None;
  rel_lfree : forall i, (t_next (s_levels s) <= i)%N -> ParseTable.find (N.succ_pos i) (rs_levels st) = None;
  rel_efree : forall i, (t_next (s_exprs s) <= i)%N -> ParseTable.find (N.succ_pos i) (rs_exprs st) = None;
  rel_nmap : forall k i, KernameMap.find (tkey k) (t_map (s_names s)) = Some i ->
    exists r n, k = name_rec_key r /\ ParseTable.find (N.succ_pos i) (rs_names st) = Some n /\
      r_name_rec st r = IOk n;
  rel_lmap : forall k i, KernameMap.find (tkey k) (t_map (s_levels s)) = Some i ->
    exists r l, k = level_rec_key r /\ ParseTable.find (N.succ_pos i) (rs_levels st) = Some l /\
      r_level_rec st r = IOk l;
  rel_emap : forall k i, KernameMap.find (tkey k) (t_map (s_exprs s)) = Some i ->
    exists r x, k = expr_rec_key r /\ ParseTable.find (N.succ_pos i) (rs_exprs st) = Some x /\
      r_expr_rec st r = IOk x }.

(** [s'] extends [s] by lines that [resolve] reads from [st] to [st'];
    only the tables change. *)
Definition ext (s : ser) (st : rstate) (s' : ser) (st' : rstate) : Prop :=
  exists added, s_lines s' = (added ++ s_lines s)%list /\ r_lines st (List.rev added) = IOk st' /\
    rel s' st' /\ rs_le st st' /\ rs_reserved st' = rs_reserved st /\ rs_decls st' = rs_decls st.

Lemma r_lines_app st l1 l2 :
  r_lines st (l1 ++ l2)%list = (ilet st := r_lines st l1 in r_lines st l2).
Proof.
  induction l1 as [|l l1 ih] in st |- *; cbn; [reflexivity|].
  destruct (r_line st l); cbn; [apply ih|reflexivity|reflexivity].
Qed.

Lemma ext_refl s st : rel s st -> ext s st s st.
Proof.
  intros h. exists []. split; [reflexivity|]. split; [reflexivity|]. split; [exact h|].
  split; [apply rs_le_refl|]. split; reflexivity.
Qed.

Lemma ext_trans s1 st1 s2 st2 s3 st3 : ext s1 st1 s2 st2 -> ext s2 st2 s3 st3 -> ext s1 st1 s3 st3.
Proof.
  intros (a1 & l1 & r1 & _ & le1 & res1 & d1) (a2 & l2 & r2 & h3 & le2 & res2 & d2).
  exists (a2 ++ a1)%list. split; [rewrite l2, l1; apply app_assoc|].
  split; [rewrite rev_app_distr, r_lines_app, r1; exact r2|].
  split; [exact h3|]. split; [eapply rs_le_trans; eauto|]. split; congruence.
Qed.

Lemma ext_rel s st s' st' : ext s st s' st' -> rel s' st'.
Proof. intros (_ & _ & _ & h & _). exact h. Qed.

Lemma ext_le s st s' st' : ext s st s' st' -> rs_le st st'.
Proof. intros (_ & _ & _ & _ & h & _). exact h. Qed.

(** Adding a value at a free id. *)
Lemma find_add_free {A} (m : ParseTable.t A) i v p x :
  ParseTable.find (N.succ_pos i) m = None -> ParseTable.find p m = Some x ->
  ParseTable.find p (ParseTable.add (N.succ_pos i) v m) = Some x.
Proof.
  intros hf hp. rewrite ParseTable.gso; [exact hp|]. intros ->. congruence.
Qed.

Lemma find_add_ge {A} (m : ParseTable.t A) (next : N) v j :
  (forall i, (next <= i)%N -> ParseTable.find (N.succ_pos i) m = None) -> (N.succ next <= j)%N ->
  ParseTable.find (N.succ_pos j) (ParseTable.add (N.succ_pos next) v m) = None.
Proof.
  intros h hj. rewrite ParseTable.gso; [apply h; lia|]. intros e. apply succ_pos_inj in e. lia.
Qed.

Local Ltac rel_keep h :=
  first [exact (rel_n0 _ _ h)|exact (rel_l0 _ _ h)|exact (rel_nnext _ _ h)|exact (rel_lnext _ _ h)
        |exact (rel_nfree _ _ h)|exact (rel_lfree _ _ h)|exact (rel_efree _ _ h)].

Local Ltac rel_map_mono h le field mono :=
  let k := fresh "k" in let j := fresh "j" in let hk := fresh "hk" in
  intros k j hk; destruct (field _ _ h _ _ hk) as (r0 & v0 & ? & ? & ?);
  exists r0, v0; split; [assumption|]; split; [assumption|]; eapply mono; [exact le|assumption].

Lemma intern_expr_spec s st r x : rel s st -> r_expr_rec st r = IOk x ->
  exists st', ext s st (fst (intern_expr s r)) st' /\ r_expr st' (snd (intern_expr s r)) = IOk x.
Proof.
  intros h hr. unfold intern_expr, intern.
  destruct (KernameMap.find (tkey (expr_rec_key r)) (t_map (s_exprs s))) as [i|] eqn:hf; cbn [fst snd].
  - exists st. split; [now apply ext_refl|].
    destruct (rel_emap _ _ h _ _ hf) as (r' & x' & hk & hx & hr').
    rewrite (expr_rec_key_res st r r' hk), hr' in hr. injection hr as <-. unfold r_expr. now rewrite hx.
  - pose proof (rel_efree _ _ h (t_next (s_exprs s)) (N.le_refl _)) as free.
    assert (le : rs_le st {| rs_names := rs_names st; rs_levels := rs_levels st;
      rs_exprs := ParseTable.add (N.succ_pos (t_next (s_exprs s))) x (rs_exprs st);
      rs_reserved := rs_reserved st; rs_decls := rs_decls st |}).
    { split; [|split]; cbn; auto. intros p e he. now apply find_add_free. }
    match type of le with rs_le _ ?st' => exists st' end.
    split; [|unfold r_expr; cbn; now rewrite ParseTable.gss].
    exists [LExpr (t_next (s_exprs s)) r]. split; [reflexivity|].
    split; [cbn [List.rev List.app r_lines r_line]; rewrite hr; reflexivity|].
    split; [|split; [exact le|split; reflexivity]].
    constructor; cbn [s_names s_levels s_exprs t_next t_map rs_names rs_levels rs_exprs]; try rel_keep h.
    + intros j hj. apply find_add_ge; [exact (rel_efree _ _ h)|exact hj].
    + rel_map_mono h le rel_nmap r_name_rec_mono.
    + rel_map_mono h le rel_lmap r_level_rec_mono.
    + intros k j hk. rewrite KernameMapFact.F.add_o in hk.
      destruct (KernameMap.E.eq_dec _ _) as [e|e].
      * injection hk as <-. apply tkey_eq in e. subst k. exists r, x.
        split; [reflexivity|]. split; [apply ParseTable.gss|]. eapply r_expr_rec_mono; eauto.
      * destruct (rel_emap _ _ h _ _ hk) as (r0 & x0 & ? & ? & ?). exists r0, x0.
        split; [assumption|]. split; [now apply find_add_free|]. eapply r_expr_rec_mono; eauto.
Qed.

Lemma intern_name_spec s st r x : rel s st -> r_name_rec st r = IOk x ->
  exists st', ext s st (fst (intern_name s r)) st' /\ r_name st' (snd (intern_name s r)) = IOk x.
Proof.
  intros h hr. unfold intern_name, intern.
  destruct (KernameMap.find (tkey (name_rec_key r)) (t_map (s_names s))) as [i|] eqn:hf; cbn [fst snd].
  - exists st. split; [now apply ext_refl|].
    destruct (rel_nmap _ _ h _ _ hf) as (r' & x' & hk & hx & hr').
    apply name_rec_key_inj in hk. subst r'. rewrite hr' in hr. injection hr as <-.
    unfold r_name. now rewrite hx.
  - pose proof (rel_nfree _ _ h (t_next (s_names s)) (N.le_refl _)) as free.
    assert (le : rs_le st {| rs_names := ParseTable.add (N.succ_pos (t_next (s_names s))) x (rs_names st);
      rs_levels := rs_levels st; rs_exprs := rs_exprs st;
      rs_reserved := rs_reserved st; rs_decls := rs_decls st |}).
    { split; [|split]; cbn; auto. intros p e he. now apply find_add_free. }
    match type of le with rs_le _ ?st' => exists st' end.
    split; [|unfold r_name; cbn; now rewrite ParseTable.gss].
    exists [LName (t_next (s_names s)) r]. split; [reflexivity|].
    split; [cbn [List.rev List.app r_lines r_line]; rewrite hr; reflexivity|].
    split; [|split; [exact le|split; reflexivity]].
    pose proof (rel_nnext _ _ h).
    constructor; cbn [s_names s_levels s_exprs t_next t_map rs_names rs_levels rs_exprs]; try rel_keep h.
    + rewrite ParseTable.gso; [exact (rel_n0 _ _ h)|]. intros e. apply succ_pos_inj in e. lia.
    + lia.
    + intros j hj. apply find_add_ge; [exact (rel_nfree _ _ h)|exact hj].
    + intros k j hk. rewrite KernameMapFact.F.add_o in hk.
      destruct (KernameMap.E.eq_dec _ _) as [e|e].
      * injection hk as <-. apply tkey_eq in e. subst k. exists r, x.
        split; [reflexivity|]. split; [apply ParseTable.gss|]. eapply r_name_rec_mono; eauto.
      * destruct (rel_nmap _ _ h _ _ hk) as (r0 & x0 & ? & ? & ?). exists r0, x0.
        split; [assumption|]. split; [now apply find_add_free|]. eapply r_name_rec_mono; eauto.
    + rel_map_mono h le rel_lmap r_level_rec_mono.
    + rel_map_mono h le rel_emap r_expr_rec_mono.
Qed.

Lemma intern_level_spec s st r x : rel s st -> r_level_rec st r = IOk x ->
  exists st', ext s st (fst (intern_level s r)) st' /\ r_level st' (snd (intern_level s r)) = IOk x.
Proof.
  intros h hr. unfold intern_level, intern.
  destruct (KernameMap.find (tkey (level_rec_key r)) (t_map (s_levels s))) as [i|] eqn:hf; cbn [fst snd].
  - exists st. split; [now apply ext_refl|].
    destruct (rel_lmap _ _ h _ _ hf) as (r' & x' & hk & hx & hr').
    apply level_rec_key_inj in hk. subst r'. rewrite hr' in hr. injection hr as <-.
    unfold r_level. now rewrite hx.
  - pose proof (rel_lfree _ _ h (t_next (s_levels s)) (N.le_refl _)) as free.
    assert (le : rs_le st {| rs_names := rs_names st;
      rs_levels := ParseTable.add (N.succ_pos (t_next (s_levels s))) x (rs_levels st); rs_exprs := rs_exprs st;
      rs_reserved := rs_reserved st; rs_decls := rs_decls st |}).
    { split; [|split]; cbn; auto. intros p e he. now apply find_add_free. }
    match type of le with rs_le _ ?st' => exists st' end.
    split; [|unfold r_level; cbn; now rewrite ParseTable.gss].
    exists [LLevel (t_next (s_levels s)) r]. split; [reflexivity|].
    split; [cbn [List.rev List.app r_lines r_line]; rewrite hr; reflexivity|].
    split; [|split; [exact le|split; reflexivity]].
    pose proof (rel_lnext _ _ h).
    constructor; cbn [s_names s_levels s_exprs t_next t_map rs_names rs_levels rs_exprs]; try rel_keep h.
    + rewrite ParseTable.gso; [exact (rel_l0 _ _ h)|]. intros e. apply succ_pos_inj in e. lia.
    + lia.
    + intros j hj. apply find_add_ge; [exact (rel_lfree _ _ h)|exact hj].
    + rel_map_mono h le rel_nmap r_name_rec_mono.
    + intros k j hk. rewrite KernameMapFact.F.add_o in hk.
      destruct (KernameMap.E.eq_dec _ _) as [e|e].
      * injection hk as <-. apply tkey_eq in e. subst k. exists r, x.
        split; [reflexivity|]. split; [apply ParseTable.gss|]. eapply r_level_rec_mono; eauto.
      * destruct (rel_lmap _ _ h _ _ hk) as (r0 & x0 & ? & ? & ?). exists r0, x0.
        split; [assumption|]. split; [now apply find_add_free|]. eapply r_level_rec_mono; eauto.
    + rel_map_mono h le rel_emap r_expr_rec_mono.
Qed.

(** ** The emitters *)

Local Ltac ext_chain :=
  repeat match goal with
  | h1 : ext ?a ?b ?c ?d, h2 : ext ?c ?d ?e ?f |- _ =>
    let h := fresh "hx" in pose proof (ext_trans _ _ _ _ _ _ h1 h2) as h; clear h1 h2
  end.

Lemma emit_name_fold n : forall p st n0, rel (fst p) st -> r_name st (snd p) = IOk n0 ->
  let r := fold_left (fun '(s, pre) c => intern_name s (match c with NStr x => LNStr pre x | NNum i => LNNum pre i end))
    n p in
  exists st', ext (fst p) st (fst r) st' /\ r_name st' (snd r) = IOk (n0 ++ n)%list.
Proof.
  induction n as [|c n ih]; intros [s pre] st n0 h hp; cbn [fold_left fst snd] in *.
  - exists st. rewrite app_nil_r. split; [now apply ext_refl|exact hp].
  - set (rc := match c with NStr x => LNStr pre x | NNum i => LNNum pre i end).
    assert (hrc : r_name_rec st rc = IOk (n0 ++ [c])%list).
    { subst rc. destruct c; cbn; rewrite hp; reflexivity. }
    destruct (intern_name_spec s st rc _ h hrc) as (st1 & e1 & h1).
    destruct (intern_name s rc) as [s1 i1] eqn:hi. cbn [fst snd] in e1, h1.
    destruct (ih (s1, i1) st1 _ (ext_rel _ _ _ _ e1) h1) as (st2 & e2 & h2).
    exists st2. split; [eapply ext_trans; eauto|]. rewrite <- app_assoc in h2. exact h2.
Qed.

Lemma emit_name_spec s st n : rel s st ->
  exists st', ext s st (fst (emit_name s n)) st' /\ r_name st' (snd (emit_name s n)) = IOk n.
Proof.
  intros h. unfold emit_name. apply (emit_name_fold n (s, 0%N) st []); [exact h|].
  unfold r_name. cbn [snd]. now rewrite (rel_n0 _ _ h).
Qed.

(** A list emitted with [f], each element read back by [R]. *)
Lemma emit_list_spec {A} (f : ser -> A -> ser * N) (R : rstate -> N -> A -> Prop) s st l :
  (forall st st' i x, rs_le st st' -> R st i x -> R st' i x) ->
  (forall s st x, rel s st -> exists st', ext s st (fst (f s x)) st' /\ R st' (snd (f s x)) x) ->
  rel s st -> exists st', ext s st (fst (emit_list f s l)) st' /\ Forall2 (R st') (snd (emit_list f s l)) l.
Proof.
  intros mono hf. induction l as [|x l ih] in s, st |- *; intros h; cbn [emit_list].
  - exists st. split; [now apply ext_refl|constructor].
  - destruct (hf s st x h) as (st1 & e1 & h1). destruct (f s x) as [s1 i] eqn:hfx. cbn [fst snd] in e1, h1.
    destruct (ih s1 st1 (ext_rel _ _ _ _ e1)) as (st2 & e2 & h2).
    destruct (emit_list f s1 l) as [s2 ids]. cbn [fst snd] in *.
    exists st2. split; [eapply ext_trans; eauto|]. constructor; [|exact h2].
    eapply mono; [eapply ext_le; exact e2|exact h1].
Qed.

Lemma emit_values_spec {A B} (f : ser -> A -> ser * B) (R : rstate -> B -> A -> Prop) s st l :
  (forall st st' i x, rs_le st st' -> R st i x -> R st' i x) ->
  (forall s st x, rel s st -> exists st', ext s st (fst (f s x)) st' /\ R st' (snd (f s x)) x) ->
  rel s st -> exists st', ext s st (fst (emit_values f s l)) st' /\ Forall2 (R st') (snd (emit_values f s l)) l.
Proof.
  intros mono hf. induction l as [|x l ih] in s, st |- *; intros h; cbn [emit_values].
  - exists st. split; [now apply ext_refl|constructor].
  - destruct (hf s st x h) as (st1 & e1 & h1). destruct (f s x) as [s1 i] eqn:hfx. cbn [fst snd] in e1, h1.
    destruct (ih s1 st1 (ext_rel _ _ _ _ e1)) as (st2 & e2 & h2).
    destruct (emit_values f s1 l) as [s2 ids]. cbn [fst snd] in *.
    exists st2. split; [eapply ext_trans; eauto|]. constructor; [|exact h2].
    eapply mono; [eapply ext_le; exact e2|exact h1].
Qed.

Lemma imap_Forall2 {A B} (f : A -> ires B) l v : Forall2 (fun i x => f i = IOk x) l v -> imap f l = IOk v.
Proof. induction 1 as [|i x l v hx _ ih]; cbn; [reflexivity|]. now rewrite hx, ih. Qed.

Lemma emit_names_spec s st l : rel s st ->
  exists st', ext s st (fst (emit_list emit_name s l)) st' /\ imap (r_name st') (snd (emit_list emit_name s l)) = IOk l.
Proof.
  intros h. destruct (emit_list_spec emit_name (fun st i n => r_name st i = IOk n) s st l) as (st' & e & hl).
  - intros. eapply r_name_mono; eauto.
  - intros. now apply emit_name_spec.
  - exact h.
  - exists st'. split; [exact e|]. now apply imap_Forall2.
Qed.

Lemma emit_level_spec s st l : rel s st ->
  exists st', ext s st (fst (emit_level s l)) st' /\ r_level st' (snd (emit_level s l)) = IOk l.
Proof.
  induction l as [|a ih|a iha b ihb|a iha b ihb|n] in s, st |- *; intros h; cbn [emit_level].
  - exists st. split; [now apply ext_refl|]. cbn [fst snd]. unfold r_level. now rewrite (rel_l0 _ _ h).
  - destruct (ih s st h) as (st1 & e1 & h1). destruct (emit_level s a) as [s1 i]. cbn [fst snd] in *.
    destruct (intern_level_spec s1 st1 (LLSucc i) (LvSucc a) (ext_rel _ _ _ _ e1)) as (st2 & e2 & h2);
      [cbn; now rewrite h1|].
    exists st2. split; [eapply ext_trans; eauto|exact h2].
  - destruct (iha s st h) as (st1 & e1 & h1). destruct (emit_level s a) as [s1 i]. cbn [fst snd] in *.
    destruct (ihb s1 st1 (ext_rel _ _ _ _ e1)) as (st2 & e2 & h2). destruct (emit_level s1 b) as [s2 j].
    cbn [fst snd] in *.
    destruct (intern_level_spec s2 st2 (LLMax i j) (LvMax a b) (ext_rel _ _ _ _ e2)) as (st3 & e3 & h3);
      [cbn; rewrite (r_level_mono st1 st2 i a (ext_le _ _ _ _ e2) h1), h2; reflexivity|].
    exists st3. split; [eapply ext_trans; [eapply ext_trans|]; eauto|exact h3].
  - destruct (iha s st h) as (st1 & e1 & h1). destruct (emit_level s a) as [s1 i]. cbn [fst snd] in *.
    destruct (ihb s1 st1 (ext_rel _ _ _ _ e1)) as (st2 & e2 & h2). destruct (emit_level s1 b) as [s2 j].
    cbn [fst snd] in *.
    destruct (intern_level_spec s2 st2 (LLIMax i j) (LvIMax a b) (ext_rel _ _ _ _ e2)) as (st3 & e3 & h3);
      [cbn; rewrite (r_level_mono st1 st2 i a (ext_le _ _ _ _ e2) h1), h2; reflexivity|].
    exists st3. split; [eapply ext_trans; [eapply ext_trans|]; eauto|exact h3].
  - destruct (emit_name_spec s st n h) as (st1 & e1 & h1). destruct (emit_name s n) as [s1 i].
    cbn [fst snd] in *.
    destruct (intern_level_spec s1 st1 (LLParam i) (LvParam n) (ext_rel _ _ _ _ e1)) as (st2 & e2 & h2);
      [cbn; now rewrite h1|].
    exists st2. split; [eapply ext_trans; eauto|exact h2].
Qed.

(** The literals that [resolve] reads back as [XNat]: [lfile_of] prints
    a non-decimal [XNat] as a string. *)
Fixpoint lits_ok (e : xexpr) : Prop :=
  match e with
  | XNat k => is_decimal k = true
  | XApp f a | XLam _ f a | XPi _ f a => lits_ok f /\ lits_ok a
  | XLet _ a v b => lits_ok a /\ lits_ok v /\ lits_ok b
  | XProj _ _ s => lits_ok s
  | XBVar _ | XSort _ | XConst _ _ | XStr _ => True
  end.

Local Ltac transport e :=
  let le := fresh "le" in pose proof (ext_le _ _ _ _ e) as le;
  repeat match goal with
  | h : r_name ?a ?i = IOk ?v |- _ =>
    match type of le with rs_le a ?b => apply (r_name_mono a b i v le) in h end
  | h : r_level ?a ?i = IOk ?v |- _ =>
    match type of le with rs_le a ?b => apply (r_level_mono a b i v le) in h end
  | h : r_expr ?a ?i = IOk ?v |- _ =>
    match type of le with rs_le a ?b => apply (r_expr_mono a b i v le) in h end
  | h : imap (r_name ?a) ?l = IOk ?v |- _ =>
    match type of le with rs_le a ?b =>
      apply (imap_mono (r_name a) (r_name b) l v (fun x y => r_name_mono a b x y le)) in h end
  | h : imap (r_level ?a) ?l = IOk ?v |- _ =>
    match type of le with rs_le a ?b =>
      apply (imap_mono (r_level a) (r_level b) l v (fun x y => r_level_mono a b x y le)) in h end
  end; clear le.

(** Run an emitter spec [H : exists st', ext s st (fst X) st' /\ P]:
    name its result, carry the earlier facts to the new state. *)
Local Ltac use_spec H :=
  let st1 := fresh "st" in let e1 := fresh "e" in let h1 := fresh "h" in
  destruct H as (st1 & e1 & h1);
  match type of e1 with ext _ _ (fst ?X) _ => destruct X as [? ?] end; cbn [fst snd] in e1, h1;
  transport e1; ext_chain.

(** Run the spec [F] of the next emitter from the current state. *)
Local Ltac run F :=
  match goal with
  | e : ext ?s0 ?st0 ?s1 ?st1, h : rel ?s0 ?st0 |- _ =>
    let H := fresh "H" in pose proof (F s1 st1 (ext_rel _ _ _ _ e)) as H; use_spec H
  end.

Local Ltac finish_intern :=
  match goal with
  | e : ext ?s0 ?st0 ?s1 ?st1 |- exists st', ext ?s0 ?st0 (fst (intern_expr ?s1 ?r)) st' /\ _ =>
    let H := fresh in
    unshelve epose proof (intern_expr_spec s1 st1 r _ (ext_rel _ _ _ _ e) _) as H;
    [|cbn; repeat (match goal with h : ?l = IOk _ |- context [?l] => rewrite h end; cbn [ibind]); reflexivity|];
    let st2 := fresh "st" in let e2 := fresh "e" in let h2 := fresh "h" in
    destruct H as (st2 & e2 & h2); exists st2; split; [eapply ext_trans; [exact e|exact e2]|exact h2]
  end.

Lemma emit_expr_spec s st e : rel s st -> lits_ok e ->
  exists st', ext s st (fst (emit_expr s e)) st' /\ r_expr st' (snd (emit_expr s e)) = IOk e.
Proof.
  induction e as [n|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn i x ih|k|k]
    in s, st |- *; intros h hl; cbn [emit_expr lits_ok] in *; pose proof (ext_refl s st h) as e0.
  - finish_intern.
  - run (fun s st h => emit_level_spec s st l h). finish_intern.
  - run (fun s st h => emit_name_spec s st n h).
    run (fun s st h => emit_list_spec emit_level (fun st i l => r_level st i = IOk l) s st us
      (fun st st' i x le hx => r_level_mono st st' i x le hx) (fun s st x h => emit_level_spec s st x h) h).
    match goal with h : Forall2 _ _ _ |- _ => apply imap_Forall2 in h end.
    finish_intern.
  - destruct hl as [hf ha]. run (fun s st h => ihf s st h hf). run (fun s st h => iha s st h ha). finish_intern.
  - destruct hl as [ha hb]. run (fun s st h => emit_name_spec s st n h).
    run (fun s st h => iha s st h ha). run (fun s st h => ihb s st h hb). finish_intern.
  - destruct hl as [ha hb]. run (fun s st h => emit_name_spec s st n h).
    run (fun s st h => iha s st h ha). run (fun s st h => ihb s st h hb). finish_intern.
  - destruct hl as (ha & hv & hb). run (fun s st h => emit_name_spec s st n h).
    run (fun s st h => iha s st h ha). run (fun s st h => ihv s st h hv). run (fun s st h => ihb s st h hb).
    finish_intern.
  - run (fun s st h => emit_name_spec s st tn h). run (fun s st h => ih s st h hl). finish_intern.
  - rewrite hl. finish_intern.
  - finish_intern.
Qed.

(** ** Declarations *)

(** The names of a declaration, its constructors and recursors
    ([all_names]). *)
Definition names_of (d : xdecl) : list lean_name :=
  match d with
  | XDInd i => xi_name i :: List.app (map xk_name (xi_ctors i)) (map xrec_name (xi_recs i))
  | d => [xdecl_name d]
  end.

Lemma all_names_flat ds : all_names ds = flat_map names_of ds.
Proof. reflexivity. Qed.

(** The checks of [resolve] on the names of recursors and on the names
    and arities of quotient primitives. *)
Definition resolve_shape (d : xdecl) : bool :=
  match d with
  | XDInd i => rec_names_ok (XDInd i)
  | XDQuot q =>
    let '(suffix, arity) := quot_shape (xq_kind q) in
    name_eqb (xq_name q) (NStr "Quot" :: suffix) && Nat.eqb (List.length (xq_univs q)) arity
  | XDConst _ => true
  end.

(** What [resolve] checks of a declaration, besides the uniqueness of
    names. *)
Definition decl_ok (d : xdecl) : Prop :=
  resolve_shape d = true /\
  match d with
  | XDConst c =>
    has_dup (xc_univs c) = false /\ lits_ok (xc_type c) /\
    (match xc_body c with Some b => lits_ok b | None => xc_theorem c = false end) /\
    (xc_theorem c = true \/ xc_body c = None -> xc_irreducible c = false) /\ xc_opaque c = false /\
    (xc_theorem c = true \/ xc_body c = None -> xc_hints c = HOpaque)
  | XDInd i =>
    has_dup (xi_univs i) = false /\ lits_ok (xi_type i) /\ Forall (fun c => lits_ok (xk_type c)) (xi_ctors i) /\
    Forall (fun r => has_dup (xrec_univs r) = false /\ lits_ok (xrec_type r) /\
      Forall (fun q => lits_ok (xru_rhs q)) (xrec_rules r)) (xi_recs i)
  | XDQuot q => has_dup (xq_univs q) = false /\ lits_ok (xq_type q)
  end.

(** The declarations that [resolve] reads back from [lfile_of]: the
    checks of [resolve], and no two reserved names that render alike. *)
Definition resolvable (xs : list xdecl) : Prop :=
  Forall decl_ok xs /\ NoDup (map name_key (flat_map reserved_names xs)).

(** The reserved names of [st] are those of [done]. *)
Definition res_ok (R : KernameSet.t) (done : list lean_name) : Prop :=
  forall k, KernameSet.mem k R = true <-> In k (map name_key done).

Definition same_maps (st st' : rstate) : Prop :=
  rs_names st' = rs_names st /\ rs_levels st' = rs_levels st /\ rs_exprs st' = rs_exprs st.

Lemma same_maps_trans st1 st2 st3 : same_maps st1 st2 -> same_maps st2 st3 -> same_maps st1 st3.
Proof. intros (a & b & c) (a' & b' & c'). split; [|split]; congruence. Qed.

Lemma same_maps_le st st' : same_maps st st' -> rs_le st st'.
Proof. intros (a & b & c). split; [|split]; intros p x; [rewrite a|rewrite b|rewrite c]; auto. Qed.

Lemma r_name_same st st' : same_maps st st' -> r_name st' = r_name st.
Proof. intros (a & _ & _). unfold r_name. now rewrite a. Qed.

Lemma r_expr_same st st' : same_maps st st' -> r_expr st' = r_expr st.
Proof. intros (_ & _ & c). unfold r_expr. now rewrite c. Qed.

Lemma rel_same s st st' : rel s st -> same_maps st st' -> rel s st'.
Proof.
  intros h sm. pose proof (same_maps_le _ _ sm) as le. destruct sm as (a & b & c).
  constructor; try rewrite a; try rewrite b; try rewrite c; try rel_keep h.
  - rel_map_mono h le rel_nmap r_name_rec_mono.
  - rel_map_mono h le rel_lmap r_level_rec_mono.
  - rel_map_mono h le rel_emap r_expr_rec_mono.
Qed.

Lemma rel_push s st d : rel s st -> rel (LeanNorm.push_decl s d) st.
Proof. intros h. destruct h. constructor; assumption. Qed.

Lemma reserve_ok st n done :
  res_ok (rs_reserved st) done -> ~ In (name_key n) (map name_key done) ->
  exists st', reserve st n = IOk st' /\ same_maps st st' /\ rs_decls st' = rs_decls st /\
    res_ok (rs_reserved st') (done ++ [n])%list.
Proof.
  intros hr hn. unfold res_ok in *. unfold reserve.
  destruct (KernameSet.mem (name_key n) (rs_reserved st)) eqn:e; [exfalso; apply hn, hr; exact e|].
  eexists. split; [reflexivity|]. split; [split; [reflexivity|split; reflexivity]|]. split; [reflexivity|].
  intros k. cbn [rs_reserved]. rewrite KernameSet.mem_spec, KernameSet.add_spec, <- KernameSet.mem_spec.
  rewrite map_app, in_app_iff, <- hr. cbn. intuition.
Qed.

Lemma NoDup_app_inv {A} (l1 l2 : list A) : NoDup (l1 ++ l2) -> NoDup l1 /\ NoDup l2 /\ forall x, In x l1 -> ~ In x l2.
Proof.
  induction l1 as [|x l1 ih]; cbn; intros h; [split; [constructor|split; [exact h|tauto]]|].
  inversion h as [|? ? hx hl]; subst. destruct (ih hl) as (h1 & h2 & h3).
  split; [constructor; [intros hin; apply hx, in_app_iff; now left|exact h1]|].
  split; [exact h2|]. intros y [<-|hy] hy2; [apply hx, in_app_iff; now right|exact (h3 y hy hy2)].
Qed.

(** The next name to reserve is fresh. *)
Lemma NoDup_next done n rest :
  NoDup (map name_key (done ++ n :: rest)) -> ~ In (name_key n) (map name_key done) /\
    NoDup (map name_key ((done ++ [n]) ++ rest)).
Proof.
  rewrite <- app_assoc. cbn. intros h. split; [|exact h].
  rewrite map_app in h. apply NoDup_app_inv in h as (_ & _ & h). intros hin. apply (h _ hin). now left.
Qed.

Lemma r_constant_ok st nid lps tyid vid name univs ty body theorem irreducible opaque hints done :
  r_name st nid = IOk name -> imap (r_name st) lps = IOk univs -> has_dup univs = false ->
  r_expr st tyid = IOk ty ->
  match vid, body with Some v, Some b => r_expr st v = IOk b | None, None => True | _, _ => False end ->
  res_ok (rs_reserved st) done -> ~ In (name_key name) (map name_key done) ->
  exists st', r_constant st false nid lps tyid vid theorem irreducible opaque hints = IOk st' /\ same_maps st st' /\
    res_ok (rs_reserved st') (done ++ [name])%list /\
    rs_decls st' = XDConst {| xc_name := name; xc_univs := univs; xc_type := ty; xc_body := body;
                              xc_theorem := theorem; xc_irreducible := irreducible; xc_opaque := opaque; xc_hints := hints  |} :: rs_decls st.
Proof.
  intros hn hu hd ht hb hr hfresh. destruct (reserve_ok st name done hr hfresh) as (st1 & hres & sm & hdec & hr1).
  unfold r_constant. cbn [r_unsafe ibind]. rewrite hn. cbn [ibind]. rewrite hres. cbn [ibind].
  rewrite (r_expr_same _ _ sm).
  assert (hb' : (match vid with Some v => ilet v := r_expr st v in IOk (Some v) | None => IOk None end) = IOk body).
  { destruct vid as [v|], body as [b|]; try contradiction; [now rewrite hb|reflexivity]. }
  rewrite hb'. cbn [ibind]. rewrite ht. cbn [ibind]. unfold r_params. rewrite (r_name_same _ _ sm), hu.
  cbn [ibind]. rewrite hd. cbn.
  eexists. split; [reflexivity|]. split; [exact sm|]. split; [exact hr1|]. cbn. now rewrite hdec.
Qed.

Lemma r_quot_ok st q nid lps tyid name univs ty done :
  r_name st nid = IOk name -> imap (r_name st) lps = IOk univs -> has_dup univs = false ->
  r_expr st tyid = IOk ty ->
  resolve_shape (XDQuot {| xq_kind := q_kind q; xq_name := name; xq_univs := univs; xq_type := ty |}) = true ->
  q_name q = nid -> q_levelParams q = lps -> q_type q = tyid ->
  res_ok (rs_reserved st) done -> ~ In (name_key name) (map name_key done) ->
  exists st', r_quot st q = IOk st' /\ same_maps st st' /\ res_ok (rs_reserved st') (done ++ [name])%list /\
    rs_decls st' = XDQuot {| xq_kind := q_kind q; xq_name := name; xq_univs := univs; xq_type := ty |} :: rs_decls st.
Proof.
  intros hn hu hd ht hs <- <- <- hr hfresh. destruct (reserve_ok st name done hr hfresh) as (st1 & hres & sm & hdec & hr1).
  unfold r_quot. cbn [resolve_shape xq_kind xq_name xq_univs] in hs.
  destruct (quot_shape (q_kind q)) as [suffix arity]. apply andb_prop in hs as [hs1 hs2].
  rewrite hn. cbn [ibind]. unfold r_params. rewrite hu. cbn [ibind]. rewrite hd. cbn [ibind negb].
  rewrite hs1, hs2. cbn [negb]. rewrite hres. cbn [ibind]. rewrite (r_expr_same _ _ sm), ht. cbn [ibind].
  eexists. split; [reflexivity|]. split; [exact sm|]. split; [exact hr1|]. cbn. now rewrite hdec.
Qed.

(** *** Constructors and recursors *)

Definition ctor_ok (st : rstate) (inid : N) (np : nat) (j : nat) (c : xctor) (v : lctor_val) : Prop :=
  r_name st (cv_name v) = IOk (xk_name c) /\ r_expr st (cv_type v) = IOk (xk_type c) /\ cv_induct v = inid /\
  cv_cidx v = N.of_nat j /\ cv_numParams v = N.of_nat np /\ cv_numFields v = N.of_nat (xk_nfields c) /\
  cv_isUnsafe v = false.

Definition rule_ok (st : rstate) (q : xrule) (v : lrec_rule) : Prop :=
  r_name st (rr_ctor v) = IOk (xru_ctor q) /\ rr_nfields v = N.of_nat (xru_nfields q) /\
  r_expr st (rr_rhs v) = IOk (xru_rhs q).

Definition rec_ok (st : rstate) (r : xrec) (v : lrec_val) : Prop :=
  r_name st (rv_name v) = IOk (xrec_name r) /\ imap (r_name st) (rv_levelParams v) = IOk (xrec_univs r) /\
  r_expr st (rv_type v) = IOk (xrec_type r) /\ imap (r_rule st) (rv_rules v) = IOk (xrec_rules r) /\
  rv_numParams v = N.of_nat (xrec_nparams r) /\ rv_numIndices v = N.of_nat (xrec_nindices r) /\
  rv_numMotives v = N.of_nat (xrec_nmotives r) /\ rv_numMinors v = N.of_nat (xrec_nminors r) /\
  rv_isUnsafe v = false.

Lemma r_rule_mono st st' v q : rs_le st st' -> r_rule st v = IOk q -> r_rule st' v = IOk q.
Proof.
  intros le. unfold r_rule. destruct (r_name st (rr_ctor v)) eqn:e1; cbn; try discriminate.
  rewrite (r_name_mono _ _ _ _ le e1). cbn.
  destruct (r_expr st (rr_rhs v)) eqn:e2; cbn; try discriminate. now rewrite (r_expr_mono _ _ _ _ le e2).
Qed.

Lemma rule_ok_mono st st' q v : rs_le st st' -> rule_ok st q v -> rule_ok st' q v.
Proof. intros le (a & b & c). split; [|split]; [eapply r_name_mono|exact b|eapply r_expr_mono]; eauto. Qed.

Lemma rules_imap st vs qs : Forall2 (fun v q => rule_ok st q v) vs qs -> imap (r_rule st) vs = IOk qs.
Proof.
  intros h. apply imap_Forall2. induction h as [|v q vs qs hvq _ ih]; constructor; [|exact ih].
  destruct hvq as (h1 & h2 & h3). unfold r_rule. rewrite h1, h3. cbn. rewrite h2, Nat2N.id. destruct q; reflexivity.
Qed.

Lemma emit_values_spec' {A B} (f : ser -> A -> ser * B) (R : rstate -> B -> A -> Prop) (Q : A -> Prop) s st l :
  (forall st st' i x, rs_le st st' -> R st i x -> R st' i x) ->
  (forall s st x, Q x -> rel s st -> exists st', ext s st (fst (f s x)) st' /\ R st' (snd (f s x)) x) ->
  Forall Q l -> rel s st ->
  exists st', ext s st (fst (emit_values f s l)) st' /\ Forall2 (R st') (snd (emit_values f s l)) l.
Proof.
  intros mono hf hq. induction hq as [|x l hx hl ih] in s, st |- *; intros h; cbn [emit_values].
  - exists st. split; [now apply ext_refl|constructor].
  - destruct (hf s st x hx h) as (st1 & e1 & h1). destruct (f s x) as [s1 i] eqn:hfx. cbn [fst snd] in e1, h1.
    destruct (ih s1 st1 (ext_rel _ _ _ _ e1)) as (st2 & e2 & h2).
    destruct (emit_values f s1 l) as [s2 ids]. cbn [fst snd] in *.
    exists st2. split; [eapply ext_trans; eauto|]. constructor; [|exact h2].
    eapply mono; [eapply ext_le; exact e2|exact h1].
Qed.

Lemma emit_ctor_spec inid lps np s st jc : lits_ok (xk_type (snd jc)) -> rel s st ->
  exists st', ext s st (fst (emit_ctor inid lps np s jc)) st' /\
    ctor_ok st' inid np (fst jc) (snd jc) (snd (emit_ctor inid lps np s jc)).
Proof.
  intros hl h. destruct jc as [j c]. cbn [fst snd] in *. unfold emit_ctor. pose proof (ext_refl s st h) as e0.
  run (fun s st h => emit_name_spec s st (xk_name c) h). run (fun s st h => emit_expr_spec s st (xk_type c) h hl).
  eexists. split; [eassumption|]. repeat split; assumption.
Qed.

Lemma emit_rule_spec s st q : lits_ok (xru_rhs q) -> rel s st ->
  exists st', ext s st (fst (emit_rule s q)) st' /\ rule_ok st' q (snd (emit_rule s q)).
Proof.
  intros hl h. unfold emit_rule. pose proof (ext_refl s st h) as e0.
  run (fun s st h => emit_name_spec s st (xru_ctor q) h). run (fun s st h => emit_expr_spec s st (xru_rhs q) h hl).
  eexists. split; [eassumption|]. repeat split; assumption.
Qed.

Lemma emit_rec_spec inid s st r :
  lits_ok (xrec_type r) -> Forall (fun q => lits_ok (xru_rhs q)) (xrec_rules r) -> rel s st ->
  exists st', ext s st (fst (emit_rec inid s r)) st' /\ rec_ok st' r (snd (emit_rec inid s r)).
Proof.
  intros hl hq h. unfold emit_rec. pose proof (ext_refl s st h) as e0.
  run (fun s st h => emit_name_spec s st (xrec_name r) h).
  run (fun s st h => emit_names_spec s st (xrec_univs r) h).
  run (fun s st h => emit_expr_spec s st (xrec_type r) h hl).
  run (fun s st h => emit_values_spec' emit_rule (fun st v q => rule_ok st q v) (fun q => lits_ok (xru_rhs q))
    s st (xrec_rules r)
    (fun st st' i x le => rule_ok_mono st st' x i le)
    (fun s st q hq h => emit_rule_spec s st q hq h) hq h).
  eexists. split; [eassumption|]. unfold rec_ok; cbn [rv_name rv_levelParams rv_type rv_rules rv_numParams
    rv_numIndices rv_numMotives rv_numMinors rv_isUnsafe].
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [|repeat split].
  cbn [snd rv_rules]. now apply rules_imap.
Qed.

Lemma ctor_ok_mono st st' inid np j c v : rs_le st st' -> ctor_ok st inid np j c v -> ctor_ok st' inid np j c v.
Proof.
  intros le (a & b & rest). split; [eapply r_name_mono; eauto|]. split; [eapply r_expr_mono; eauto|exact rest].
Qed.

Lemma rec_ok_mono st st' r v : rs_le st st' -> rec_ok st r v -> rec_ok st' r v.
Proof.
  intros le (a & b & c & d & rest). split; [eapply r_name_mono; eauto|].
  split; [eapply imap_mono; [|exact b]; intros; eapply r_name_mono; eauto|].
  split; [eapply r_expr_mono; eauto|]. split; [|exact rest].
  eapply imap_mono; [|exact d]. intros. eapply r_rule_mono; eauto.
Qed.

Lemma r_ctors_ok iname iv inid np stm cs : forall vs idx st acc done,
  same_maps stm st -> r_name stm inid = IOk iname -> iv_numParams iv = N.of_nat np ->
  Forall2 (fun v jc => ctor_ok stm inid np (fst jc) (snd jc) v) vs (combine (seq idx (List.length cs)) cs) ->
  res_ok (rs_reserved st) done -> NoDup (map name_key (done ++ map xk_name cs)) ->
  exists st', r_ctors iname iv (st, acc) vs idx = IOk (st', acc ++ cs)%list /\ same_maps stm st' /\
    res_ok (rs_reserved st') (done ++ map xk_name cs)%list /\ rs_decls st' = rs_decls st.
Proof.
  induction cs as [|c cs ih]; intros vs idx st acc done sm hin hnp hv hr hnd; cbn [List.length seq combine] in hv.
  - inversion hv; subst. exists st. cbn [r_ctors r_recs map]. rewrite !app_nil_r. split; [reflexivity|].
    split; [exact sm|]. split; [exact hr|reflexivity].
  - inversion hv as [|v jc vs' jcs hc hcs]; subst. cbn [fst snd] in hc.
    destruct hc as (hn & ht & hind & hidx & hnp' & hnf & hun).
    cbn [map] in hnd. destruct (NoDup_next _ _ _ hnd) as [hfresh hnd'].
    destruct (reserve_ok st (xk_name c) done hr hfresh) as (st1 & hres & sm1 & hdec & hr1).
    cbn [r_ctors r_ctor]. rewrite hun. cbn [r_unsafe ibind]. rewrite hind, (r_name_same _ _ sm), hin.
    cbn [ibind]. rewrite hidx, hnp', hnp, !N.eqb_refl, (proj2 (name_eqb_eq iname iname) eq_refl). cbn [negb orb].
    rewrite hn. cbn [ibind]. rewrite hres. cbn [ibind].
    rewrite (r_expr_same _ _ sm1), (r_expr_same _ _ sm), ht. cbn [ibind].
    destruct (ih vs' (S idx) st1 (acc ++ [c])%list (done ++ [xk_name c])%list (same_maps_trans _ _ _ sm sm1)
      hin hnp hcs hr1 hnd') as (st2 & h2 & sm2 & hr2 & hd2).
    exists st2. split.
    + replace {| xk_name := xk_name c; xk_type := xk_type c; xk_nfields := N.to_nat (cv_numFields v) |} with c
        by (rewrite hnf, Nat2N.id; destruct c; reflexivity).
      rewrite h2. now rewrite <- app_assoc.
    + split; [exact sm2|]. split; [now rewrite <- app_assoc in hr2|congruence].
Qed.

Lemma r_recs_ok iname stm rs : forall vs st acc done,
  same_maps stm st -> Forall2 (fun v r => rec_ok stm r v) vs rs ->
  Forall (fun r => xrec_name r = (iname ++ [NStr "rec"])%list /\ has_dup (xrec_univs r) = false) rs ->
  res_ok (rs_reserved st) done -> NoDup (map name_key (done ++ map xrec_name rs)) ->
  exists st', r_recs iname (st, acc) vs = IOk (st', acc ++ rs)%list /\ same_maps stm st' /\
    res_ok (rs_reserved st') (done ++ map xrec_name rs)%list /\ rs_decls st' = rs_decls st.
Proof.
  induction rs as [|r rs ih]; intros vs st acc done sm hv hok hr hnd.
  - inversion hv; subst. exists st. cbn [r_ctors r_recs map]. rewrite !app_nil_r. split; [reflexivity|].
    split; [exact sm|]. split; [exact hr|reflexivity].
  - inversion hv as [|v r' vs' rs' hc hcs]; subst. inversion hok as [|? ? [hname hdup] hok']; subst.
    destruct hc as (hn & hu & ht & hru & hp & hi & hmo & hmi & hun).
    cbn [map] in hnd. destruct (NoDup_next _ _ _ hnd) as [hfresh hnd'].
    destruct (reserve_ok st (xrec_name r) done hr hfresh) as (st1 & hres & sm1 & hdec & hr1).
    cbn [r_recs r_rec]. rewrite hun. cbn [r_unsafe ibind]. rewrite (r_name_same _ _ sm), hn.
    cbn [ibind]. rewrite hname, (proj2 (name_eqb_eq _ _) eq_refl). cbn [negb]. rewrite <- hname, hres.
    cbn [ibind].
    assert (sm' := same_maps_trans _ _ _ sm sm1).
    replace (imap (r_rule st1) (rv_rules v)) with (IOk (xrec_rules r) : ires (list xrule)).
    2:{ symmetry. eapply imap_mono; [|exact hru]. intros. eapply r_rule_mono; [|eassumption].
        now apply same_maps_le. }
    cbn [ibind]. rewrite (r_expr_same _ _ sm'), ht. cbn [ibind]. unfold r_params.
    rewrite (r_name_same _ _ sm'), hu. cbn [ibind]. rewrite hdup. cbn [ibind].
    destruct (ih vs' st1 (acc ++ [r])%list (done ++ [xrec_name r])%list sm' hcs hok' hr1 hnd')
      as (st2 & h2 & sm2 & hr2 & hd2).
    exists st2. split.
    + replace {| xrec_name := xrec_name r; xrec_univs := xrec_univs r; xrec_type := xrec_type r;
        xrec_rules := xrec_rules r; xrec_nparams := N.to_nat (rv_numParams v);
        xrec_nindices := N.to_nat (rv_numIndices v); xrec_nmotives := N.to_nat (rv_numMotives v);
        xrec_nminors := N.to_nat (rv_numMinors v) |} with r
        by (rewrite hp, hi, hmo, hmi, !Nat2N.id; destruct r; reflexivity).
      rewrite h2. now rewrite <- app_assoc.
    + split; [exact sm2|]. split; [now rewrite <- app_assoc in hr2|congruence].
Qed.

(** *** One declaration *)

Lemma push_step s st s3 st3 ld st4 :
  ext s st s3 st3 -> r_decl st3 ld = IOk st4 -> same_maps st3 st4 ->
  exists added, s_lines (LeanNorm.push_decl s3 ld) = (added ++ s_lines s)%list /\
    r_lines st (List.rev added) = IOk st4 /\ rel (LeanNorm.push_decl s3 ld) st4.
Proof.
  intros (a & hl & hr & hrel & _ & _ & _) hd sm. exists (LDecl ld :: a). split; [cbn; now rewrite hl|].
  split; [cbn [List.rev]; rewrite r_lines_app, hr; cbn [ibind r_lines r_line]; now rewrite hd|].
  apply rel_push. eapply rel_same; eauto.
Qed.

Local Ltac ext_facts :=
  match goal with
  | e : ext ?s ?st ?s3 ?st3 |- _ =>
    let hr := fresh "hres" in let hd := fresh "hdec" in
    assert (hr : rs_reserved st3 = rs_reserved st) by (destruct e as (? & ? & ? & ? & ? & ? & ?); assumption);
    assert (hd : rs_decls st3 = rs_decls st) by (destruct e as (? & ? & ? & ? & ? & ? & ?); assumption)
  end.

Lemma res_ok_eq R R' done : R' = R -> res_ok R done -> res_ok R' done.
Proof. now intros ->. Qed.

Lemma emit_const_spec s st c done : rel s st -> res_ok (rs_reserved st) done -> decl_ok (XDConst c) ->
  NoDup (map name_key (done ++ [xc_name c])) ->
  exists st' added, s_lines (emit_decl s (XDConst c)) = (added ++ s_lines s)%list /\
    r_lines st (List.rev added) = IOk st' /\ rel (emit_decl s (XDConst c)) st' /\
    res_ok (rs_reserved st') (done ++ [xc_name c])%list /\ rs_decls st' = XDConst c :: rs_decls st.
Proof.
  intros h hr (_ & hdup & hlt & hlb & hmeta & hop & hhints) hnd. pose proof (ext_refl s st h) as e0.
  assert (hfresh : ~ In (name_key (xc_name c)) (map name_key done)).
  { rewrite map_app in hnd. apply NoDup_app_inv in hnd as (_ & _ & hnd). intros hin. apply (hnd _ hin). now left. }
  cbn [emit_decl].
  run (fun s st h => emit_name_spec s st (xc_name c) h).
  run (fun s st h => emit_names_spec s st (xc_univs c) h).
  run (fun s st h => emit_expr_spec s st (xc_type c) h hlt).
  destruct (xc_body c) as [b|] eqn:hb.
  - run (fun s st h => emit_expr_spec s st b h hlb). ext_facts.
    match goal with
    | hn : r_name ?st3 ?nid = IOk _, hu : imap _ ?lps = IOk _, ht : r_expr _ ?tid = IOk (xc_type c),
      hv : r_expr _ ?vid = IOk b |- _ =>
      destruct (r_constant_ok st3 nid lps tid (Some vid) (xc_name c) (xc_univs c) (xc_type c) (Some b)
        (xc_theorem c) (xc_irreducible c) false (xc_hints c) done hn hu hdup ht hv ltac:(now apply (res_ok_eq _ _ _ hres)) hfresh)
        as (st4 & hc & sm & hr4 & hd4)
    end.
    destruct (xc_theorem c) eqn:hth.
    + assert (hirr : xc_irreducible c = false) by (apply hmeta; now left). rewrite hirr in hc.
      assert (hopaque : xc_hints c = HOpaque) by (apply hhints; now left). rewrite hopaque in hc.
      match goal with ex : ext _ _ ?s3 _ |- context [LeanNorm.push_decl ?s3 ?ld] => destruct (push_step _ _ s3 _ ld st4 ex) as (added & hp1 & hp2 & hp3); [cbn [r_decl]; exact hc|exact sm|] end.
      exists st4, added. split; [exact hp1|]. split; [exact hp2|]. split; [exact hp3|]. split; [exact hr4|].
      rewrite hd4, hdec. destruct c; cbn in *; subst; reflexivity.
    + match goal with ex : ext _ _ ?s3 _ |- context [LeanNorm.push_decl ?s3 ?ld] => destruct (push_step _ _ s3 _ ld st4 ex) as (added & hp1 & hp2 & hp3); [cbn [r_decl]; exact hc|exact sm|] end.
      exists st4, added. split; [exact hp1|]. split; [exact hp2|]. split; [exact hp3|]. split; [exact hr4|].
      rewrite hd4, hdec. destruct c; cbn in *; subst; reflexivity.
  - ext_facts.
    assert (hirr : xc_irreducible c = false) by (apply hmeta; now right).
    assert (hopaque : xc_hints c = HOpaque) by (apply hhints; now right).
    match goal with
    | hn : r_name ?st3 ?nid = IOk _, hu : imap _ ?lps = IOk _, ht : r_expr _ ?tid = IOk (xc_type c) |- _ =>
      destruct (r_constant_ok st3 nid lps tid None (xc_name c) (xc_univs c) (xc_type c) None
        false (xc_irreducible c) false HOpaque done hn hu hdup ht I ltac:(now apply (res_ok_eq _ _ _ hres)) hfresh)
        as (st4 & hc & sm & hr4 & hd4)
    end.
    rewrite hirr in hc.
    match goal with ex : ext _ _ ?s3 _ |- context [LeanNorm.push_decl ?s3 ?ld] => destruct (push_step _ _ s3 _ ld st4 ex) as (added & hp1 & hp2 & hp3); [cbn [r_decl]; exact hc|exact sm|] end.
    exists st4, added. split; [exact hp1|]. split; [exact hp2|]. split; [exact hp3|]. split; [exact hr4|].
    rewrite hd4, hdec. destruct c; cbn in *; subst; reflexivity.
Qed.

Lemma emit_quot_spec s st q done : rel s st -> res_ok (rs_reserved st) done -> decl_ok (XDQuot q) ->
  NoDup (map name_key (done ++ [xq_name q])) ->
  exists st' added, s_lines (emit_decl s (XDQuot q)) = (added ++ s_lines s)%list /\
    r_lines st (List.rev added) = IOk st' /\ rel (emit_decl s (XDQuot q)) st' /\
    res_ok (rs_reserved st') (done ++ [xq_name q])%list /\ rs_decls st' = XDQuot q :: rs_decls st.
Proof.
  intros h hr (hshape & hdup & hlt) hnd. pose proof (ext_refl s st h) as e0.
  assert (hfresh : ~ In (name_key (xq_name q)) (map name_key done)).
  { rewrite map_app in hnd. apply NoDup_app_inv in hnd as (_ & _ & hnd). intros hin. apply (hnd _ hin). now left. }
  cbn [emit_decl].
  run (fun s st h => emit_name_spec s st (xq_name q) h).
  run (fun s st h => emit_names_spec s st (xq_univs q) h).
  run (fun s st h => emit_expr_spec s st (xq_type q) h hlt). ext_facts.
  match goal with
  | ex : ext _ _ ?s3 ?st3, hn : r_name _ ?nid = IOk _, hu : imap _ ?lps = IOk _, ht : r_expr _ ?tid = IOk _
    |- context [LeanNorm.push_decl ?s3 ?ld] =>
    destruct (r_quot_ok st3 (match ld with LQuot lq => lq | _ => {| q_name := 0; q_levelParams := []; q_type := 0;
      q_kind := QType |} end) nid lps tid (xq_name q) (xq_univs q) (xq_type q) done hn hu hdup ht
      ltac:(destruct q; exact hshape) eq_refl eq_refl eq_refl ltac:(now apply (res_ok_eq _ _ _ hres)) hfresh)
      as (st4 & hc & sm & hr4 & hd4);
    destruct (push_step _ _ s3 _ ld st4 ex) as (added & hp1 & hp2 & hp3); [cbn [r_decl]; exact hc|exact sm|]
  end.
  exists st4, added. split; [exact hp1|]. split; [exact hp2|]. split; [exact hp3|]. split; [exact hr4|].
  rewrite hd4, hdec. destruct q; reflexivity.
Qed.

Lemma Forall2_combine_ctor_mono st st' inid np vs l :
  rs_le st st' -> Forall2 (fun v jc => ctor_ok st inid np (fst jc) (snd jc) v) vs l ->
  Forall2 (fun v jc => ctor_ok st' inid np (fst jc) (snd jc) v) vs l.
Proof. intros le h. induction h; constructor; [eapply ctor_ok_mono; eauto|assumption]. Qed.

Lemma Forall_combine_snd {A B} (P : B -> Prop) (l1 : list A) l2 : Forall P l2 -> Forall (fun x => P (snd x)) (combine l1 l2).
Proof.
  intros h. induction h as [|x l2 hx _ ih] in l1 |- *; destruct l1; cbn; constructor; [exact hx|apply ih].
Qed.

Lemma NoDup_prefix {A} (l1 l2 : list A) : NoDup (l1 ++ l2) -> NoDup l1.
Proof. intros h. now apply NoDup_app_inv in h as (h & _). Qed.

Lemma r_inductive_ok st iv cvals rvals i done :
  r_name st (iv_name iv) = IOk (xi_name i) -> imap (r_name st) (iv_levelParams iv) = IOk (xi_univs i) ->
  has_dup (xi_univs i) = false -> r_expr st (iv_type iv) = IOk (xi_type i) ->
  iv_numParams iv = N.of_nat (xi_nparams i) -> iv_numIndices iv = N.of_nat (xi_nindices i) ->
  iv_isRec iv = xi_recursive i -> iv_isUnsafe iv = false -> iv_numNested iv = 0%N -> iv_flags iv = Flags31 false ->
  Forall2 (fun v jc => ctor_ok st (iv_name iv) (xi_nparams i) (fst jc) (snd jc) v) cvals
    (combine (seq 0 (List.length (xi_ctors i))) (xi_ctors i)) ->
  Forall2 (fun v r => rec_ok st r v) rvals (xi_recs i) ->
  resolve_shape (XDInd i) = true -> Forall (fun r => has_dup (xrec_univs r) = false) (xi_recs i) ->
  res_ok (rs_reserved st) done -> NoDup (map name_key (done ++ reserved_names (XDInd i))) ->
  exists st', r_inductive st [iv] cvals rvals = IOk st' /\ same_maps st st' /\
    res_ok (rs_reserved st') (done ++ reserved_names (XDInd i))%list /\ rs_decls st' = XDInd i :: rs_decls st.
Proof.
  intros hn hu hdup ht hnp hni hrec hun hnest hflags hcs hrs hshape hrdup hr hnd.
  cbn [reserved_names] in hnd |- *. destruct (NoDup_next _ _ _ hnd) as [hfresh hnd1].
  destruct (reserve_ok st (xi_name i) done hr hfresh) as (st1 & hres1 & sm1 & hd1 & hr1).
  unfold r_inductive. cbn [ibind]. rewrite hun. cbn [r_unsafe ibind]. rewrite hnest, hflags. cbn [N.eqb negb].
  rewrite hn. cbn [ibind]. rewrite hres1. cbn [ibind].
  rewrite app_assoc in hnd1.
  assert (hndc : NoDup (map name_key ((done ++ [xi_name i]) ++ map xk_name (xi_ctors i)))).
  { rewrite map_app in hnd1. exact (NoDup_prefix _ _ hnd1). }
  destruct (r_ctors_ok (xi_name i) iv (iv_name iv) (xi_nparams i) st (xi_ctors i) cvals 0 st1 []
    (done ++ [xi_name i])%list sm1 hn hnp hcs hr1 hndc) as (st2 & hc2 & sm2 & hr2 & hd2).
  rewrite hc2. cbn [ibind List.app].
  assert (hok : Forall (fun r => xrec_name r = (xi_name i ++ [NStr "rec"])%list /\ has_dup (xrec_univs r) = false)
    (xi_recs i)).
  { cbn [resolve_shape rec_names_ok] in hshape. apply Forall_forall. intros r hin.
    split; [apply name_eqb_eq; exact (proj1 (forallb_forall _ _) hshape r hin)|].
    eapply Forall_forall in hrdup; [exact hrdup|exact hin]. }
  assert (hlist : forall R, (done ++ xi_name i :: map xk_name (xi_ctors i) ++ R)%list =
    (((done ++ [xi_name i]) ++ map xk_name (xi_ctors i)) ++ R)%list).
  { intros R. now rewrite <- !app_assoc. }
  rewrite hlist.
  destruct (xi_recs i) as [|r0 rs0] eqn:hrecs.
  - inversion hrs; subst rvals. cbn [r_recs ibind].
    destruct (NoDup_next _ _ [] hnd1) as [hfresh2 _].
    destruct (reserve_ok st2 (xi_name i ++ [NStr "rec"])%list _ hr2 hfresh2) as (st3 & hres3 & sm3 & hd3 & hr3).
    rewrite hres3. cbn [ibind].
    pose proof (same_maps_trans _ _ _ sm2 sm3) as sm'.
    rewrite (r_expr_same _ _ sm'), ht. cbn [ibind]. unfold r_params. rewrite (r_name_same _ _ sm'), hu.
    cbn [ibind]. rewrite hdup. cbn [ibind].
    eexists. split; [reflexivity|]. split; [exact sm'|]. split.
    + exact hr3.
    + cbn [rs_decls LeanTranslate.push_decl]. rewrite hd3, hd2, hd1, hnp, hni, hrec, !Nat2N.id, <- hrecs.
      destruct i; reflexivity.
  - destruct (r_recs_ok (xi_name i) st (r0 :: rs0) rvals st2 [] _ sm2 hrs hok hr2 hnd1)
      as (st3 & hc3 & sm3 & hr3 & hd3).
    rewrite hc3. cbn [ibind List.app].
    destruct rvals as [|v rvals]; [inversion hrs|]. cbn [ibind].
    rewrite (r_expr_same _ _ sm3), ht. cbn [ibind]. unfold r_params. rewrite (r_name_same _ _ sm3), hu.
    cbn [ibind]. rewrite hdup. cbn [ibind].
    eexists. split; [reflexivity|]. split; [exact sm3|]. split.
    + exact hr3.
    + cbn [rs_decls LeanTranslate.push_decl]. rewrite hd3, hd2, hd1, hnp, hni, hrec, !Nat2N.id, <- hrecs.
      destruct i; reflexivity.
Qed.

Lemma emit_ind_spec s st i done : rel s st -> res_ok (rs_reserved st) done -> decl_ok (XDInd i) ->
  NoDup (map name_key (done ++ reserved_names (XDInd i))) ->
  exists st' added, s_lines (emit_decl s (XDInd i)) = (added ++ s_lines s)%list /\
    r_lines st (List.rev added) = IOk st' /\ rel (emit_decl s (XDInd i)) st' /\
    res_ok (rs_reserved st') (done ++ reserved_names (XDInd i))%list /\ rs_decls st' = XDInd i :: rs_decls st.
Proof.
  intros h hr (hshape & hdup & hlt & hlc & hlr) hnd. pose proof (ext_refl s st h) as e0.
  cbn [emit_decl].
  run (fun s st h => emit_name_spec s st (xi_name i) h).
  run (fun s st h => emit_names_spec s st (xi_univs i) h).
  run (fun s st h => emit_expr_spec s st (xi_type i) h hlt).
  destruct (emit_values_spec' (emit_ctor n l (xi_nparams i))
    (fun st v jc => ctor_ok st n (xi_nparams i) (fst jc) (snd jc) v) (fun jc => lits_ok (xk_type (snd jc)))
    s2 st2 (combine (seq 0 (List.length (xi_ctors i))) (xi_ctors i))
    (fun st st' v jc le => ctor_ok_mono st st' n (xi_nparams i) (fst jc) (snd jc) v le)
    (fun s st jc hq h => emit_ctor_spec n l (xi_nparams i) s st jc hq h)
    (Forall_combine_snd (fun c => lits_ok (xk_type c)) _ _ hlc) (ext_rel _ _ _ _ hx)) as (st4 & e4 & hcs).
  destruct (emit_values (emit_ctor n l (xi_nparams i)) s2 _) as [s4 cvals]. cbn [fst snd] in e4, hcs.
  assert (hlr' : Forall (fun r => lits_ok (xrec_type r) /\ Forall (fun q => lits_ok (xru_rhs q)) (xrec_rules r))
    (xi_recs i)).
  { apply Forall_forall. intros r hin. eapply Forall_forall in hlr; [|exact hin]. cbn in hlr. tauto. }
  destruct (emit_values_spec' (emit_rec n) (fun st v r => rec_ok st r v)
    (fun r => lits_ok (xrec_type r) /\ Forall (fun q => lits_ok (xru_rhs q)) (xrec_rules r)) s4 st4 (xi_recs i)
    (fun st st' v r le => rec_ok_mono st st' r v le)
    (fun s st r hq h => emit_rec_spec n s st r (proj1 hq) (proj2 hq) h) hlr' (ext_rel _ _ _ _ e4))
    as (st5 & e5 & hrs).
  destruct (emit_values (emit_rec n) s4 (xi_recs i)) as [s5 rvals]. cbn [fst snd] in e5, hrs.
  apply (Forall2_combine_ctor_mono _ _ _ _ _ _ (ext_le _ _ _ _ e5)) in hcs.
  transport e4. transport e5.
  pose proof (ext_trans _ _ _ _ _ _ hx (ext_trans _ _ _ _ _ _ e4 e5)) as ex5. clear hx e4 e5.
  ext_facts.
  destruct (r_inductive_ok st5 {| iv_name := n; iv_levelParams := l; iv_type := n0;
      iv_numParams := N.of_nat (xi_nparams i); iv_numIndices := N.of_nat (xi_nindices i); iv_all := [n];
      iv_ctors := map cv_name cvals; iv_numNested := 0; iv_isRec := xi_recursive i; iv_isUnsafe := false;
      iv_flags := Flags31 false |}
    cvals rvals i done h0 h1 hdup h2 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl hcs hrs hshape
    ltac:(apply Forall_forall; intros r hin; eapply Forall_forall in hlr; [|exact hin]; cbn in hlr; tauto)
    ltac:(now apply (res_ok_eq _ _ _ hres)) hnd) as (st6 & hc & sm & hr6 & hd6).
  match goal with |- context [LeanNorm.push_decl s5 ?ld] =>
    destruct (push_step _ _ s5 _ ld st6 ex5) as (added & hp1 & hp2 & hp3); [cbn [r_decl]; exact hc|exact sm|]
  end.
  exists st6, added. split; [exact hp1|]. split; [exact hp2|]. split; [exact hp3|]. split; [exact hr6|].
  rewrite hd6, hdec. reflexivity.
Qed.

Lemma emit_decl_spec s st d done : rel s st -> res_ok (rs_reserved st) done -> decl_ok d ->
  NoDup (map name_key (done ++ reserved_names d)) ->
  exists st' added, s_lines (emit_decl s d) = (added ++ s_lines s)%list /\
    r_lines st (List.rev added) = IOk st' /\ rel (emit_decl s d) st' /\
    res_ok (rs_reserved st') (done ++ reserved_names d)%list /\ rs_decls st' = d :: rs_decls st.
Proof. destruct d; [apply emit_const_spec|apply emit_ind_spec|apply emit_quot_spec]. Qed.

Lemma emit_decls_spec ds : forall s st done, rel s st -> res_ok (rs_reserved st) done -> Forall decl_ok ds ->
  NoDup (map name_key (done ++ flat_map reserved_names ds)) ->
  exists st' added, s_lines (fold_left emit_decl ds s) = (added ++ s_lines s)%list /\
    r_lines st (List.rev added) = IOk st' /\ rs_decls st' = (List.rev ds ++ rs_decls st)%list.
Proof.
  induction ds as [|d ds ih]; intros s st done h hr hok hnd; cbn [fold_left].
  - exists st, []. split; [reflexivity|]. split; [reflexivity|reflexivity].
  - inversion hok as [|? ? hd hds]; subst. cbn [flat_map] in hnd. rewrite app_assoc in hnd.
    destruct (emit_decl_spec s st d done h hr hd ltac:(rewrite map_app in hnd; exact (NoDup_prefix _ _ hnd)))
      as (st1 & a1 & hl1 & hr1 & hrel1 & hres1 & hd1).
    destruct (ih (emit_decl s d) st1 _ hrel1 hres1 hds hnd) as (st2 & a2 & hl2 & hr2 & hd2).
    exists st2, (a2 ++ a1)%list. split; [rewrite hl2, hl1; apply app_assoc|].
    split; [rewrite rev_app_distr, r_lines_app, hr1; exact hr2|].
    rewrite hd2, hd1. cbn [List.rev]. now rewrite <- app_assoc.
Qed.

Lemma rel_init : rel ser_init rs_init.
Proof.
  constructor; unfold ser_init, rs_init, empty_table;
    cbn [s_names s_levels s_exprs t_next t_map rs_names rs_levels rs_exprs]; try lia.
  - apply ParseTable.gss.
  - apply ParseTable.gss.
  - intros i hi. rewrite ParseTable.gso; [apply ParseTable.gempty|]. intros e. apply succ_pos_inj in e. lia.
  - intros i hi. rewrite ParseTable.gso; [apply ParseTable.gempty|]. intros e. apply succ_pos_inj in e. lia.
  - intros i _. apply ParseTable.gempty.
  - intros k i e. rewrite KernameMapFact.F.empty_o in e. discriminate.
  - intros k i e. rewrite KernameMapFact.F.empty_o in e. discriminate.
  - intros k i e. rewrite KernameMapFact.F.empty_o in e. discriminate.
Qed.

(** [resolve] reads [lfile_of xs] back to [xs]. *)
Theorem resolve_lfile_of_gen xs : resolvable xs -> resolve (lfile_of xs) = IOk xs.
Proof.
  intros [hok hnd]. unfold resolve, lfile_of. cbn [lf_lines lf_meta]. change (rs_start canonical_meta) with rs_init. unfold List.rev'. rewrite <- rev_alt.
  destruct (emit_decls_spec xs ser_init rs_init [] rel_init
    ltac:(intros k; cbn; split; [discriminate|intros []])
    hok hnd) as (st' & added & hl & hr & hd).
  rewrite hl. cbn [s_lines ser_init]. rewrite app_nil_r, hr. cbn [ibind]. rewrite hd. cbn [rs_decls rs_init].
  now rewrite app_nil_r, rev_involutive.
Qed.

(** [lfile_of] is injective on such lists. *)
Corollary lfile_of_inj xs ys : resolvable xs -> resolvable ys -> lfile_of xs = lfile_of ys -> xs = ys.
Proof.
  intros hx hy e. apply resolve_lfile_of_gen in hx, hy. rewrite e, hy in hx. now injection hx.
Qed.

Corollary print_lfile_of_inj xs ys :
  resolvable xs -> resolvable ys -> print_lean (lfile_of xs) = print_lean (lfile_of ys) -> xs = ys.
Proof.
  intros hx hy e. apply lfile_of_inj; [exact hx|exact hy|].
  pose proof (parse_print_lean _ (lfile_of_wf xs)) as h1. rewrite e, (parse_print_lean _ (lfile_of_wf ys)) in h1.
  now injection h1.
Qed.

(** ** Idempotence of the normal form *)

(** *** Names *)

Lemma concat_cons sep x l :
  String.concat sep (x :: l) = x ++ match l with [] => "" | _ => sep ++ String.concat sep l end.
Proof. destruct l; cbn; [now rewrite str_app_nil|reflexivity]. Qed.

Lemma split_dots_nonempty s : split_dots s <> [].
Proof.
  destruct s as [|b s]; cbn; [discriminate|]. destruct (ByteCompare.eqb b "."%byte); [discriminate|].
  destruct (split_dots s); discriminate.
Qed.

Lemma byte_eqb_true b c : ByteCompare.eqb b c = true -> b = c.
Proof.
  rewrite ByteCompareSpec.eqb_compare. destruct (ByteCompare.compare b c) eqn:e; try discriminate.
  intros _. now apply ByteCompareSpec.compare_eq.
Qed.

Lemma concat_split_dots s : String.concat "." (split_dots s) = s.
Proof.
  induction s as [|b s ih]; [reflexivity|]. cbn [split_dots].
  pose proof (split_dots_nonempty s) as hne.
  destruct (ByteCompare.eqb b "."%byte) eqn:e.
  - apply byte_eqb_true in e. subst b. rewrite concat_cons.
    revert ih hne. destruct (split_dots s) as [|c cs]; intros ih hne; [contradiction|]. cbn [String.append]. now rewrite ih.
  - revert ih hne. destruct (split_dots s) as [|c cs]; intros ih hne; [contradiction|].
    rewrite concat_cons. rewrite concat_cons in ih. cbn [String.append] in ih |- *. now rewrite ih.
Qed.

Definition show_comp (c : lean_comp) : string := match c with NStr s => s | NNum n => string_of_N n end.

Lemma show_comp_of_string c : show_comp (comp_of_string c) = c.
Proof.
  unfold comp_of_string. destruct c as [|b c]; [reflexivity|].
  destruct (digit_of_byte b), (parse_number (String.String b c)) as [[] [|]]; try reflexivity.
  destruct (String.eqb (string_of_N n) (String.String b c)) eqn:e; [|reflexivity].
  cbn. now apply string_eqb_spec in e.
Qed.

Lemma show_name_of_string s : show_name (name_of_string s) = s.
Proof.
  unfold name_of_string, show_name. destruct s as [|b s]; [reflexivity|].
  rewrite map_map. change (fun x => match comp_of_string x with NStr s => s | NNum n => string_of_N n end)
    with (fun x => show_comp (comp_of_string x)).
  replace (map (fun x => show_comp (comp_of_string x)) (split_dots (String.String b s))) with
    (split_dots (String.String b s)); [apply concat_split_dots|].
  induction (split_dots (String.String b s)) as [|c l ih]; cbn; [reflexivity|]. now rewrite show_comp_of_string, <- ih.
Qed.

Lemma canon_name_idem n : canon_name (canon_name n) = canon_name n.
Proof. unfold canon_name at 1 2. now rewrite show_name_of_string. Qed.

Lemma map_canon_name_idem ns : map canon_name (map canon_name ns) = map canon_name ns.
Proof. induction ns as [|n ns ih]; cbn; [reflexivity|]. now rewrite canon_name_idem, ih. Qed.

(** *** [names_unique] *)

Definition nu_step (acc : option KernameSet.t) (n : lean_name) : option KernameSet.t :=
  match acc with
  | Some seen => if KernameSet.mem (name_key n) seen then None else Some (KernameSet.add (name_key n) seen)
  | None => None
  end.

Lemma nu_fold_none ns : fold_left nu_step ns None = None.
Proof. induction ns; cbn; auto. Qed.

Lemma nu_fold_spec ns : forall seen,
  (exists seen', fold_left nu_step ns (Some seen) = Some seen') <->
  NoDup (map name_key ns) /\ Forall (fun n => KernameSet.mem (name_key n) seen = false) ns.
Proof.
  induction ns as [|n ns ih]; intros seen; cbn [fold_left map].
  - split; [intros _; split; constructor|intros _; eexists; reflexivity].
  - unfold nu_step at 2. destruct (KernameSet.mem (name_key n) seen) eqn:e.
    + rewrite nu_fold_none. split; [intros (? & h); discriminate|].
      intros (_ & h). inversion h; congruence.
    + rewrite ih. split.
      * intros (hnd & hf). split.
        -- constructor; [|exact hnd]. intros hin. apply in_map_iff in hin as (m & hk & hm).
           eapply Forall_forall in hf; [|exact hm]. rewrite hk in hf.
           assert (KernameSet.mem (name_key n) (KernameSet.add (name_key n) seen) = true)
             by (apply KernameSet.mem_spec, KernameSet.add_spec; now left). congruence.
        -- constructor; [exact e|]. eapply Forall_impl; [exact hf|]. intros m hm.
           destruct (KernameSet.mem (name_key m) seen) eqn:e'; [|reflexivity].
           assert (KernameSet.mem (name_key m) (KernameSet.add (name_key n) seen) = true)
             by (apply KernameSet.mem_spec, KernameSet.add_spec; right; now apply KernameSet.mem_spec).
           congruence.
      * intros (hnd & hf). inversion hnd as [|? ? hn hnd']; subst. inversion hf as [|? ? _ hf']; subst.
        split; [exact hnd'|]. apply Forall_forall. intros m hm.
        destruct (KernameSet.mem (name_key m) (KernameSet.add (name_key n) seen)) eqn:e'; [|reflexivity].
        apply KernameSet.mem_spec, KernameSet.add_spec in e' as [e'|e'].
        -- exfalso. apply hn. rewrite <- e'. now apply in_map.
        -- eapply Forall_forall in hf'; [|exact hm]. apply KernameSet.mem_spec in e'. congruence.
Qed.

Lemma names_unique_spec ns : names_unique ns = true <-> NoDup (map name_key ns).
Proof.
  unfold names_unique. change (fun acc n => _) with nu_step.
  pose proof (nu_fold_spec ns KernameSet.empty) as h.
  destruct (fold_left nu_step ns (Some KernameSet.empty)) as [seen|].
  - split; [|reflexivity]. intros _. apply h. now eexists.
  - split; [discriminate|]. intros hnd. destruct (proj2 h) as (? & ?); [|discriminate].
    split; [exact hnd|]. apply Forall_forall. intros. reflexivity.
Qed.

Lemma NoDup_name_key ns : NoDup (map name_key ns) -> NoDup ns.
Proof. apply NoDup_map_inv. Qed.

(** *** Sorting *)

Section Sort.
Context {A : Type} (key : A -> string).

Definition key_le (a b : A) : Prop := StringOT.compare (key a) (key b) <> Gt.

Lemma merge_by_cons x l1 y l2 :
  merge_by key (x :: l1) (y :: l2) =
  match String.compare (key y) (key x) with
  | Lt => y :: merge_by key (x :: l1) l2
  | _ => x :: merge_by key l1 (y :: l2)
  end.
Proof. reflexivity. Qed.

Lemma merge_by_nil_r l : merge_by key l [] = l.
Proof. destruct l; reflexivity. Qed.

Lemma merge_by_perm l1 l2 : Permutation (merge_by key l1 l2) (l1 ++ l2)%list.
Proof.
  induction l1 as [|x l1 ih1] in l2 |- *; [reflexivity|].
  induction l2 as [|y l2 ih2]; [rewrite merge_by_nil_r, app_nil_r; reflexivity|].
  rewrite merge_by_cons. destruct (String.compare (key y) (key x)).
  - cbn. constructor. apply ih1.
  - transitivity (y :: ((x :: l1) ++ l2))%list; [now apply perm_skip|]. apply Permutation_middle.
  - cbn. constructor. apply ih1.
Qed.

Lemma merge_by_hd z l1 l2 : HdRel key_le z l1 -> HdRel key_le z l2 -> HdRel key_le z (merge_by key l1 l2).
Proof.
  destruct l1 as [|x l1]; [intros _ h2; exact h2|].
  destruct l2 as [|y l2]; [intros h1 _; now rewrite merge_by_nil_r|]. intros h1 h2. rewrite merge_by_cons.
  inversion h1; inversion h2; subst. destruct (String.compare (key y) (key x)); constructor; assumption.
Qed.

Lemma merge_by_sorted l1 l2 : Sorted key_le l1 -> Sorted key_le l2 -> Sorted key_le (merge_by key l1 l2).
Proof.
  induction l1 as [|x l1 ih1] in l2 |- *; [auto|]. intros h1.
  induction l2 as [|y l2 ih2]; intros h2; [now rewrite merge_by_nil_r|].
  rewrite merge_by_cons. inversion h1 as [|? ? h1' hd1]; inversion h2 as [|? ? h2' hd2]; subst.
  destruct (String.compare (key y) (key x)) eqn:e.
  - constructor; [now apply ih1|]. apply merge_by_hd; [exact hd1|].
    constructor. unfold key_le. rewrite StringOT.compare_sym. change (String.compare (key y) (key x)) with
      (StringOT.compare (key y) (key x)) in e. rewrite e. discriminate.
  - constructor; [now apply ih2|]. apply merge_by_hd; [|exact hd2].
    constructor. unfold key_le. change (StringOT.compare (key y) (key x)) with (String.compare (key y) (key x)).
    rewrite e. discriminate.
  - constructor; [now apply ih1|]. apply merge_by_hd; [exact hd1|].
    constructor. unfold key_le. rewrite StringOT.compare_sym. change (String.compare (key y) (key x)) with
      (StringOT.compare (key y) (key x)) in e. rewrite e. discriminate.
Qed.

Lemma halves_perm (l : list A) : Permutation l (fst (halves l) ++ snd (halves l))%list.
Proof.
  enough (h : forall n (l : list A), List.length l <= n -> Permutation l (fst (halves l) ++ snd (halves l))%list)
    by exact (h _ l (le_n _)).
  clear l. intros n. induction n as [|n ih]; intros l hl.
  - destruct l; [reflexivity|cbn in hl; lia].
  - destruct l as [|x [|y l]]; [reflexivity|reflexivity|]. cbn [halves].
    specialize (ih l ltac:(cbn in hl; lia)). destruct (halves l) as [a b]. cbn [fst snd] in *.
    apply perm_skip. transitivity (y :: a ++ b)%list; [now apply perm_skip|]. apply Permutation_middle.
Qed.

Lemma halves_length (l : list A) : 2 <= List.length l ->
  List.length (fst (halves l)) < List.length l /\ List.length (snd (halves l)) < List.length l.
Proof.
  intros hl. destruct l as [|x [|y l]]; cbn in hl; try lia. cbn [halves].
  pose proof (Permutation_length (halves_perm l)) as e. rewrite List.length_app in e.
  destruct (halves l) as [a b]. cbn in *. lia.
Qed.

Lemma sort_fuel_perm fuel (l : list A) : Permutation (sort_fuel key fuel l) l.
Proof.
  induction fuel as [|fuel ih] in l |- *; [reflexivity|]. cbn [sort_fuel].
  destruct l as [|x [|y l]]; [reflexivity|reflexivity|].
  pose proof (halves_perm (x :: y :: l)) as hp. destruct (halves (x :: y :: l)) as [a b]. cbn [fst snd] in hp.
  rewrite merge_by_perm, (ih a), (ih b). symmetry. exact hp.
Qed.

Lemma sort_fuel_sorted fuel (l : list A) : List.length l <= fuel -> Sorted key_le (sort_fuel key fuel l).
Proof.
  induction fuel as [|fuel ih] in l |- *; intros hl; cbn [sort_fuel].
  - destruct l; cbn in hl; [constructor|lia].
  - destruct l as [|x [|y l]]; [constructor|constructor; [constructor|constructor]|].
    pose proof (halves_length (x :: y :: l) ltac:(cbn; lia)) as hlen.
    destruct (halves (x :: y :: l)) as [a b]. cbn [fst snd] in hlen.
    apply merge_by_sorted; apply ih; lia.
Qed.

Lemma sort_by_perm (l : list A) : Permutation (sort_by key l) l.
Proof. apply sort_fuel_perm. Qed.

Lemma sort_by_sorted (l : list A) : Sorted key_le (sort_by key l).
Proof. apply sort_fuel_sorted. reflexivity. Qed.

Lemma key_le_trans : RelationClasses.Transitive key_le.
Proof.
  intros a b c h1 h2. unfold key_le in *.
  destruct (StringOT.compare (key a) (key b)) eqn:e1; [|clear h1|easy].
  - apply StringOT.compare_eq in e1. now rewrite e1.
  - destruct (StringOT.compare (key b) (key c)) eqn:e2; [|clear h2|easy].
    + apply StringOT.compare_eq in e2. now rewrite <- e2, e1.
    + now rewrite (StringOT.compare_trans _ _ _ _ e1 e2).
Qed.

(** Two sorted permutations with distinct keys are equal. *)
Lemma sorted_perm_eq (l1 l2 : list A) :
  Sorted key_le l1 -> Sorted key_le l2 -> Permutation l1 l2 -> NoDup (map key l1) -> l1 = l2.
Proof.
  intros s1 s2. apply Sorted_StronglySorted in s1, s2; try exact key_le_trans.
  induction s1 as [|a l1 s1 ih h1] in l2, s2 |- *; intros hp hnd.
  - now apply Permutation_nil in hp.
  - destruct s2 as [|b l2 s2 h2]; [apply Permutation_sym, Permutation_nil in hp; discriminate|].
    inversion hnd as [|? ? hnin hnd']; subst.
    assert (a = b) as <-.
    { destruct (Permutation_in a hp (in_eq _ _)) as [->|ha]; [reflexivity|].
      assert (hb : In b (a :: l1)) by (apply (Permutation_in b (Permutation_sym hp)), in_eq).
      destruct hb as [->|hb]; [reflexivity|].
      eapply Forall_forall in h1; [|exact hb]. eapply Forall_forall in h2; [|exact ha].
      unfold key_le in h1, h2. rewrite StringOT.compare_sym in h2.
      destruct (StringOT.compare (key a) (key b)) eqn:e; cbn in h2; try easy.
      apply StringOT.compare_eq in e. exfalso. apply hnin. rewrite e. now apply in_map. }
    f_equal. apply ih; [exact s2| |exact hnd']. eapply Permutation_cons_inv. exact hp.
Qed.

Lemma sort_by_sorted_eq (l : list A) : Sorted key_le l -> NoDup (map key l) -> sort_by key l = l.
Proof.
  intros hs hnd. apply sorted_perm_eq; [apply sort_by_sorted|exact hs|apply sort_by_perm|].
  eapply Permutation_NoDup; [|exact hnd]. apply Permutation_map. symmetry. apply sort_by_perm.
Qed.

Lemma sort_by_idem (l : list A) : NoDup (map key l) -> sort_by key (sort_by key l) = sort_by key l.
Proof.
  intros hnd. apply sort_by_sorted_eq; [apply sort_by_sorted|].
  eapply Permutation_NoDup; [|exact hnd]. apply Permutation_map. symmetry. apply sort_by_perm.
Qed.

End Sort.

(** *** Levels *)

Lemma atom_compare_sym a b : atom_compare b a = CompOpp (atom_compare a b).
Proof.
  destruct a as [[i|] k], b as [[i'|] k']; cbn; try reflexivity.
  - rewrite (Nat.compare_antisym i i'). destruct (Nat.compare i i'); cbn; try reflexivity.
    apply Nat.compare_antisym.
  - apply Nat.compare_antisym.
Qed.

Lemma atom_compare_eq a b : atom_compare a b = Eq -> a = b.
Proof.
  destruct a as [[i|] k], b as [[i'|] k']; cbn; try discriminate.
  - destruct (Nat.compare i i') eqn:e; try discriminate. intros e'.
    apply Nat.compare_eq in e, e'. now subst.
  - intros e. apply Nat.compare_eq in e. now subst.
Qed.

Definition atom_lt (a b : atom) : Prop := atom_compare a b = Lt.

Definition wf_atoms (l : list atom) : Prop :=
  l <> [] /\ Sorted atom_lt l /\ Forall (fun a => a <> (None, 0)) l.

Definition wf_nl (v : nlevel) : Prop := match v with None => True | Some l => wf_atoms l end.

Lemma atoms_union_cons x l1 y l2 :
  atoms_union (x :: l1) (y :: l2) =
  match atom_compare x y with
  | Lt => x :: atoms_union l1 (y :: l2)
  | Eq => x :: atoms_union l1 l2
  | Gt => y :: atoms_union (x :: l1) l2
  end.
Proof. reflexivity. Qed.

Lemma atoms_union_nil_r l : atoms_union l [] = l.
Proof. destruct l; reflexivity. Qed.

Lemma atoms_union_hd z l1 l2 : HdRel atom_lt z l1 -> HdRel atom_lt z l2 -> HdRel atom_lt z (atoms_union l1 l2).
Proof.
  destruct l1 as [|x l1]; [intros _ h2; exact h2|].
  destruct l2 as [|y l2]; [intros h1 _; now rewrite atoms_union_nil_r|]. intros h1 h2. rewrite atoms_union_cons.
  inversion h1; inversion h2; subst. destruct (atom_compare x y); constructor; assumption.
Qed.

Lemma atoms_union_sorted l1 l2 : Sorted atom_lt l1 -> Sorted atom_lt l2 -> Sorted atom_lt (atoms_union l1 l2).
Proof.
  induction l1 as [|x l1 ih1] in l2 |- *; [auto|]. intros h1.
  induction l2 as [|y l2 ih2]; intros h2; [now rewrite atoms_union_nil_r|].
  rewrite atoms_union_cons. inversion h1 as [|? ? h1' hd1]; inversion h2 as [|? ? h2' hd2]; subst.
  destruct (atom_compare x y) eqn:e.
  - apply atom_compare_eq in e. subst y. constructor; [now apply ih1|]. now apply atoms_union_hd.
  - constructor; [now apply ih1|]. apply atoms_union_hd; [exact hd1|]. now constructor.
  - constructor; [now apply ih2|]. apply atoms_union_hd; [|exact hd2].
    constructor. unfold atom_lt. now rewrite atom_compare_sym, e.
Qed.

Lemma atoms_union_Forall (P : atom -> Prop) l1 l2 : Forall P l1 -> Forall P l2 -> Forall P (atoms_union l1 l2).
Proof.
  induction l1 as [|x l1 ih1] in l2 |- *; [auto|]. intros h1.
  induction l2 as [|y l2 ih2]; intros h2; [now rewrite atoms_union_nil_r|].
  rewrite atoms_union_cons. inversion h1; inversion h2; subst.
  destruct (atom_compare x y); constructor; auto.
Qed.

Lemma atoms_union_nonempty l1 l2 : l1 <> [] -> atoms_union l1 l2 <> [].
Proof.
  destruct l1 as [|x l1]; [easy|]. destruct l2 as [|y l2]; [easy|]. rewrite atoms_union_cons.
  destruct (atom_compare x y); discriminate.
Qed.

Lemma nl_max_wf a b : wf_nl a -> wf_nl b -> wf_nl (nl_max a b).
Proof.
  destruct a as [s|], b as [s'|]; cbn; auto. intros (h1 & h2 & h3) (h1' & h2' & h3').
  split; [now apply atoms_union_nonempty|]. split; [now apply atoms_union_sorted|now apply atoms_union_Forall].
Qed.

Lemma succ_atoms_sorted l : Sorted atom_lt l -> Sorted atom_lt (map (fun '(b, k) => (b, S k)) l).
Proof.
  induction 1 as [|a l _ ih h]; cbn; constructor; [exact ih|].
  destruct h as [|b l hb]; constructor. destruct a as [[]], b as [[]]; exact hb.
Qed.

Lemma nl_succ_wf a : wf_nl a -> wf_nl (nl_succ a).
Proof.
  destruct a as [s|]; cbn.
  - intros (h1 & h2 & h3). split; [destruct s; [easy|discriminate]|]. split; [now apply succ_atoms_sorted|].
    apply Forall_map. eapply Forall_impl; [exact h3|]. intros [b k] _. cbn. congruence.
  - intros _. split; [discriminate|]. split; [repeat constructor|]. repeat constructor. discriminate.
Qed.

Lemma eval_level_wf ns m l v : eval_level ns m l = Some v -> wf_nl v.
Proof.
  induction l as [|a ih|a iha b ihb|a iha b ihb|n] in v |- *; cbn [eval_level].
  - now intros [= <-].
  - destruct (eval_level ns m a) eqn:e; cbn; [|discriminate]. intros [= <-]. now apply nl_succ_wf, ih.
  - destruct (eval_level ns m a) eqn:ea; [|discriminate]. destruct (eval_level ns m b) eqn:eb; [|discriminate].
    intros [= <-]. now apply nl_max_wf; [apply iha|apply ihb].
  - destruct (eval_level ns m b) as [b'|] eqn:eb; [|discriminate].
    destruct (eval_level ns m a) as [a'|] eqn:ea; [|discriminate].
    destruct b' as [s|]; intros e; injection e as e; subst v; [|exact I].
    apply nl_max_wf; [now apply iha|now apply ihb].
  - destruct (param_at n ns m 0 0) as [[i|]|]; cbn; intros [= <-]; cbn; [|exact I].
    split; [discriminate|]. split; [repeat constructor|]. repeat constructor. discriminate.
Qed.

Lemma param_at_nodup n l pos idx i :
  NoDup l -> nth_error l i = Some n -> param_at n l 0 pos idx = Some (Some (idx + i)).
Proof.
  induction l as [|n' l ih] in i, pos, idx |- *; intros hnd hi; [now destruct i|].
  inversion hnd as [|? ? hn' hnd']; subst. cbn [param_at]. rewrite N.bits_0.
  destruct i as [|i]; cbn in hi.
  - injection hi as ->. rewrite (proj2 (name_eqb_eq n n) eq_refl). now rewrite Nat.add_0_r.
  - destruct (name_eqb n n') eqn:e.
    + apply name_eqb_eq in e. subst n'. exfalso. apply hn'. eapply nth_error_In. exact hi.
    + erewrite ih; [|exact hnd'|exact hi]. f_equal. f_equal. lia.
Qed.

Lemma eval_succs ns m k x :
  eval_level ns m (succs k x) = option_map (Nat.iter k nl_succ) (eval_level ns m x).
Proof.
  induction k as [|k ih]; cbn [succs]; [now destruct (eval_level ns m x)|].
  cbn [eval_level]. rewrite ih. change (Nat.iter (S k) nl_succ) with (fun v => nl_succ (Nat.iter k nl_succ v)).
  now destruct (eval_level ns m x).
Qed.

Lemma iter_succ_atom k b j : Nat.iter k nl_succ (Some [(b, j)]) = Some [(b, j + k)].
Proof.
  induction k as [|k ih]; [cbn; now rewrite Nat.add_0_r|].
  change (Nat.iter (S k) nl_succ (Some [(b, j)])) with (nl_succ (Nat.iter k nl_succ (Some [(b, j)]))).
  rewrite ih. cbn. do 4 f_equal. lia.
Qed.

Lemma iter_succ_none k : Nat.iter (S k) nl_succ None = Some [(None, S k)].
Proof.
  induction k as [|k ih]; [reflexivity|]. change (Nat.iter (S (S k)) nl_succ None) with
    (nl_succ (Nat.iter (S k) nl_succ None)). now rewrite ih.
Qed.

Lemma xlev_of_atom_eval cn a x :
  NoDup cn -> a <> (None, 0) -> xlev_of_atom cn a = Some x -> eval_level cn 0 x = Some (Some [a]).
Proof.
  intros hnd ha. destruct a as [[i|] [|k]]; cbn [xlev_of_atom].
  - destruct (nth_error cn i) as [n|] eqn:hi; cbn [option_map]; [|discriminate]. intros [= <-].
    cbn [succs eval_level]. now rewrite (param_at_nodup n cn 0 0 i hnd hi).
  - destruct (nth_error cn i) as [n|] eqn:hi; cbn [option_map]; [|discriminate]. intros [= <-].
    change (LvSucc (succs k (LvParam n))) with (succs (S k) (LvParam n)). rewrite eval_succs. cbn [eval_level]. rewrite (param_at_nodup n cn 0 0 i hnd hi). cbn [option_map].
    now rewrite iter_succ_atom.
  - easy.
  - intros [= <-]. change (LvSucc (succs k LvZero)) with (succs (S k) LvZero).
    rewrite eval_succs. cbn [eval_level option_map]. now rewrite iter_succ_none.
Qed.

Lemma xlev_of_atoms_eval cn l a x :
  NoDup cn -> Sorted atom_lt (a :: l) -> Forall (fun a => a <> (None, 0)) (a :: l) ->
  xlev_of_atoms cn a l = Some x -> eval_level cn 0 x = Some (Some (a :: l)).
Proof.
  induction l as [|a' l ih] in a, x |- *; intros hnd hs hf; cbn [xlev_of_atoms].
  - apply xlev_of_atom_eval; [exact hnd|]. now inversion hf.
  - inversion hf as [|? ? ha hf']; subst. inversion hs as [|? ? hs' hd]; subst. inversion hd as [|? ? hlt]; subst.
    destruct (xlev_of_atom cn a) as [xa|] eqn:e1; [|discriminate].
    destruct (xlev_of_atoms cn a' l) as [y|] eqn:e2; [|discriminate]. intros [= <-]. cbn [eval_level].
    rewrite (xlev_of_atom_eval cn a xa hnd ha e1), (ih a' y hnd hs' hf' e2). cbn.
    unfold atom_lt in hlt. now rewrite hlt.
Qed.

Lemma xlev_of_eval cn v x : NoDup cn -> wf_nl v -> xlev_of cn v = Some x -> eval_level cn 0 x = Some v.
Proof.
  intros hnd hv. destruct v as [[|a l]|]; cbn [xlev_of].
  - discriminate.
  - destruct hv as (_ & hs & hf). now apply xlev_of_atoms_eval.
  - now intros [= <-].
Qed.

(** The universe parameters of the normal form: at mask 0, their names
    are already canonical. *)
Definition ce_fix (ce : cenv) : cenv := {| ce_names := ce_canon ce; ce_mask := 0; ce_canon := ce_canon ce |}.

Definition ce_good (ce : cenv) : Prop :=
  NoDup (map name_key (ce_canon ce)) /\ map canon_name (ce_canon ce) = ce_canon ce.

Lemma ce_level_idem ce l l' : ce_good ce -> ce_level ce l = Some l' -> ce_level (ce_fix ce) l' = Some l'.
Proof.
  intros [hnd _]. unfold ce_level. destruct (eval_level (ce_names ce) (ce_mask ce) l) as [v|] eqn:e; [|discriminate].
  intros hx. cbn [ce_fix ce_names ce_mask ce_canon].
  rewrite (xlev_of_eval (ce_canon ce) v l' (NoDup_name_key _ hnd) (eval_level_wf _ _ _ _ e) hx). exact hx.
Qed.

Lemma unmasked_at_0 ns : unmasked_at ns 0 = ns.
Proof.
  unfold unmasked_at. generalize 0 as k. induction ns as [|n ns ih]; intros k; [reflexivity|].
  cbn [List.length seq combine filter]. rewrite N.bits_0. cbn [negb map snd]. f_equal. apply ih.
Qed.

Lemma NoDup_map_snd_filter {B C D} (g : C -> D) (p : B * C -> bool) (l : list (B * C)) :
  NoDup (map g (map snd l)) -> NoDup (map g (map snd (filter p l))).
Proof.
  induction l as [|x l ih]; cbn; [auto|]. intros h. inversion h as [|? ? hx hl]; subst.
  destruct (p x); cbn; [|now apply ih]. constructor; [|now apply ih].
  intros hin. apply hx. apply in_map_iff in hin as (c & e & hc). apply in_map_iff in hc as (y & e2 & hy).
  apply filter_In in hy as [hy _]. rewrite <- e, <- e2. now apply in_map, in_map.
Qed.

Lemma map_snd_combine {B C} (l1 : list B) (l2 : list C) : List.length l1 = List.length l2 -> map snd (combine l1 l2) = l2.
Proof.
  induction l1 as [|x l1 ih] in l2 |- *; destruct l2 as [|y l2]; cbn; try discriminate; [reflexivity|].
  intros e. f_equal. apply ih. lia.
Qed.

Lemma unmasked_at_length ns m : List.length (unmasked_at ns m) <= List.length ns.
Proof.
  unfold unmasked_at. rewrite length_map.
  etransitivity; [apply filter_length_le|]. rewrite length_combine, length_seq. lia.
Qed.

Lemma cenv_at_good ns m ce : cenv_at ns m = Some ce ->
  ce_good ce /\ List.length (ce_canon ce) <= List.length ns.
Proof.
  unfold cenv_at.
  destruct (negb (N.shiftr m (N.of_nat (List.length ns)) =? 0)%N); [discriminate|].
  destruct (names_unique (map canon_name ns)) eqn:e3; [|discriminate]. intros [= <-].
  unfold ce_good. change (ce_canon {| ce_names := ns; ce_mask := m; ce_canon := map canon_name (unmasked_at ns m) |}) with (map canon_name (unmasked_at ns m)). apply names_unique_spec in e3. split; [split|].
  - rewrite map_map in e3 |- *. unfold unmasked_at. apply NoDup_map_snd_filter.
    rewrite map_snd_combine by (now rewrite length_seq). exact e3.
  - apply map_canon_name_idem.
  - rewrite length_map. apply unmasked_at_length.
Qed.

Lemma cenv_at_fix ns m ce : cenv_at ns m = Some ce -> cenv_at (ce_canon ce) 0 = Some (ce_fix ce).
Proof.
  intros h. destruct (cenv_at_good ns m ce h) as ((hnd & hc) & _). unfold cenv_at.
  rewrite N.shiftr_0_l. cbn [N.eqb negb orb]. rewrite hc.
  replace (names_unique (ce_canon ce)) with true by (symmetry; now apply names_unique_spec).
  cbn [negb]. unfold ce_fix. now rewrite unmasked_at_0, hc.
Qed.

(** [norm_xlev] is idempotent. *)
Theorem norm_xlev_idem ns m l l' :
  norm_xlev ns m l = Some l' -> norm_xlev (map canon_name (unmasked_at ns m)) 0 l' = Some l'.
Proof.
  unfold norm_xlev. destruct (cenv_at ns m) as [ce|] eqn:e; [|discriminate]. intros h.
  assert (hc : ce_canon ce = map canon_name (unmasked_at ns m)).
  { unfold cenv_at in e. destruct (negb (N.eqb (N.shiftr m (N.of_nat (List.length ns))) 0) || _); [discriminate|].
    now injection e as <-. }
  rewrite <- hc, (cenv_at_fix ns m ce e). apply (ce_level_idem ce l); [|exact h]. exact (proj1 (cenv_at_good ns m ce e)).
Qed.

(** *** Expressions *)

Ltac byte_lia := match goal with |- context [Byte.to_N ?b] =>
  let v := eval vm_compute in (Byte.to_N b) in change (Byte.to_N b) with v end; lia.

Lemma decimal_digits_pos u p :
  decimal_digits (print_uint u "") (N.pos p) = Some (N.pos (Pos.of_uint_acc u p)).
Proof.
  induction u in p |- *; cbn [print_uint decimal_digits Pos.of_uint_acc]; [reflexivity| ..];
    match goal with |- (if is_digit ?b then decimal_digits _ ?acc else None) = Some (N.pos (Pos.of_uint_acc
      _ ?q)) =>
      change (is_digit b) with true; cbv iota; replace acc with (N.pos q); [apply IHu|byte_lia] end.
Qed.

Lemma decimal_value_of_N k : decimal_value (string_of_N k) = Some k.
Proof.
  unfold string_of_N, print_N, decimal_value. rewrite <- (DecimalN.Unsigned.of_to k) at 2.
  destruct (print_N_head k "") as (b & s & _ & e & _). unfold print_N in e. rewrite e. rewrite <- e.
  generalize (N.to_uint k) as u. intros u. unfold N.of_uint.
  induction u; cbn [print_uint decimal_digits Pos.of_uint]; [reflexivity| ..];
    match goal with |- (if is_digit ?b then decimal_digits _ ?acc else None) = _ =>
      change (is_digit b) with true; cbv iota end;
    [replace (0 * 10 + (Byte.to_N "0" - 48))%N with 0%N by byte_lia; exact IHu|..];
    match goal with |- decimal_digits _ ?acc = Some (N.pos (Pos.of_uint_acc _ ?q)) =>
      replace acc with (N.pos q); [apply decimal_digits_pos|byte_lia] end.
Qed.

(** The fixpoints of [canon_expr ce]. *)
Fixpoint cfix (ce : cenv) (e : xexpr) : Prop :=
  match e with
  | XBVar _ => True
  | XSort l => ce_level ce l = Some l
  | XConst n us => canon_name n = n /\ Forall (fun l => ce_level ce l = Some l) us
  | XApp f a => cfix ce f /\ cfix ce a
  | XLam n a b | XPi n a b => canon_name n = n /\ cfix ce a /\ cfix ce b
  | XLet n a v b => canon_name n = n /\ cfix ce a /\ cfix ce v /\ cfix ce b
  | XProj tn _ s => canon_name tn = tn /\ cfix ce s
  | XNat value => exists n, value = string_of_N n
  | XStr _ => False
  end.

Lemma omap_fix {A} (f : A -> option A) l : Forall (fun x => f x = Some x) l -> omap f l = Some l.
Proof. induction 1 as [|x l hx _ ih]; cbn; [reflexivity|]. now rewrite hx, ih. Qed.

Lemma omap_Forall2 {A B} (f : A -> option B) l l' : omap f l = Some l' -> Forall2 (fun x y => f x = Some y) l l'.
Proof.
  induction l as [|x l ih] in l' |- *; cbn; [intros [= <-]; constructor|].
  destruct (f x) eqn:e; [|discriminate]. destruct (omap f l) eqn:e'; [|discriminate].
  intros [= <-]. constructor; [exact e|now apply ih].
Qed.

Lemma cfix_canon ce e : cfix ce e -> canon_expr ce e = Some e.
Proof.
  induction e as [n|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn i x ih|k|k];
    cbn [cfix canon_expr]; try easy.
  - intros h. now rewrite h.
  - intros [hn hus]. now rewrite (omap_fix _ _ hus), hn.
  - intros [hf ha]. now rewrite ihf, iha.
  - intros (hn & ha & hb). now rewrite iha, ihb, hn.
  - intros (hn & ha & hb). now rewrite iha, ihb, hn.
  - intros (hn & ha & hv & hb). now rewrite iha, ihv, ihb, hn.
  - intros (hn & hx). now rewrite ih, hn.
  - intros [n ->]. now rewrite decimal_value_of_N.
Qed.

Lemma cfix_nat_chain ce k : cfix ce (nat_chain k).
Proof.
  induction k as [|k ih]; [split; [reflexivity|constructor]|].
  change (nat_chain (S k)) with (XApp (XConst nat_succ_name []) (nat_chain k)).
  split; [split; [reflexivity|constructor]|exact ih].
Qed.

Lemma canon_cfix ce e e' : ce_good ce -> canon_expr ce e = Some e' -> cfix (ce_fix ce) e'.
Proof.
  intros hg.
  induction e as [n|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn i x ih|k|k]
    in e' |- *; cbn [canon_expr].
  - now intros [= <-].
  - destruct (ce_level ce l) as [l'|] eqn:e; cbn; [|discriminate]. intros [= <-]. cbn.
    now apply (ce_level_idem ce l).
  - destruct (omap (ce_level ce) us) as [us'|] eqn:e; [|discriminate]. intros [= <-]. cbn.
    split; [apply canon_name_idem|]. apply omap_Forall2 in e.
    induction e as [|l l' us us' hl _ ihl]; constructor; [|exact ihl]. now apply (ce_level_idem ce l).
  - destruct (canon_expr ce f) eqn:e1; [|discriminate]. destruct (canon_expr ce a) eqn:e2; [|discriminate].
    intros [= <-]. split; [now apply ihf|now apply iha].
  - destruct (canon_expr ce a) eqn:e1; [|discriminate]. destruct (canon_expr ce b) eqn:e2; [|discriminate].
    intros [= <-]. split; [apply canon_name_idem|]. split; [now apply iha|now apply ihb].
  - destruct (canon_expr ce a) eqn:e1; [|discriminate]. destruct (canon_expr ce b) eqn:e2; [|discriminate].
    intros [= <-]. split; [apply canon_name_idem|]. split; [now apply iha|now apply ihb].
  - destruct (canon_expr ce a) eqn:e1; [|discriminate]. destruct (canon_expr ce v) eqn:e2; [|discriminate].
    destruct (canon_expr ce b) eqn:e3; [|discriminate].
    intros [= <-]. split; [apply canon_name_idem|]. split; [now apply iha|]. split; [now apply ihv|now apply ihb].
  - destruct (canon_expr ce x) eqn:e1; [|discriminate]. intros [= <-].
    split; [apply canon_name_idem|now apply ih].
  - destruct (decimal_value k) as [n|]; [|discriminate].
    intros [= <-]. exists n; reflexivity.
  - discriminate.
Qed.

Lemma peel_cfix ce t : cfix ce t -> cfix ce (snd (peel_x t)).
Proof.
  induction t; cbn [peel_x]; auto.
  - intros (_ & _ & h). specialize (IHt2 h). destruct (peel_x t2). exact IHt2.
  - intros (_ & _ & _ & h). specialize (IHt3 h). destruct (peel_x t3). exact IHt3.
Qed.

Lemma deapp_cfix ce t args : cfix ce t -> cfix ce (fst (deapp_x t args)).
Proof. induction t in args |- *; cbn [deapp_x fst]; auto. intros [h _]. now apply IHt1. Qed.

Lemma eta_x_cases H t : eta_x H t = t \/
  (eta_x H t = fst (deapp_x (snd (peel_x t)) []) /\ is_head_x H (eta_x H t) = true).
Proof.
  unfold eta_x. destruct (peel_x t) as [d body]. destruct d as [|b d]; [now left|].
  destruct (deapp_x body []) as [h args] eqn:hd. cbn [fst snd].
  destruct (is_head_x H h && bvars_eqb args (ext_x_rec [] 0 (b :: d))) eqn:e; [right|now left].
  apply andb_prop in e as [e _]. rewrite hd. now split.
Qed.

Lemma is_head_const H t : is_head_x H t = true -> exists c us, t = XConst c us.
Proof. destruct t; cbn; try discriminate. eauto. Qed.

Lemma eta_cfix ce H t : cfix ce t -> cfix ce (eta_x H t).
Proof.
  intros h. destruct (eta_x_cases H t) as [->|[-> _]]; [exact h|]. now apply deapp_cfix, peel_cfix.
Qed.

Lemma contract_cfix ce H e : cfix ce e -> cfix ce (contract_x H e).
Proof.
  induction e; cbn [contract_x]; auto.
  - intros [h1 h2]. split; auto.
  - intros (hn & h1 & h2). apply eta_cfix. split; [exact hn|]. split; auto.
  - intros (hn & h1 & h2). split; [exact hn|]. split; auto.
  - intros (hn & h1 & h2 & h3). apply eta_cfix. split; [exact hn|]. split; [auto|]. split; auto.
  - intros (hn & h). split; auto.
Qed.

Lemma contract_eta_idem H t :
  contract_x H t = eta_x H t -> contract_x H (eta_x H t) = eta_x H t.
Proof.
  intros h. destruct (eta_x_cases H t) as [e|[_ e]]; [rewrite e in h |- *; exact h|].
  destruct (is_head_const H _ e) as (c & us & e'). now rewrite e'.
Qed.

Lemma contract_idem H e : contract_x H (contract_x H e) = contract_x H e.
Proof.
  induction e; cbn [contract_x]; try reflexivity.
  - now rewrite IHe1, IHe2.
  - apply contract_eta_idem. cbn [contract_x]. now rewrite IHe1, IHe2.
  - now rewrite IHe1, IHe2.
  - apply contract_eta_idem. cbn [contract_x]. now rewrite IHe1, IHe2, IHe3.
  - now rewrite IHe.
Qed.

Definition heads_eq (H H' : KernameSet.t) : Prop := forall k, KernameSet.mem k H = KernameSet.mem k H'.

Lemma eta_ext H H' t : heads_eq H H' -> eta_x H t = eta_x H' t.
Proof.
  intros h. unfold eta_x. destruct (peel_x t) as [d body]. destruct d; [reflexivity|].
  destruct (deapp_x body []) as [hd args]. unfold is_head_x. destruct hd; try reflexivity. now rewrite h.
Qed.

Lemma contract_ext H H' e : heads_eq H H' -> contract_x H e = contract_x H' e.
Proof.
  intros h. induction e; cbn [contract_x]; try reflexivity.
  - now rewrite IHe1, IHe2.
  - rewrite IHe1, IHe2. now apply eta_ext.
  - now rewrite IHe1, IHe2.
  - rewrite IHe1, IHe2, IHe3. now apply eta_ext.
  - now rewrite IHe.
Qed.

(** The fixpoints of [canon_term H ce]. *)
Definition tfix (H : KernameSet.t) (ce : cenv) (t : xexpr) : Prop := cfix ce t /\ contract_x H t = t.

Lemma canon_term_tfix H ce e t : ce_good ce -> canon_term H ce e = Some t -> tfix H (ce_fix ce) t.
Proof.
  intros hg. unfold canon_term. destruct (canon_expr ce e) as [e'|] eqn:h; [|discriminate]. intros [= <-].
  split; [apply contract_cfix; now apply (canon_cfix ce e)|apply contract_idem].
Qed.

Lemma tfix_canon_term H H' ce t : heads_eq H H' -> tfix H ce t -> canon_term H' ce t = Some t.
Proof.
  intros hh [hc hk]. unfold canon_term. rewrite (cfix_canon _ _ hc). cbn. f_equal.
  rewrite <- (contract_ext _ _ _ hh). exact hk.
Qed.

Lemma rename_tfix H ce ns t t' :
  Forall (fun n => canon_name n = n) ns -> tfix H ce t -> rename_pis ns t = Some t' -> tfix H ce t'.
Proof.
  induction ns as [|x ns ih] in t, t' |- *; intros hns ht; cbn [rename_pis]; [now intros [= <-]|].
  destruct t as [| | | | |y a b| | | |]; try discriminate.
  destruct (rename_pis ns b) as [b'|] eqn:e; [|discriminate]. intros [= <-].
  inversion hns as [|? ? hx hns']; subst. destruct ht as [(hy & ha & hb) hk].
  cbn [contract_x] in hk. injection hk as hka hkb.
  destruct (ih b b' hns' (conj hb hkb) e) as [hb' hkb'].
  split; [split; [exact hx|split; assumption]|]. cbn [contract_x]. now rewrite hka, hkb'.
Qed.

Lemma rename_idem ns t t' : rename_pis ns t = Some t' -> rename_pis ns t' = Some t'.
Proof.
  induction ns as [|x ns ih] in t, t' |- *; cbn [rename_pis]; [now intros [= <-]|].
  destruct t as [| | | | |y a b| | | |]; try discriminate.
  destruct (rename_pis ns b) as [b'|] eqn:e; [|discriminate]. intros [= <-]. now rewrite (ih _ _ e).
Qed.

Lemma pi_names_canonical ce n t ns : cfix ce t -> pi_names n t = Some ns -> Forall (fun x => canon_name x = x) ns.
Proof.
  induction n as [|n ih] in t, ns |- *; cbn [pi_names]; [intros _ [= <-]; constructor|].
  destruct t as [| | | | |y a b| | | |]; try discriminate. intros (hy & _ & hb).
  destruct (pi_names n b) eqn:e; [|discriminate]. intros [= <-]. constructor; [exact hy|]. now apply (ih b).
Qed.

(** *** Recursor rules *)

Lemma Forall2_In_r {A B} (R : A -> B -> Prop) l l' y : Forall2 R l l' -> In y l' -> exists x, In x l /\ R x y.
Proof.
  induction 1 as [|x y' l l' hxy _ ih]; [easy|]. intros [<-|hy]; [exists x; split; [now left|exact hxy]|].
  destruct (ih hy) as (x' & hx' & h). exists x'. split; [now right|exact h].
Qed.

Lemma Forall2_In_l {A B} (R : A -> B -> Prop) l l' x : Forall2 R l l' -> In x l -> exists y, In y l' /\ R x y.
Proof.
  induction 1 as [|x' y l l' hxy _ ih]; [easy|]. intros [<-|hx]; [exists y; split; [now left|exact hxy]|].
  destruct (ih hx) as (y' & hy' & h). exists y'. split; [now right|exact h].
Qed.

Lemma Forall2_length' {A B} (R : A -> B -> Prop) l l' : Forall2 R l l' -> List.length l = List.length l'.
Proof. induction 1; cbn; congruence. Qed.

Lemma omap_zip {A B} (f : A -> option B) cs rs :
  List.length cs = List.length rs -> (forall c r, In (c, r) (combine cs rs) -> f c = Some r) -> omap f cs = Some rs.
Proof.
  induction cs as [|c cs ih] in rs |- *; destruct rs as [|r rs]; cbn; try discriminate; [reflexivity|].
  intros hl h. rewrite (h c r (or_introl eq_refl)), (ih rs); [reflexivity|lia|]. intros. apply h. now right.
Qed.

Lemma filter_rules_none cs rs c :
  Forall2 (fun c r => xru_ctor r = c) cs rs -> ~ In c cs -> filter (fun r => name_eqb (xru_ctor r) c) rs = [].
Proof.
  induction 1 as [|c0 r0 cs rs h0 _ ih]; [reflexivity|]. intros hn. cbn [filter].
  destruct (name_eqb (xru_ctor r0) c) eqn:e.
  - apply name_eqb_eq in e. exfalso. apply hn. left. congruence.
  - apply ih. intros hin. apply hn. now right.
Qed.

Lemma filter_rules_one cs rs c r :
  Forall2 (fun c r => xru_ctor r = c) cs rs -> NoDup cs -> In (c, r) (combine cs rs) ->
  filter (fun r => name_eqb (xru_ctor r) c) rs = [r].
Proof.
  induction 1 as [|c0 r0 cs rs h0 hcs ih]; [easy|]. intros hnd hin. inversion hnd as [|? ? hc0 hnd']; subst.
  cbn [filter]. destruct hin as [e|hin].
  - injection e as e1 e2. subst. rewrite (proj2 (name_eqb_eq _ _) eq_refl). f_equal. now apply (filter_rules_none cs).
  - assert (hc : In c cs) by (apply in_combine_l in hin; exact hin).
    destruct (name_eqb (xru_ctor r0) c) eqn:e.
    + apply name_eqb_eq in e. subst c. contradiction.
    + now apply ih.
Qed.

Lemma order_rules_spec ctors rules out : order_rules ctors rules = Some out ->
  Forall2 (fun c r => xru_ctor r = c) ctors out /\ Forall (fun r => In r rules) out.
Proof.
  unfold order_rules. destruct (negb (Nat.eqb _ _)); [discriminate|]. intros h. apply omap_Forall2 in h.
  split.
  - induction h as [|c r cs rs hr _ ih]; constructor; [|exact ih].
    destruct (filter _ rules) as [|r' [|]] eqn:e; try discriminate. injection hr as <-.
    assert (hin : In r' (filter (fun r => name_eqb (xru_ctor r) c) rules)) by (rewrite e; now left).
    apply filter_In in hin as [_ hin]. now apply name_eqb_eq.
  - induction h as [|c r cs rs hr _ ih]; constructor; [|exact ih].
    destruct (filter _ rules) as [|r' [|]] eqn:e; try discriminate. injection hr as <-.
    assert (hin : In r' (filter (fun r => name_eqb (xru_ctor r) c) rules)) by (rewrite e; now left).
    now apply filter_In in hin as [hin _].
Qed.

Lemma order_rules_idem ctors rules out : NoDup ctors -> order_rules ctors rules = Some out -> order_rules ctors out = Some out.
Proof.
  intros hnd h. destruct (order_rules_spec _ _ _ h) as [hf _]. unfold order_rules.
  rewrite <- (Forall2_length' _ _ _ hf), Nat.eqb_refl. cbn [negb].
  apply omap_zip; [exact (Forall2_length' _ _ _ hf)|]. intros c r hin.
  now rewrite (filter_rules_one ctors out c r hf hnd hin).
Qed.

(** *** Declarations *)

Lemma canon_ctor_idem H H' ce params c c' :
  heads_eq H H' -> ce_good ce -> Forall (fun n => canon_name n = n) params ->
  canon_ctor H ce params c = Some c' -> canon_ctor H' (ce_fix ce) params c' = Some c'.
Proof.
  intros hh hg hp. unfold canon_ctor.
  destruct (canon_term H ce (xk_type c)) as [t0|] eqn:e0; [|discriminate].
  destruct (rename_pis params t0) as [t1|] eqn:e1; [|discriminate]. intros [= <-]. cbn [xk_type xk_name xk_nfields].
  pose proof (rename_tfix _ _ _ _ _ hp (canon_term_tfix _ _ _ _ hg e0) e1) as ht1.
  rewrite (tfix_canon_term _ _ _ _ hh ht1), (rename_idem _ _ _ e1), canon_name_idem. reflexivity.
Qed.

Lemma canon_rec_idem H H' ctors m r r' :
  heads_eq H H' -> NoDup ctors -> canon_rec_at H ctors m r = Some r' -> canon_rec_at H' ctors 0 r' = Some r'.
Proof.
  intros hh hnd. unfold canon_rec_at.
  destruct (cenv_at (xrec_univs r) m) as [ce|] eqn:hce; [|discriminate].
  pose proof (proj1 (cenv_at_good _ _ _ hce)) as hg.
  destruct (canon_term H ce (xrec_type r)) as [ty|] eqn:hty; [|discriminate].
  destruct (omap _ (xrec_rules r)) as [rules0|] eqn:hr0; [|discriminate].
  destruct (order_rules ctors rules0) as [rules|] eqn:hord; [|discriminate].
  intros [= <-]. cbn [xrec_univs xrec_type xrec_rules xrec_name xrec_nparams xrec_nindices xrec_nmotives xrec_nminors].
  rewrite (cenv_at_fix _ _ _ hce), (tfix_canon_term _ _ _ _ hh (canon_term_tfix _ _ _ _ hg hty)).
  rewrite omap_fix.
  - rewrite (order_rules_idem _ _ _ hnd hord), canon_name_idem. reflexivity.
  - apply Forall_forall. intros q hq. destruct (order_rules_spec _ _ _ hord) as [_ hin].
    eapply Forall_forall in hin; [|exact hq]. apply omap_Forall2 in hr0.
    destruct (Forall2_In_r _ _ _ _ hr0 hin) as (q0 & _ & hq0).
    destruct (canon_term H ce (xru_rhs q0)) as [rhs|] eqn:hrhs; [|discriminate]. injection hq0 as <-.
    cbn [xru_rhs xru_ctor xru_nfields].
    rewrite (tfix_canon_term _ _ _ _ hh (canon_term_tfix _ _ _ _ hg hrhs)), canon_name_idem. reflexivity.
Qed.

Definition rec_key (r : xrec) : string := render_name (xrec_name r).

Lemma cenv_at_0_canon ns ce : cenv_at ns 0 = Some ce -> ce_canon ce = map canon_name ns.
Proof.
  unfold cenv_at. destruct (negb (N.eqb (N.shiftr 0 (N.of_nat (List.length ns))) 0) || _); [discriminate|]. intros [= <-].
  cbn [ce_canon]. now rewrite unmasked_at_0.
Qed.

Lemma canon_quot_name k : canon_name (NStr "Quot" :: fst (quot_shape k)) = NStr "Quot" :: fst (quot_shape k).
Proof. destruct k; reflexivity. Qed.

Lemma canon_decl_idem_at H H' m d d' :
  heads_eq H H' -> NoDup (map name_key (names_of d')) ->
  canon_decl_at H m d = Some d' -> canon_decl_at H' 0 d' = Some d'.
Proof.
  intros hh hnd. destruct d as [c|i|q]; cbn [canon_decl_at].
  - destruct (cenv_at (xc_univs c) m) as [ce|] eqn:hce; [|discriminate].
    pose proof (proj1 (cenv_at_good _ _ _ hce)) as hg.
    destruct (canon_term H ce (xc_type c)) as [ty|] eqn:hty; [|discriminate].
    destruct (match xc_body c with Some b => _ | None => _ end) as [body|] eqn:hb; [|discriminate].
    intros [= <-]. cbn [canon_decl_at xc_univs xc_type xc_body xc_name xc_theorem].
    rewrite (cenv_at_fix _ _ _ hce), (tfix_canon_term _ _ _ _ hh (canon_term_tfix _ _ _ _ hg hty)).
    destruct (xc_body c) as [b|]; [|injection hb as <-; now rewrite canon_name_idem].
    destruct (canon_term H ce b) as [b'|] eqn:hb'; [|discriminate]. injection hb as <-.
    rewrite (tfix_canon_term _ _ _ _ hh (canon_term_tfix _ _ _ _ hg hb')), canon_name_idem. reflexivity.
  - destruct (cenv_at (xi_univs i) m) as [ce|] eqn:hce; [|discriminate].
    pose proof (proj1 (cenv_at_good _ _ _ hce)) as hg.
    destruct (canon_term H ce (xi_type i)) as [ty|] eqn:hty; [|discriminate].
    destruct (pi_names (xi_nparams i) ty) as [params|] eqn:hp; [|discriminate].
    destruct (omap (canon_ctor H ce params) (xi_ctors i)) as [ctors|] eqn:hc; [|discriminate].
    destruct (omap (canon_rec_at H (map xk_name ctors) m) (xi_recs i)) as [recs|] eqn:hr; [|discriminate].
    intros [= <-]. cbn [canon_decl_at xi_univs xi_type xi_name xi_nparams xi_nindices xi_recursive xi_ctors xi_recs].
    pose proof (canon_term_tfix _ _ _ _ hg hty) as hty'.
    rewrite (cenv_at_fix _ _ _ hce), (tfix_canon_term _ _ _ _ hh hty'), hp.
    pose proof (pi_names_canonical _ _ _ _ (proj1 hty') hp) as hpc.
    unfold names_of in hnd. cbn [xi_name xi_ctors xi_recs] in hnd. cbn [map] in hnd.
    inversion hnd as [|? ? _ hnd1]; subst. rewrite map_app in hnd1. apply NoDup_app_inv in hnd1 as (hndc & hndr & _).
    apply NoDup_name_key in hndc.
    rewrite omap_fix.
    2:{ apply omap_Forall2 in hc. apply Forall_forall. intros c' hin.
        destruct (Forall2_In_r _ _ _ _ hc hin) as (c & _ & hc'). now apply (canon_ctor_idem H H' ce params c). }
    assert (hrk : NoDup (map rec_key recs)).
    { rewrite map_map in hndr.
      assert (h2 : NoDup (map rec_key (sort_by (fun r => render_name (xrec_name r)) recs))).
      { apply (NoDup_map_inv (fun s => (MPfile [], s) : kername)). rewrite map_map. exact hndr. }
      eapply Permutation_NoDup; [|exact h2]. apply Permutation_map. apply sort_by_perm. }
    rewrite omap_fix.
    2:{ apply omap_Forall2 in hr. apply Forall_forall. intros r' hin.
        apply (Permutation_in r' (sort_by_perm _ recs)) in hin.
        destruct (Forall2_In_r _ _ _ _ hr hin) as (r & _ & hr'). now apply (canon_rec_idem H H' _ m r). }
    rewrite (sort_by_idem (fun r => render_name (xrec_name r)) recs hrk), canon_name_idem. reflexivity.
  - destruct (cenv_at (xq_univs q) m) as [ce|] eqn:hce; [|discriminate].
    pose proof (proj1 (cenv_at_good _ _ _ hce)) as hg.
    destruct (canon_term H ce (xq_type q)) as [ty|] eqn:hty; [|discriminate].
    intros [= <-]. cbn [canon_decl_at xq_univs xq_type xq_name xq_kind].
    rewrite (cenv_at_fix _ _ _ hce), (tfix_canon_term _ _ _ _ hh (canon_term_tfix _ _ _ _ hg hty)).
    now rewrite canon_name_idem.
Qed.

Lemma canon_decl_idem H H' d d' :
  heads_eq H H' -> NoDup (map name_key (names_of d')) ->
  canon_decl_at H 0 d = Some d' -> canon_decl_at H' 0 d' = Some d'.
Proof. apply canon_decl_idem_at. Qed.

(** *** Files *)

Definition head_keys (d : xdecl) : list kername :=
  match d with
  | XDInd i => map (fun n => name_key (canon_name n)) (xi_name i :: map xk_name (xi_ctors i))
  | XDQuot _ | XDConst _ => []
  end.

Lemma fold_add_mem (ns : list lean_name) s k :
  KernameSet.mem k (fold_left (fun s n => KernameSet.add (name_key (canon_name n)) s) ns s) = true <->
  KernameSet.mem k s = true \/ In k (map (fun n => name_key (canon_name n)) ns).
Proof.
  induction ns as [|n ns ih] in s |- *; cbn [fold_left map In]; [tauto|]. rewrite ih.
  rewrite !KernameSet.mem_spec, KernameSet.add_spec. intuition.
Qed.

Lemma heads_of_mem ds k : KernameSet.mem k (heads_of ds) = true <-> In k (flat_map head_keys ds).
Proof.
  unfold heads_of.
  enough (h : forall s, KernameSet.mem k (fold_left (fun s d => match d with
    | XDInd i => fold_left (fun s n => KernameSet.add (name_key (canon_name n)) s)
                   (xi_name i :: map xk_name (xi_ctors i)) s
    | XDQuot _ => s
    | XDConst _ => s
    end) ds s) = true <-> KernameSet.mem k s = true \/ In k (flat_map head_keys ds)).
  { rewrite h. rewrite KernameSetFact.empty_b. intuition discriminate. }
  induction ds as [|d ds ih]; intros s; cbn [fold_left flat_map]; [cbn; tauto|].
  rewrite ih, in_app_iff. destruct d as [c|i|q]; cbn [head_keys].
  - cbn [In]. tauto.
  - rewrite fold_add_mem. cbn [map In]. rewrite !KernameSet.mem_spec, KernameSet.add_spec.
    split; intros; intuition (subst; auto).
  - destruct (xq_kind q); cbn [In]; rewrite ?KernameSet.mem_spec, ?KernameSet.add_spec, <- ?KernameSet.mem_spec;
      intuition.
Qed.

Lemma head_keys_canon H m d d' : canon_decl_at H m d = Some d' -> head_keys d' = head_keys d.
Proof.
  destruct d as [c|i|q]; cbn [canon_decl_at].
  - destruct (cenv_at _ _); [|discriminate]. destruct (canon_term _ _ _); [|discriminate].
    destruct (match xc_body c with Some b => _ | None => _ end); [|discriminate]. now intros [= <-].
  - destruct (cenv_at _ _) as [ce|]; [|discriminate]. destruct (canon_term _ _ _) as [ty|]; [|discriminate].
    destruct (pi_names _ _) as [params|]; [|discriminate].
    destruct (omap (canon_ctor H ce params) (xi_ctors i)) as [ctors|] eqn:hc; [|discriminate].
    destruct (omap _ (xi_recs i)); [|discriminate].
    intros [= <-]. cbn [head_keys xi_name xi_ctors map].
    rewrite canon_name_idem. f_equal. apply omap_Forall2 in hc.
    induction hc as [|c c' cs cs' hcc _ ih]; cbn [map]; [reflexivity|]. rewrite ih. f_equal.
    unfold canon_ctor in hcc. destruct (canon_term _ _ _); [|discriminate]. destruct (rename_pis _ _); [|discriminate].
    injection hcc as <-. cbn [xk_name]. now rewrite canon_name_idem.
  - destruct (cenv_at _ _); [|discriminate]. destruct (canon_term _ _ _); [|discriminate].
    intros [= <-]. reflexivity.
Qed.

Lemma NoDup_flat_map_in {A B C} (g : B -> C) (f : A -> list B) l x :
  NoDup (map g (flat_map f l)) -> In x l -> NoDup (map g (f x)).
Proof.
  induction l as [|y l ih]; [easy|]. cbn [flat_map]. rewrite map_app. intros h [<-|hx].
  - now apply NoDup_app_inv in h as (h & _).
  - apply NoDup_app_inv in h as (_ & h & _). now apply ih.
Qed.

Lemma NoDup_decl_keys ds : NoDup (map name_key (all_names ds)) -> NoDup (map xdecl_key ds).
Proof.
  rewrite all_names_flat. intros h. apply (NoDup_map_inv (fun s => (MPfile [], s) : kername)).
  rewrite map_map. induction ds as [|d ds ih]; cbn [flat_map map] in *; [constructor|].
  assert (hd : exists rest, names_of d = xdecl_name d :: rest) by (destruct d; eexists; reflexivity).
  destruct hd as (rest & hd). rewrite hd in h. cbn [List.app map] in h. inversion h as [|? ? hn h']; subst.
  constructor.
  - intros hin. apply hn. apply in_map_iff in hin as (d' & e & hin).
    rewrite map_app, in_app_iff. right. apply in_map_iff. exists (xdecl_name d'). split; [exact e|].
    apply in_flat_map. exists d'. split; [exact hin|].
    destruct d'; cbn; now left.
  - apply ih. rewrite map_app in h'. now apply NoDup_app_inv in h' as (_ & h' & _).
Qed.

(** [canon_x], unfolded ([canon_x_at] may be defined through a helper:
    the equation holds by conversion). *)
Lemma canon_x_eq ds : canon_x ds =
  match omap (canon_decl_at (heads_of ds) 0) ds with
  | Some xs =>
    if names_unique (all_names xs) then
      if lean_readable (sort_by xdecl_key xs) then Some (sort_by xdecl_key xs) else None
    else None
  | None => None
  end.
Proof.
  unfold canon_x. change (canon_x_at 0 ds) with
    (match omap (canon_decl_at (heads_of ds) 0) ds with
     | Some xs => if names_unique (all_names xs) then Some (sort_by xdecl_key xs) else None
     | None => None
     end).
  destruct (omap _ ds); [|reflexivity]. now destruct (names_unique _).
Qed.

(** [canon_x] is idempotent. *)
Theorem canon_x_idem ds xs : canon_x ds = Some xs -> canon_x xs = Some xs.
Proof.
  rewrite canon_x_eq. destruct (omap (canon_decl_at (heads_of ds) 0) ds) as [xs0|] eqn:h0; [|discriminate].
  destruct (names_unique (all_names xs0)) eqn:hu; [|discriminate].
  destruct (lean_readable (sort_by xdecl_key xs0)) eqn:hrd; [|discriminate].
  intros [= <-]. apply names_unique_spec in hu.
  pose proof (sort_by_perm xdecl_key xs0) as hp.
  apply omap_Forall2 in h0.
  assert (hheads : heads_eq (heads_of ds) (heads_of (sort_by xdecl_key xs0))).
  { intros k. apply Bool.eq_iff_eq_true. rewrite !heads_of_mem. split; intros hin.
    - apply in_flat_map in hin as (d & hd & hk). apply in_flat_map.
      destruct (Forall2_In_l _ _ _ _ h0 hd) as (d' & hd' & e). exists d'.
      split; [apply (Permutation_in d' (Permutation_sym hp) hd')|]. now rewrite (head_keys_canon _ _ _ _ e).
    - apply in_flat_map in hin as (d' & hd' & hk). apply in_flat_map.
      apply (Permutation_in d' hp) in hd'.
      destruct (Forall2_In_r _ _ _ _ h0 hd') as (d & hd & e). exists d.
      split; [exact hd|]. now rewrite <- (head_keys_canon _ _ _ _ e). }
  rewrite canon_x_eq, omap_fix.
  2:{ apply Forall_forall. intros d' hd'. apply (Permutation_in d' hp) in hd'.
      destruct (Forall2_In_r _ _ _ _ h0 hd') as (d & _ & e).
      apply (canon_decl_idem (heads_of ds) _ d); [exact hheads| |exact e].
      rewrite all_names_flat in hu. exact (NoDup_flat_map_in _ _ _ _ hu hd'). }
  assert (hu' : names_unique (all_names (sort_by xdecl_key xs0)) = true).
  { apply names_unique_spec. eapply Permutation_NoDup; [|exact hu]. apply Permutation_map.
    rewrite !all_names_flat. apply Permutation_flat_map. now symmetry. }
  rewrite hu'. rewrite sort_by_idem; [now rewrite hrd|]. now apply NoDup_decl_keys.
Qed.

(** The literal chains are fixed by [canon_expr]. *)
Corollary nat_chain_fixed ce k : canon_expr ce (nat_chain k) = Some (nat_chain k).
Proof. apply cfix_canon, cfix_nat_chain. Qed.

(** ** The normal form is read back *)

Lemma decimal_digits_valid s acc n : decimal_digits s acc = Some n -> all_digits s = true.
Proof.
 induction s as [|byte rest ih] in acc,n |- *;cbn [decimal_digits all_digits];intros accepted;[reflexivity|].
 destruct (is_digit byte) eqn:digit;[|discriminate]. cbn.
 exact (ih _ _ accepted).
Qed.
Lemma decimal_value_valid s n : decimal_value s = Some n -> is_decimal s = true.
Proof.
 destruct s;cbn [decimal_value is_decimal];[discriminate|].
 apply decimal_digits_valid.
Qed.
Lemma cfix_lits ce e : cfix ce e -> lits_ok e.
Proof.
 induction e; cbn [cfix lits_ok]; try solve [intuition].
 intros [n ->]. eapply decimal_value_valid;apply decimal_value_of_N.
Qed.

Lemma has_dup_NoDup ns : NoDup ns -> has_dup ns = false.
Proof.
  induction 1 as [|n ns hn _ ih]; [reflexivity|]. cbn [has_dup]. rewrite ih, Bool.orb_false_r.
  destruct (existsb (name_eqb n) ns) eqn:e; [|reflexivity]. apply existsb_exists in e as (m & hm & e).
  apply name_eqb_eq in e. subst m. contradiction.
Qed.

Lemma ce_good_has_dup ce : ce_good ce -> has_dup (ce_canon ce) = false.
Proof. intros [h _]. apply has_dup_NoDup, NoDup_name_key, h. Qed.

Lemma canon_term_lits H ce e t : ce_good ce -> canon_term H ce e = Some t -> lits_ok t.
Proof. intros hg h. eapply cfix_lits, proj1, canon_term_tfix; eauto. Qed.

(** What [canon_decl_at] guarantees of [resolve]'s checks, besides names
    and arities. *)
(** The names and arities of quotient primitives, as [resolve] checks
    them. *)
Definition quot_ok (d : xdecl) : Prop :=
  match d with
  | XDQuot q =>
    xq_name q = NStr "Quot" :: fst (quot_shape (xq_kind q)) /\ List.length (xq_univs q) = snd (quot_shape (xq_kind q))
  | _ => True
  end.

Lemma canon_decl_shape H d d' :
  quot_ok d -> canon_decl_at H 0 d = Some d' -> rec_names_ok d' = true -> resolve_shape d' = true.
Proof.
  intros hq. destruct d as [c|i|q]; cbn [canon_decl_at].
  - destruct (cenv_at _ _); [|discriminate]. destruct (canon_term _ _ _); [|discriminate].
    destruct (match xc_body c with Some b => _ | None => _ end); [|discriminate]. now intros [= <-].
  - destruct (cenv_at _ _); [|discriminate]. destruct (canon_term _ _ _); [|discriminate].
    destruct (pi_names _ _); [|discriminate]. destruct (omap _ (xi_ctors i)); [|discriminate].
    destruct (omap _ (xi_recs i)) as [recs|]; [|discriminate]. now intros [= <-].
  - destruct (cenv_at (xq_univs q) 0) as [ce|] eqn:hce; [|discriminate].
    destruct (canon_term _ _ _); [|discriminate].
    intros [= <-] _. cbn [resolve_shape xq_kind xq_name xq_univs]. destruct hq as [hg1 hg2].
    destruct (quot_shape (xq_kind q)) as [suffix arity] eqn:hqs. cbn [fst snd] in hg1, hg2.
    pose proof (canon_quot_name (xq_kind q)) as e. rewrite hqs in e. cbn [fst] in e.
    rewrite hg1, e, (proj2 (name_eqb_eq _ _) eq_refl), (cenv_at_0_canon _ _ hce), length_map, hg2.
    apply Nat.eqb_refl.
Qed.

Lemma canon_decl_ok H d d' : quot_ok d -> canon_decl_at H 0 d = Some d' -> rec_names_ok d' = true -> decl_ok d'.
Proof.
  intros hq h hrn. split; [exact (canon_decl_shape _ _ _ hq h hrn)|]. clear hrn. destruct d as [c|i|q]; cbn [canon_decl_at] in h.
  - destruct (cenv_at (xc_univs c) 0) as [ce|] eqn:hce; [|discriminate].
    pose proof (proj1 (cenv_at_good _ _ _ hce)) as hg.
    destruct (canon_term H ce (xc_type c)) as [ty|] eqn:hty; [|discriminate].
    destruct (match xc_body c with Some b => _ | None => _ end) as [body|] eqn:hb; [|discriminate].
    injection h as <-. cbn [xc_univs xc_type xc_body xc_theorem xc_irreducible xc_opaque].
    split; [now apply ce_good_has_dup|]. split; [eapply canon_term_lits; eauto|].
    split.
    + destruct (xc_body c) as [b|]; [|now injection hb as <-].
      destruct (canon_term H ce b) as [b'|] eqn:hb'; [|discriminate]. injection hb as <-.
      eapply canon_term_lits; eauto.
    + split; [reflexivity|]. split; [reflexivity|]. intros [bad|missing]; [discriminate|].
      cbn [xc_hints]. rewrite missing. reflexivity.
  - destruct (cenv_at (xi_univs i) 0) as [ce|] eqn:hce; [|discriminate].
    pose proof (proj1 (cenv_at_good _ _ _ hce)) as hg.
    destruct (canon_term H ce (xi_type i)) as [ty|] eqn:hty; [|discriminate].
    destruct (pi_names (xi_nparams i) ty) as [params|] eqn:hp; [|discriminate].
    destruct (omap (canon_ctor H ce params) (xi_ctors i)) as [ctors|] eqn:hc; [|discriminate].
    destruct (omap (canon_rec_at H (map xk_name ctors) 0) (xi_recs i)) as [recs|] eqn:hr; [|discriminate].
    injection h as <-. cbn [xi_univs xi_type xi_ctors xi_recs].
    pose proof (canon_term_tfix _ _ _ _ hg hty) as hty'.
    pose proof (pi_names_canonical _ _ _ _ (proj1 hty') hp) as hpc.
    split; [now apply ce_good_has_dup|]. split; [exact (cfix_lits _ _ (proj1 hty'))|]. split.
    + apply Forall_forall. intros c' hin. apply omap_Forall2 in hc.
      destruct (Forall2_In_r _ _ _ _ hc hin) as (c & _ & hcc). unfold canon_ctor in hcc.
      destruct (canon_term H ce (xk_type c)) as [t0|] eqn:e0; [|discriminate].
      destruct (rename_pis params t0) as [t1|] eqn:e1; [|discriminate]. injection hcc as <-. cbn [xk_type].
      exact (cfix_lits _ _ (proj1 (rename_tfix _ _ _ _ _ hpc (canon_term_tfix _ _ _ _ hg e0) e1))).
    + apply Forall_forall. intros r' hin. apply (Permutation_in r' (sort_by_perm _ recs)) in hin.
      apply omap_Forall2 in hr. destruct (Forall2_In_r _ _ _ _ hr hin) as (r & _ & hrr).
      unfold canon_rec_at in hrr.
      destruct (cenv_at (xrec_univs r) 0) as [cer|] eqn:hcer; [|discriminate].
      pose proof (proj1 (cenv_at_good _ _ _ hcer)) as hgr.
      destruct (canon_term H cer (xrec_type r)) as [tyr|] eqn:htyr; [|discriminate].
      destruct (omap _ (xrec_rules r)) as [rules0|] eqn:hr0; [|discriminate].
      destruct (order_rules _ rules0) as [rules|] eqn:hord; [|discriminate].
      injection hrr as <-. cbn [xrec_univs xrec_type xrec_rules].
      split; [now apply ce_good_has_dup|]. split; [eapply canon_term_lits; eauto|].
      apply Forall_forall. intros q hqq. destruct (order_rules_spec _ _ _ hord) as [_ hin'].
      eapply Forall_forall in hin'; [|exact hqq]. apply omap_Forall2 in hr0.
      destruct (Forall2_In_r _ _ _ _ hr0 hin') as (q0 & _ & hq0).
      destruct (canon_term H cer (xru_rhs q0)) as [rhs|] eqn:hrhs; [|discriminate]. injection hq0 as <-.
      eapply canon_term_lits; eauto.
  - destruct (cenv_at (xq_univs q) 0) as [ce|] eqn:hce; [|discriminate].
    pose proof (proj1 (cenv_at_good _ _ _ hce)) as hg.
    destruct (canon_term H ce (xq_type q)) as [ty|] eqn:hty; [|discriminate].
    injection h as <-. cbn [xq_univs xq_type].
    split; [now apply ce_good_has_dup|eapply canon_term_lits; eauto].
Qed.

(** The normal form of a file satisfies the checks of [resolve]. *)
Theorem canon_x_resolvable ds xs : Forall quot_ok ds -> canon_x ds = Some xs -> resolvable xs.
Proof.
  intros hq. rewrite canon_x_eq. destruct (omap (canon_decl_at (heads_of ds) 0) ds) as [xs0|] eqn:h0; [|discriminate].
  destruct (names_unique (all_names xs0)) eqn:hu; [|discriminate].
  destruct (lean_readable (sort_by xdecl_key xs0)) eqn:hrd; [|discriminate].
  intros [= <-]. unfold lean_readable in hrd. apply andb_prop in hrd as [hrn hrs].
  pose proof (sort_by_perm xdecl_key xs0) as hp. apply omap_Forall2 in h0. split.
  - apply Forall_forall. intros d' hd'. pose proof (proj1 (forallb_forall _ _) hrs d' hd') as hd2.
    apply (Permutation_in d' hp) in hd'.
    destruct (Forall2_In_r _ _ _ _ h0 hd') as (d & hd & e).
    exact (canon_decl_ok _ _ _ (proj1 (Forall_forall _ _) hq d hd) e hd2).
  - now apply names_unique_spec.
Qed.

(** [resolve] reads [lfile_of] of the normal form of a list with
    well-formed quotient primitives back. *)
Theorem resolve_lfile_of_quot ds xs : Forall quot_ok ds -> canon_x ds = Some xs -> resolve (lfile_of xs) = IOk xs.
Proof. intros hq h. apply resolve_lfile_of_gen. exact (canon_x_resolvable ds xs hq h). Qed.

(** What [resolve] reads has well-formed quotient primitives. *)
Lemma reserve_decls st n st' : reserve st n = IOk st' -> rs_decls st' = rs_decls st.
Proof.
  unfold reserve.
  destruct (KernameSet.mem _ _); [discriminate|]. now intros [= <-].
Qed.

Local Ltac ibind_steps :=
  repeat match goal with
  | h : ibind ?m _ = IOk _ |- _ =>
    let e := fresh "e" in destruct m eqn:e; cbn [ibind] in h; try discriminate h
  | h : (if ?b then _ else _) = IOk _ |- _ =>
    let e := fresh "e" in destruct b eqn:e; try discriminate h
  | h : (let '(_, _) := ?p in _) = IOk _ |- _ => destruct p
  | h : match ?o with Some _ => _ | None => _ end = IOk _ |- _ => destruct o
  end.

Lemma r_ctors_decls iname i cs : forall st acc idx st' acc',
  r_ctors iname i (st, acc) cs idx = IOk (st', acc') -> rs_decls st' = rs_decls st.
Proof.
  induction cs as [|c cs ih]; intros st acc idx st' acc' h; cbn [r_ctors] in h; [now injection h as <- _|].
  destruct (r_ctor iname i (st, acc) c idx) as [[st1 acc1]| |] eqn:e; cbn [ibind] in h; try discriminate.
  rewrite (ih _ _ _ _ _ h). clear h. unfold r_ctor in e. ibind_steps. injection e as <- _.
  eapply reserve_decls; eassumption.
Qed.

Lemma r_recs_decls iname rs : forall st acc st' acc',
  r_recs iname (st, acc) rs = IOk (st', acc') -> rs_decls st' = rs_decls st.
Proof.
  induction rs as [|r rs ih]; intros st acc st' acc' h; cbn [r_recs] in h; [now injection h as <- _|].
  destruct (r_rec iname (st, acc) r) as [[st1 acc1]| |] eqn:e; cbn [ibind] in h; try discriminate.
  rewrite (ih _ _ _ _ h). clear h. unfold r_rec in e. ibind_steps. injection e as <- _.
  eapply reserve_decls; eassumption.
Qed.

Lemma r_nested_recs_decls rs : forall st acc st' acc',
  r_nested_recs (st, acc) rs = IOk (st', acc') -> rs_decls st' = rs_decls st.
Proof.
  induction rs as [|r rs ih]; intros st acc st' acc' h; cbn [r_nested_recs] in h; [now injection h as <- _|].
  destruct (r_nested_rec (st, acc) r) as [[st1 acc1]| |] eqn:e; cbn [ibind] in h; try discriminate.
  rewrite (ih _ _ _ _ h). clear h. unfold r_nested_rec in e. ibind_steps. injection e as <- _.
  eapply reserve_decls; eassumption.
Qed.

Lemma r_nested_inductive_quot_ok st i cs rs st' :
  r_nested_inductive st i cs rs = IOk st' -> Forall quot_ok (rs_decls st) -> Forall quot_ok (rs_decls st').
Proof.
  intros h hst. unfold r_nested_inductive in h. ibind_steps. injection h as <-.
  cbn [rs_decls LeanTranslate.push_decl]. constructor; [exact I|].
  repeat match goal with
  | e : reserve _ _ = IOk _ |- _ => rewrite (reserve_decls _ _ _ e); clear e
  | e : r_nested_recs _ _ = IOk _ |- _ => rewrite (r_nested_recs_decls _ _ _ _ _ e); clear e
  | e : r_ctors _ _ _ _ _ = IOk _ |- _ => rewrite (r_ctors_decls _ _ _ _ _ _ _ _ e); clear e
  | e : IOk _ = IOk _ |- _ => injection e as e; subst
  end; assumption.
Qed.

Lemma r_decl_quot_ok st d st' : r_decl st d = IOk st' -> Forall quot_ok (rs_decls st) -> Forall quot_ok (rs_decls st').
Proof.
  intros h hst. destruct d as [a|df|t|o|q|types ctors recs]; cbn [r_decl] in h.
  1-4: unfold r_constant in h; ibind_steps; injection h as <-; cbn [rs_decls LeanTranslate.push_decl];
    constructor; [exact I|]; erewrite reserve_decls; eassumption.
  - unfold r_quot in h. destruct (quot_shape (q_kind q)) as [suffix arity] eqn:hqs. ibind_steps.
    injection h as <-. cbn [rs_decls LeanTranslate.push_decl]. constructor; [|erewrite reserve_decls; eassumption].
    cbn [quot_ok xq_name xq_kind xq_univs]. rewrite hqs. cbn [fst snd].
    repeat match goal with h : negb _ = false |- _ => apply Bool.negb_false_iff in h end.
    split; [apply name_eqb_eq|apply Nat.eqb_eq]; assumption.
  - unfold r_inductive in h. ibind_steps; try (eapply r_nested_inductive_quot_ok; eassumption); injection h as <-; cbn [rs_decls LeanTranslate.push_decl];
    (constructor; [exact I|]);
    repeat match goal with
    | e : reserve _ _ = IOk _ |- _ => rewrite (reserve_decls _ _ _ e); clear e
    | e : r_recs _ _ _ = IOk _ |- _ => rewrite (r_recs_decls _ _ _ _ _ _ e); clear e
    | e : r_ctors _ _ _ _ _ = IOk _ |- _ => rewrite (r_ctors_decls _ _ _ _ _ _ _ _ e); clear e
    | e : IOk _ = IOk _ |- _ => injection e as e; subst
    end; assumption.
Qed.

Lemma resolve_quot_ok f ds : resolve f = IOk ds -> Forall quot_ok ds.
Proof.
  unfold resolve. destruct (r_lines (rs_start (lf_meta f)) (lf_lines f)) as [st| |] eqn:e; cbn [ibind]; try discriminate.
  intros [= <-]. apply Forall_rev.
  enough (h : forall ls st0 st, r_lines st0 ls = IOk st -> Forall quot_ok (rs_decls st0) -> Forall quot_ok (rs_decls st))
    by (apply (h _ _ _ e); unfold rs_start;
        destruct (ExportMeta.meta_format (lf_meta f)) as [fmt|]; [destruct (ExportMeta.format_version fmt) as [v|];
        [destruct (String.eqb v "3.2.0")|]|]; repeat constructor).
  induction ls as [|l ls ih]; intros st0 st1 h hst; cbn [r_lines] in h; [now injection h as <-|].
  destruct (r_line st0 l) as [st2| |] eqn:el; cbn [ibind] in h; try discriminate.
  apply (ih _ _ h). destruct l; cbn [r_line] in el; [| | |exact (r_decl_quot_ok _ _ _ el hst)];
    ibind_steps; injection el as <-; exact hst.
Qed.

(** [resolve] reads [lfile_of] of the normal form of what it read back. *)
Theorem resolve_lfile_of f ds xs : resolve f = IOk ds -> canon_x ds = Some xs -> resolve (lfile_of xs) = IOk xs.
Proof. intros hr h. exact (resolve_lfile_of_quot ds xs (resolve_quot_ok f ds hr) h). Qed.

(** ** [norm_lean] is idempotent *)

Lemma norm_lean_lfile_of f ds xs : resolve f = IOk ds -> canon_x ds = Some xs -> norm_lean (lfile_of xs) = lfile_of xs.
Proof.
  intros hr h. unfold norm_lean. rewrite (resolve_lfile_of f ds xs hr h), (canon_x_idem ds xs h). reflexivity.
Qed.

(** A file has a normal form, or its normal form is the sentinel
    [no_normal_form]. *)
Lemma norm_lean_cases f :
  norm_lean f = no_normal_form \/
  exists ds xs, resolve f = IOk ds /\ canon_x ds = Some xs /\ norm_lean f = lfile_of xs.
Proof.
  unfold norm_lean. destruct (resolve f) as [ds| |]; [|now left|now left].
  destruct (canon_x ds) as [xs|] eqn:h; [|now left]. right. exists ds, xs. split; [reflexivity|].
  split; [exact h|reflexivity].
Qed.

(** The normal form of a file that has one is a normal form: a file
    that [resolve] reads back to a fixpoint of [canon_x], and of
    [norm_lean]. *)
Theorem norm_lean_resolve f : norm_lean f <> no_normal_form ->
  exists xs, norm_lean f = lfile_of xs /\ resolve (norm_lean f) = IOk xs /\ canon_x xs = Some xs.
Proof.
  intros hn. destruct (norm_lean_cases f) as [e|(ds & xs & hr & h & e)]; [contradiction|].
  exists xs. rewrite e. split; [reflexivity|]. split; [exact (resolve_lfile_of f ds xs hr h)|exact (canon_x_idem ds xs h)].
Qed.

Theorem norm_lean_idem f : norm_lean f <> no_normal_form -> norm_lean (norm_lean f) = norm_lean f.
Proof.
  intros hn. destruct (norm_lean_cases f) as [e|(ds & xs & hr & h & e)]; [contradiction|].
  rewrite e. exact (norm_lean_lfile_of f ds xs hr h).
Qed.

(** The sentinel itself is not a fixpoint (its normal form is the empty
    file), but no file with a normal form has it as its normal form. *)
Example norm_lean_no_normal_form : norm_lean no_normal_form = lfile_of [].
Proof. reflexivity. Qed.
