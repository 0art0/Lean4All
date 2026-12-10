(* Distributed under the terms of the MIT license. *)
(** * Run 166: capture permutations of born keys (computational part)

    A key added by the born pass may have copies whose captures come in
    another order than the captures of the key in the table
    ([mvp_bcaps]).  [born_pmatch] matches the capture types of the first
    copy against the table ones (stable, first unused match); the result
    [pm] reads: the capture at new position [p] is the old capture
    [nth p pm].  [born_pokb] checks that [pm] is a permutation of
    [0 .. m-1]; [born_pinv] is its inverse and [born_rho] the induced
    renaming of the capture variables (de Bruijn, innermost capture
    last).  Pure list facts only; no axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpBorn.

Fixpoint born_pfind (t : term) (capT : list term) (used : list nat) (i : nat) : option nat :=
  match capT with
  | [] => None
  | c :: capT => if c == t then if existsb (Nat.eqb i) used then born_pfind t capT used (S i) else Some i
                 else born_pfind t capT used (S i)
  end.

Fixpoint born_pmatch (ctl capT : list term) (used : list nat) : option (list nat) :=
  match ctl with
  | [] => Some []
  | t :: ctl =>
    match born_pfind t capT used 0 with
    | Some i => option_map (cons i) (born_pmatch ctl capT (used ++ [i]))
    | None => None
    end
  end.

Fixpoint born_pnodup (l : list nat) : bool :=
  match l with [] => true | x :: l => if existsb (Nat.eqb x) l then false else born_pnodup l end.

Definition born_pidb (pm : list nat) : bool := pm == seq 0 #|pm|.

Definition born_pokb (m : nat) (pm : list nat) : bool :=
  if #|pm| =? m then if forallb (fun i => i <? m) pm then if born_pnodup pm then
    forallb (fun i => existsb (Nat.eqb i) pm) (seq 0 m) else false else false else false.

Fixpoint born_ppos (j : nat) (l : list nat) : nat :=
  match l with [] => 0 | x :: l => if Nat.eqb j x then 0 else S (born_ppos j l) end.

Definition born_pinv (pm : list nat) (i : nat) : nat := born_ppos i pm.

Definition born_rho (pm : list nat) (i : nat) : nat :=
  if i <? #|pm| then #|pm| - 1 - born_pinv pm (#|pm| - 1 - i) else i.

Definition born_permute {A} (d : A) (pm : list nat) (l : list A) : list A :=
  map (fun p => nth p l d) pm ++ skipn #|pm| l.

(** ** Facts *)
Section Facts.
Context (m : nat) (pm : list nat) (ok : born_pokb m pm = true).

Lemma born_pokb_split : [/\ #|pm| = m, forall i, In i pm -> i < m, born_pnodup pm = true &
  forall i, i < m -> In i pm].
Proof.
  move: ok. rw /born_pokb.
  destruct (Nat.eqb_spec #|pm| m) as [e|]; [|discriminate].
  destruct (forallb _ pm) eqn:h1; [|discriminate].
  destruct (born_pnodup pm) eqn:h2; [|discriminate].
  move/forallb_forall => h3. split; [exact e| |reflexivity|].
  - intros i hi. move: h1 => /forallb_forall /(_ _ hi). by move/Nat.ltb_lt.
  - intros i hi. have := h3 i (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) hi)).
    move/existsb_exists => [x [hx e']]. move/Nat.eqb_eq: e' => ->. exact hx.
Qed.

Lemma born_pnodup_nth l : born_pnodup l = true -> forall a b x, nth_error l a = Some x -> nth_error l b = Some x -> a = b.
Proof.
  induction l as [|y l IH]; cbn; intros h a b x ha hb; [destruct a; discriminate|].
  move: h. destruct (existsb (Nat.eqb y) l) eqn:hy; [discriminate|]. intros h.
  destruct a as [|a], b as [|b]; cbn in ha, hb; try reflexivity.
  - injection ha as ->. exfalso. move: hy => /negP; apply. apply/existsb_exists. exists x.
    split; [exact (nth_error_In _ _ hb)|by apply/Nat.eqb_eq].
  - injection hb as ->. exfalso. move: hy => /negP; apply. apply/existsb_exists. exists x.
    split; [exact (nth_error_In _ _ ha)|by apply/Nat.eqb_eq].
  - f_equal. exact (IH h _ _ _ ha hb).
Qed.

Lemma born_ppos_spec j l : In j l -> born_ppos j l < #|l| /\ nth_error l (born_ppos j l) = Some j.
Proof.
  induction l as [|x l IH]; cbn; [intros []|]. intros hj.
  destruct (Nat.eqb_spec j x) as [->|ne]; [split; [lia|reflexivity]|].
  destruct hj as [->|hj]; [contradiction|]. destruct (IH hj) as [h1 h2]. split; [lia|exact h2].
Qed.

Lemma born_pm_lt p : p < m -> nth p pm 0 < m.
Proof.
  intros hp. have [e hb _ _] := born_pokb_split. apply hb, nth_In. lia.
Qed.

Lemma born_pinv_lt i : i < m -> born_pinv pm i < m.
Proof.
  intros hi. have [e _ _ hs] := born_pokb_split. rw -e. exact (proj1 (born_ppos_spec _ _ (hs i hi))).
Qed.

Lemma born_pm_pinv i : i < m -> nth (born_pinv pm i) pm 0 = i.
Proof.
  intros hi. have [_ _ _ hs] := born_pokb_split.
  have h := proj2 (born_ppos_spec _ _ (hs i hi)). exact (nth_error_nth _ _ _ h).
Qed.

Lemma born_pinv_pm p : p < m -> born_pinv pm (nth p pm 0) = p.
Proof.
  intros hp. have [e hb hnd hs] := born_pokb_split.
  have hl : nth p pm 0 < m by apply born_pm_lt.
  have h := proj2 (born_ppos_spec _ _ (hs _ hl)).
  have h' : nth_error pm p = Some (nth p pm 0) by apply nth_error_nth'; lia.
  exact (born_pnodup_nth _ hnd _ _ _ h h').
Qed.

Lemma born_rho_lt i : i < m -> born_rho pm i < m.
Proof.
  intros hi. have [e _ _ _] := born_pokb_split. rw /born_rho e. destruct (Nat.ltb_spec i m); lia.
Qed.

Lemma born_rho_ge i : m <= i -> born_rho pm i = i.
Proof.
  intros hi. have [e _ _ _] := born_pokb_split. rw /born_rho e. destruct (Nat.ltb_spec i m); [lia|reflexivity].
Qed.

Lemma born_nth_mseq {A} (f : nat -> A) (d : A) k n : n < k -> nth n (map f (seq 0 k)) d = f n.
Proof.
  intros hn. rw (nth_indep (map f (seq 0 k)) d (f 0)); [rw length_map length_seq; exact hn|].
  rw map_nth seq_nth; [exact hn|]. reflexivity.
Qed.

(** The renaming reads the old capture of a new list: position [i]
    from the end of the old list is position [born_rho i] from the end
    of the new one. *)
Lemma born_rho_nth {A} (d : A) (cs : list A) i : #|cs| = m -> i < m ->
  nth (born_rho pm i) (List.rev cs) d = nth i (List.rev (map (fun i => nth (born_pinv pm i) cs d) (seq 0 m))) d.
Proof.
  intros hl hi. have [e _ _ _] := born_pokb_split.
  have hlt := born_pinv_lt (m - 1 - i) ltac:(lia).
  rw /born_rho e. destruct (Nat.ltb_spec i m) as [_|]; [|lia].
  rw (rev_nth cs d); [lia|]. rw (rev_nth (map (fun i => nth (born_pinv pm i) cs d) (seq 0 m)) d);
    [rw length_map length_seq; lia|].
  rw length_map length_seq hl born_nth_mseq; [lia|]. replace (m - S i) with (m - 1 - i) by lia. f_equal; lia.
Qed.

Lemma born_unperm_permute {A} (d : A) (cs0 : list A) : #|cs0| = m ->
  map (fun i => nth (born_pinv pm i) (map (fun p => nth (nth p pm 0) cs0 d) (seq 0 m)) d) (seq 0 m) = cs0.
Proof.
  intros hl. apply (nth_ext _ _ d d); [rw length_map length_seq; lia|].
  intros n hn. rw length_map length_seq in hn.
  have hlt := born_pinv_lt n hn.
  rw born_nth_mseq; [exact hn|]. rw born_nth_mseq; [exact hlt|]. by rw born_pm_pinv.
Qed.

Lemma born_permute_app {A} (d d' : A) (cs0 Is : list A) : #|cs0| = m ->
  born_permute d pm (cs0 ++ Is) = map (fun p => nth (nth p pm 0) cs0 d') (seq 0 m) ++ Is.
Proof.
  intros hl. have [e _ _ _] := born_pokb_split. rw /born_permute e skipn_app hl Nat.sub_diag skipn_all2; [lia|].
  rw app_nil_l. f_equal.
  apply (nth_ext _ _ d d); [rw !length_map length_seq; lia|].
  intros n hn. rw length_map e in hn.
  rw (nth_indep (map (fun p => nth p (cs0 ++ Is) d) pm) d (nth 0 (cs0 ++ Is) d)); [rw length_map; lia|].
  rw map_nth born_nth_mseq; [lia|].
  have hlt := born_pm_lt n hn.
  rw app_nth1; [lia|]. apply nth_indep. lia.
Qed.

Lemma born_permute_map {A B} (f : A -> B) (d : A) (l : list A) :
  map f (born_permute d pm l) = born_permute (f d) pm (map f l).
Proof.
  rw /born_permute map_app map_map skipn_map. f_equal. apply map_ext. intros p. by rw map_nth.
Qed.

Lemma born_permute_in {A} (d : A) (l : list A) x : #|l| >= m -> In x l -> In x (born_permute d pm l).
Proof.
  intros hl hx. have [e _ _ hs] := born_pokb_split.
  destruct (In_nth _ _ d hx) as [n [hn <-]].
  rw /born_permute. apply in_or_app. destruct (Nat.ltb_spec n m) as [lt|ge].
  - left. apply in_map_iff. exists n. split; [reflexivity|]. exact (hs n lt).
  - right. rw e. replace (nth n l d) with (nth (n - m) (skipn m l) d) by (rw nth_skipn; f_equal; lia).
    apply nth_In. rw length_skipn. lia.
Qed.
End Facts.

(** ** The computed permutation of a key of a table

    [pk] are the protected keys (the keys the top translation refers to,
    [mvp_keys_k_ix]); their captures keep the table order.  Otherwise the
    capture types of the first constructor of the first copy of [k] in
    the target block [mt] are matched against the table capture types;
    only a valid non-identity permutation is returned. *)
Definition born_kperm (Σ : global_declarations) (md mt : mutual_inductive_body) (T : mvp_btab)
  (pk : list mvp_key) (k : mvp_key) : option (list nat) :=
  let capT := map nb_type (mvp_bcaps T k) in
  let m := #|capT| in
  if existsb (fun k0 => k0 == k) pk then None else
  if m <=? 1 then None else
  match nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + mvp_base_in Σ (mvp_bkeys T) k) with
  | Some b =>
    match b.(ind_ctors) with
    | c :: _ =>
      match born_pmatch (map decl_type (firstn m (List.rev c.(cstr_args)))) capT [] with
      | Some pm => if born_pokb m pm then if born_pidb pm then None else Some pm else None
      | None => None
      end
    | [] => None
    end
  | None => None
  end.

Lemma born_kperm_pk Σ md mt T pk k : In k pk -> born_kperm Σ md mt T pk k = None.
Proof.
  intros h. rw /born_kperm.
  have -> : existsb (fun k0 => k0 == k) pk = true.
  { apply existsb_exists. exists k. split; [exact h|apply eqb_refl]. }
  reflexivity.
Qed.
