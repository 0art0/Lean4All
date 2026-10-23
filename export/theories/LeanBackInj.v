(* Distributed under the terms of the MIT license. *)
(** * Lean back-translation: injectivity at the level of environments

    The Lean read-back ([LeanBack.back_lean]) of two checked environments
    [Σ] and [Σ'] for the same Lean input [f] succeeds with the same file
    only if the environments are the same up to the erasure of
    [LeanErase]:

    - [lean_back_inj]: two declarations of [norm_template Σ] and
      [norm_template Σ'] whose kernel names are equal after [canon_kn]
      are equal after [erase_decl] (constants, recursors, inductive
      blocks, quotient certificates: [erase_const], [erase_rec],
      [erase_ind], [erase_cert]) at the same universe parameters and
      mask: those that [back_entry] reads both at ([decl_env], the mask
      of the kernel name and the universe parameters of the declaration
      of its name at mask 0), distinct after [canon_name];
    - [lean_back_cover]: every declaration of [norm_template Σ] whose
      kernel name decodes ([decode_kn]) at mask 0, other than a quotient
      primitive ([quot_fixed]), has one of the same name (after
      [canon_kn]) in [norm_template Σ'].

    Left out: the [Quot] block and the constants [Quot.lift] and
    [Quot.ind] ([quot_fixed]: compared with fixed terms, up to relevance
    and [norm_term], not read), and the constructor-parameter
    certificates (their information is inlined into the constructor
    types that [erase_ind] keeps; they are inert otherwise).
    [lean_back_cover] is for mask 0 only, and leaves out the kernel names
    that do not decode (the quotient certificates and the
    constructor-parameter certificates): a specialisation at a mask
    [m <> 0] that no term refers to may be present in one environment and
    absent in the other.

    The proof rests on the run-time checks of [LeanBack]:
    references and specialisations have the kind of the declaration they
    name, every reading is its own normal form, the result is
    structurally the normal form of the input, the kernel names are
    distinct.  Then a name of the read-back has one class
    ([has_class_unique]: a constant, a recursor, an inductive or the
    [j]-th constructor of an inductive), every reference resolves to
    the declaration of its class ([ref_has_class]), so the two
    environments resolve names alike ([heads_agree_of_back], the
    hypothesis of [LeanErase.lean_of_term_inj]); a declaration at mask 0
    is its reading in the read-back, and one at a mask [m <> 0] is
    pinned to the input's declaration at [m] ([gen_reading],
    [cert_reading]); a block refers to itself at its own instance
    ([own_reference], the hypothesis of [back_ind_inj]).

    Main results: [lean_back_inj], [lean_back_cover],
    [heads_agree_of_back], [own_reference]. *)
From Stdlib Require Import List NArith Bool Lia.
From MetaRocq.Utils Require Import utils bytestring ByteCompare ByteCompareSpec.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec ExportJsonEnv TemplateContract LeanAst LeanQuotient
  LeanTranslate LeanNorm LeanBack LeanErase.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope list_scope.

Set Default Goal Selector "!".

(** ** Lists *)

Lemma NoDup_app_disj {A} (l1 l2 : list A) x : NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|a l1 ih]; cbn; [intros _ []|].
  intros h [<-|hx] hx2; inversion h as [|? ? hn hnd]; subst.
  - apply hn. apply in_app_iff. now right.
  - exact (ih hnd hx hx2).
Qed.

(** In a list of declarations whose names are distinct, a name belongs
    to one declaration. *)
Lemma NoDup_flat_map_in {A B} (f : A -> list B) l a b x :
  NoDup (flat_map f l) -> In a l -> In b l -> In x (f a) -> In x (f b) -> a = b.
Proof.
  induction l as [|c l ih]; cbn; [intros _ []|].
  intros hnd ha hb hxa hxb.
  pose proof (NoDup_app_remove_l _ _ hnd) as h2.
  destruct ha as [<-|ha], hb as [<-|hb]; [reflexivity| | |exact (ih h2 ha hb hxa hxb)].
  - exfalso. apply (NoDup_app_disj _ _ x hnd hxa). apply in_flat_map. now exists b.
  - exfalso. apply (NoDup_app_disj _ _ x hnd hxb). apply in_flat_map. now exists a.
Qed.

Lemma NoDup_map_in_inj {A B} (f : A -> B) l a b : NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  induction l as [|c l ih]; cbn; [intros _ []|]. intros hnd ha hb e. inversion hnd as [|? ? hn hnd']; subst.
  destruct ha as [<-|ha], hb as [<-|hb]; [reflexivity| | |exact (ih hnd' ha hb e)].
  - exfalso. apply hn. rewrite e. now apply in_map.
  - exfalso. apply hn. rewrite <- e. now apply in_map.
Qed.

Lemma NoDup_nth_error_eq {A} (l : list A) i j x : NoDup l -> nth_error l i = Some x -> nth_error l j = Some x -> i = j.
Proof.
  intros hnd hi hj. apply (proj1 (NoDup_nth_error l) hnd); [|congruence].
  apply nth_error_Some. congruence.
Qed.

Lemma omap_In {A B} (f : A -> option B) l ys a : omap f l = Some ys -> In a l -> exists b, f a = Some b /\ In b ys.
Proof.
  intros h. apply omap_Forall2 in h. induction h as [|a' y l ys' hy h ih]; [intros []|].
  intros [<-|ha]; [exists y; now split; [|left]|]. destruct (ih ha) as (b & hb & hin). exists b. now split; [|right].
Qed.

Lemma omap_In_inv {A B} (f : A -> option B) l ys b : omap f l = Some ys -> In b ys -> exists a, In a l /\ f a = Some b.
Proof.
  intros h. apply omap_Forall2 in h. induction h as [|a' y l ys' hy h ih]; [intros []|].
  intros [<-|hb]; [exists a'; now split; [left|]|]. destruct (ih hb) as (a & ha & e). exists a. now split; [right|].
Qed.

Lemma omap_nth {A B} (f : A -> option B) l ys j a :
  omap f l = Some ys -> nth_error l j = Some a -> exists b, f a = Some b /\ nth_error ys j = Some b.
Proof.
  intros h. apply omap_Forall2 in h. induction h as [|a' y l ys' hy h ih] in j |- *; [destruct j; discriminate|].
  destruct j as [|j]; cbn; [intros [= <-]; now exists y|]. apply ih.
Qed.

(** *** Sorting keeps the elements *)

Lemma merge_by_In {A} (key : A -> string) l1 l2 x : In x (merge_by key l1 l2) <-> In x l1 \/ In x l2.
Proof.
  induction l1 as [|a l1 ih] in l2 |- *; [cbn; tauto|].
  induction l2 as [|b l2 ih2]; [cbn; tauto|].
  change (merge_by key (a :: l1) (b :: l2)) with
    (match String.compare (key b) (key a) with
     | Lt => b :: merge_by key (a :: l1) l2
     | _ => a :: merge_by key l1 (b :: l2)
     end).
  destruct (String.compare (key b) (key a)); cbn [In]; rewrite ?ih, ?ih2; cbn [In]; tauto.
Qed.

Lemma halves_In {A} (l : list A) x : In x l <-> In x (fst (halves l)) \/ In x (snd (halves l)).
Proof.
  assert (h : forall n (l0 : list A), List.length l0 <= n ->
    (In x l0 <-> In x (fst (halves l0)) \/ In x (snd (halves l0)))).
  { induction n as [|n ih]; intros [|a [|b l0]] hl; cbn in hl |- *; try lia; try tauto.
    destruct (halves l0) as [p q] eqn:e. cbn.
    specialize (ih l0 ltac:(lia)). rewrite e in ih. cbn in ih. rewrite ih. tauto. }
  now apply (h (List.length l)).
Qed.

Lemma sort_fuel_In {A} (key : A -> string) fuel l x : In x (sort_fuel key fuel l) <-> In x l.
Proof.
  induction fuel as [|fuel ih] in l |- *; [reflexivity|]. cbn [sort_fuel].
  destruct l as [|a [|b l]]; [reflexivity|reflexivity|].
  rewrite (halves_In (a :: b :: l)). destruct (halves (a :: b :: l)) as [p q]. cbn [fst snd].
  now rewrite merge_by_In, !ih.
Qed.

Lemma sort_by_In {A} (key : A -> string) l x : In x (sort_by key l) <-> In x l.
Proof. apply sort_fuel_In. Qed.

(** ** Names *)

Definition unique_step (acc : option KernameSet.t) (n : lean_name) : option KernameSet.t :=
  match acc with
  | Some seen => if KernameSet.mem (name_key n) seen then None else Some (KernameSet.add (name_key n) seen)
  | None => None
  end.

Lemma unique_fold_none ns : fold_left unique_step ns None = None.
Proof. induction ns; cbn; auto. Qed.

Lemma unique_fold ns seen s :
  fold_left unique_step ns (Some seen) = Some s ->
  NoDup (map name_key ns) /\ forall n, In n ns -> KernameSet.mem (name_key n) seen = false.
Proof.
  induction ns as [|n ns ih] in seen |- *; cbn; [intros _; split; [constructor|intros _ []]|].
  destruct (KernameSet.mem (name_key n) seen) eqn:hm; [now rewrite unique_fold_none|].
  intros h. destruct (ih _ h) as [hnd hns]. split.
  - constructor; [|exact hnd]. intros hin. apply in_map_iff in hin as (n' & e & hin).
    specialize (hns n' hin). rewrite e in hns.
    assert (KernameSet.mem (name_key n) (KernameSet.add (name_key n) seen) = true) as ht
      by (apply KernameSet.mem_spec, KernameSet.add_spec; now left).
    congruence.
  - intros n' [<-|hin]; [exact hm|]. specialize (hns n' hin).
    destruct (KernameSet.mem (name_key n') seen) eqn:e; [|reflexivity].
    apply KernameSet.mem_spec in e.
    assert (KernameSet.mem (name_key n') (KernameSet.add (name_key n) seen) = true) as ht
      by (apply KernameSet.mem_spec, KernameSet.add_spec; now right).
    congruence.
Qed.

Theorem names_unique_NoDup ns : names_unique ns = true -> NoDup ns.
Proof.
  unfold names_unique. change (fun acc n => _) with unique_step.
  destruct (fold_left unique_step ns (Some KernameSet.empty)) eqn:h; [|discriminate]. intros _.
  apply unique_fold in h as [h _]. exact (NoDup_map_inv _ _ h).
Qed.

Lemma NoDup_unmasked_at ns m : NoDup ns -> NoDup (unmasked_at ns m).
Proof.
  unfold unmasked_at. generalize (seq 0 (List.length ns)) as l. intros l hnd.
  induction ns as [|n ns ih] in l, hnd |- *; destruct l as [|i l]; cbn; try constructor.
  inversion hnd as [|? ? hn hnd']; subst.
  destruct (negb (N.testbit m (N.of_nat i))); cbn; [|now apply ih].
  constructor; [|now apply ih]. intros hin. apply hn.
  apply in_map_iff in hin as ([j n'] & e & hin). cbn in e. subst n'.
  apply filter_In in hin as [hin _]. exact (in_combine_r _ _ _ _ hin).
Qed.

Lemma unmasked_at_0 ns : unmasked_at ns 0 = ns.
Proof.
  unfold unmasked_at. generalize 0 as s.
  induction ns as [|n ns ih]; intros s; cbn; [reflexivity|]. now rewrite ih.
Qed.

(** ** The index of an environment *)

Lemma kn_compare_eq x y : KernameComp.compare x y = Eq -> x = y.
Proof.
  destruct x as [mp i], y as [mp' i']. cbn. unfold compare_cont.
  destruct (ModPathComp.compare mp mp') eqn:h; try discriminate. intros h'.
  apply ModPathComp.compare_eq in h. apply StringOT.compare_eq in h'. now subst.
Qed.

Lemma fold_decls_find (step : benv -> kername * Env.global_decl -> benv) L G0 k d :
  (forall G k d, bv_decls (step G (k, d)) = KernameMap.add k d (bv_decls G)) ->
  KernameMap.find k (bv_decls (fold_left step L G0)) = Some d ->
  In (k, d) L \/ KernameMap.find k (bv_decls G0) = Some d.
Proof.
  intros hs. induction L as [|[k' d'] L ih] in G0 |- *; cbn; [now right|].
  intros h. destruct (ih _ h) as [hin|hf]; [now left; right|].
  rewrite hs, KernameMapFact.F.add_o in hf.
  destruct (KernameMapFact.F.eq_dec k' k) as [e|]; [|now right]. injection hf as <-.
  apply kn_compare_eq in e. subst. now left; left.
Qed.

Lemma fold_decls_notin (step : benv -> kername * Env.global_decl -> benv) L G0 k :
  (forall G k d, bv_decls (step G (k, d)) = KernameMap.add k d (bv_decls G)) ->
  ~ In k (map fst L) -> KernameMap.find k (bv_decls (fold_left step L G0)) = KernameMap.find k (bv_decls G0).
Proof.
  intros hs. induction L as [|[k' d'] L ih] in G0 |- *; cbn; [reflexivity|].
  intros hn. rewrite ih by tauto. rewrite hs, KernameMapFact.F.add_o.
  destruct (KernameMapFact.F.eq_dec k' k) as [e|]; [|reflexivity]. exfalso. apply hn. left.
  exact (kn_compare_eq _ _ e).
Qed.

Lemma fold_decls_in (step : benv -> kername * Env.global_decl -> benv) L G0 k d :
  (forall G k d, bv_decls (step G (k, d)) = KernameMap.add k d (bv_decls G)) ->
  NoDup (map fst L) -> In (k, d) L -> KernameMap.find k (bv_decls (fold_left step L G0)) = Some d.
Proof.
  intros hs. induction L as [|[k' d'] L ih] in G0 |- *; cbn; [intros _ []|].
  intros hnd hin. inversion hnd as [|? ? hn hnd']; subst.
  destruct hin as [e|hin]; [|now apply ih].
  injection e as e1 e2. subst k' d'. rewrite fold_decls_notin by assumption.
  rewrite hs, KernameMapFact.F.add_o. destruct (KernameMapFact.F.eq_dec k k) as [|n]; [reflexivity|].
  exfalso. apply n. apply KernameMap.E.eq_refl.
Qed.

(** The index finds the declarations of the environment, and only them. *)
Lemma lookup_In Σ k d : lookup (benv_of Σ) k = Some d -> In (k, d) (Env.declarations Σ).
Proof.
  unfold lookup, benv_of. intros h. apply fold_decls_find in h; [|intros; reflexivity].
  destruct h as [h|h]; [apply <- in_rev; exact h|]. cbn in h. discriminate.
Qed.

Lemma In_lookup Σ k d :
  NoDup (map fst (Env.declarations Σ)) -> In (k, d) (Env.declarations Σ) -> lookup (benv_of Σ) k = Some d.
Proof.
  unfold lookup, benv_of. intros hnd hin. apply fold_decls_in; [intros; reflexivity| |apply -> in_rev; exact hin].
  rewrite map_rev. now apply NoDup_rev.
Qed.

Lemma first_dup_kn_NoDup seen ks :
  first_dup_kn seen ks = None -> NoDup ks /\ forall k, In k ks -> KernameSet.mem k seen = false.
Proof.
  induction ks as [|k ks ih] in seen |- *; cbn; [intros _; split; [constructor|intros _ []]|].
  destruct (KernameSet.mem k seen) eqn:hm; [discriminate|]. intros h. destruct (ih _ h) as [hnd hks]. split.
  - constructor; [|exact hnd]. intros hin. specialize (hks k hin).
    assert (KernameSet.mem k (KernameSet.add k seen) = true) as ht
      by (apply KernameSet.mem_spec, KernameSet.add_spec; now left).
    congruence.
  - intros k' [<-|hin]; [exact hm|]. specialize (hks k' hin).
    destruct (KernameSet.mem k' seen) eqn:e; [|reflexivity]. apply KernameSet.mem_spec in e.
    assert (KernameSet.mem k' (KernameSet.add k seen) = true) as ht
      by (apply KernameSet.mem_spec, KernameSet.add_spec; now right).
    congruence.
Qed.

(** ** The entries of [back_x] *)

Local Notation "x <-- m ;; k" := (match m with inr x => k | inl e => inl e end)
  (at level 100, m at next level, right associativity, only parsing).

Definition step_entry (ri : raw_input) (G : benv) (acc : string + bstate) (kd : kername * Env.global_decl) :
    string + bstate :=
  st <-- acc ;; back_entry ri G st kd.

Definition st_incl (s s' : bstate) : Prop := incl (bs_decls s) (bs_decls s') /\ incl (bs_recs s) (bs_recs s').

Lemma st_incl_refl s : st_incl s s.
Proof. split; apply incl_refl. Qed.

Lemma st_incl_trans s1 s2 s3 : st_incl s1 s2 -> st_incl s2 s3 -> st_incl s1 s3.
Proof. intros [a b] [c d]. split; eapply incl_tran; eassumption. Qed.

Local Ltac destruct_matches_eqn h :=
  repeat match type of h with
  | context [match ?m with _ => _ end] => let e := fresh "e" in destruct m eqn:e; try discriminate h
  end.

(** An entry adds at most a declaration or a recursor. *)
Lemma back_entry_mono ri G s kd s' : back_entry ri G s kd = inr s' -> st_incl s s'.
Proof.
  destruct kd as [k d]. unfold back_entry, need, check, bfail, certified, add_decl. intros h.
  destruct_matches_eqn h; injection h as <-; try apply st_incl_refl;
    split; cbn; try apply incl_refl; apply incl_tl, incl_refl.
Qed.

Lemma fold_entry_inl ri G L e : fold_left (step_entry ri G) L (inl e) = inl e.
Proof. induction L; cbn; auto. Qed.

Lemma fold_entries ri G L st stF :
  fold_left (step_entry ri G) L (inr st) = inr stF ->
  st_incl st stF /\
  forall kd, In kd L -> exists s s', back_entry ri G s kd = inr s' /\ st_incl s' stF.
Proof.
  induction L as [|kd L ih] in st |- *; cbn [fold_left].
  - intros [= <-]. split; [apply st_incl_refl|intros _ []].
  - change (step_entry ri G (inr st) kd) with (back_entry ri G st kd). destruct (back_entry ri G st kd) as [e|s'] eqn:h; [now rewrite fold_entry_inl|].
    intros hf. destruct (ih _ hf) as [hi hall]. split.
    + exact (st_incl_trans _ _ _ (back_entry_mono _ _ _ _ _ h) hi).
    + intros kd' [<-|hin]; [exists st, s'; split; [exact h|exact hi]|exact (hall kd' hin)].
Qed.

Lemma back_x_inv ds Σ ys :
  back_x ds Σ = Some ys ->
  NoDup (map fst (Env.declarations Σ)) /\
  exists stF A,
    fold_left (step_entry (raw_input_of ds) (benv_of Σ)) (List.rev (Env.declarations Σ))
      (inr {| bs_decls := []; bs_recs := [] |}) = inr stF /\
    attach_all (heads_of ds) (List.rev (bs_recs stF)) (List.rev (bs_decls stF)) = inr A /\
    canon_x_with (heads_of ds) 0 A = Some ys.
Proof.
  unfold back_x, back_x_explain. intros h.
  destruct (first_dup_kn KernameSet.empty (map fst (Env.declarations Σ))) eqn:hd; [discriminate h|].
  apply first_dup_kn_NoDup in hd as [hnd _]. split; [exact hnd|].
  change (fun acc kd => _) with (step_entry (raw_input_of ds) (benv_of Σ)) in h.
  destruct (fold_left _ _ _) as [|stF]; [discriminate h|].
  destruct (attach_all _ _ _) as [|A] eqn:ha; [discriminate h|].
  destruct (canon_x_with _ _ _) as [ys'|] eqn:hc; [|discriminate h]. injection h as <-.
  now exists stF, A.
Qed.

(** ** Recursors attached, normal forms *)

Lemma attach_all_spec h rs xs A :
  attach_all h rs xs = inr A ->
  (forall d, In d xs -> match d with
    | XDInd i => exists i', In (XDInd i') A /\ without_recs i' = without_recs i /\ incl (xi_recs i) (xi_recs i')
    | d => In d A
    end) /\
  (forall iname r, In (iname, r) rs -> exists i, In (XDInd i) A /\ xi_name i = iname /\ In r (xi_recs i) /\
     is_canon_rec h (map xk_name (xi_ctors i)) r = true).
Proof.
  induction rs as [|[iname r] rs ih] in xs |- *; cbn [attach_all].
  - intros [= <-]. split; [|intros _ _ []]. intros [c|i|q] hin; [exact hin| |exact hin].
    exists i. split; [exact hin|split; [reflexivity|apply incl_refl]].
  - destruct (existsb _ xs) eqn:he; [|discriminate]. destruct (forallb _ xs) eqn:hf; [|discriminate].
    intros ha. destruct (ih _ ha) as [h1 h2].
    assert (hstep : forall d, In d xs -> match d with
      | XDInd i => exists i', In (XDInd i') A /\ without_recs i' = without_recs i /\
                    incl (xi_recs i) (xi_recs i') /\ (name_eqb (xi_name i) iname = true -> In r (xi_recs i'))
      | d => In d A
      end).
    { intros d hin. pose proof (in_map (fun d => match d with
        | XDInd i =>
          if name_eqb (xi_name i) iname then
            XDInd {| xi_name := xi_name i; xi_univs := xi_univs i; xi_type := xi_type i; xi_nparams := xi_nparams i;
                     xi_nindices := xi_nindices i; xi_recursive := xi_recursive i; xi_ctors := xi_ctors i;
                     xi_recs := List.app (xi_recs i) [r] |}
          else d
        | d => d
        end) _ _ hin) as hm.
      change (map _ xs) with (attach iname r xs) in hm.
      destruct d as [c|i|q]; [exact (h1 _ hm)| |exact (h1 _ hm)].
      destruct (name_eqb (xi_name i) iname) eqn:hn.
      - destruct (h1 _ hm) as (i' & hi' & e & hinc). exists i'. split; [exact hi'|]. split; [rewrite e; reflexivity|].
        split; [|intros _; apply hinc; apply in_app_iff; right; now left].
        intros x hx. apply hinc. apply in_app_iff. now left.
      - destruct (h1 _ hm) as (i' & hi' & e & hinc). exists i'. split; [exact hi'|]. split; [exact e|].
        split; [exact hinc|discriminate]. }
    split.
    + intros d hin. specialize (hstep d hin). destruct d as [c|i|q]; try exact hstep.
      destruct hstep as (i' & ? & ? & ? & _). now exists i'.
    + intros iname' r' [e|hin]; [|exact (h2 _ _ hin)]. injection e as <- <-.
      apply existsb_exists in he as (d & hin & hd). destruct d as [c|i|q]; try discriminate hd.
      destruct (hstep _ hin) as (i' & hi' & e & _ & hr). exists i'. split; [exact hi'|].
      assert (en : xi_name i' = xi_name i) by (exact (f_equal xi_name e)).
      assert (ec : xi_ctors i' = xi_ctors i) by (exact (f_equal xi_ctors e)).
      apply name_eqb_eq in hd. split; [congruence|]. split; [exact (hr (proj2 (name_eqb_eq _ _) hd))|].
      rewrite forallb_forall in hf. specialize (hf _ hin). cbn in hf.
      rewrite (proj2 (name_eqb_eq _ _) hd) in hf. rewrite ec. exact hf.
Qed.

Lemma canon_x_with_spec h m A ys :
  canon_x_with h m A = Some ys ->
  exists L, omap (canon_decl_at h m) A = Some L /\ NoDup (all_names L) /\ (forall x, In x ys <-> In x L).
Proof.
  unfold canon_x_with. destruct (omap _ A) as [L|] eqn:hL; [|discriminate].
  destruct (names_unique (all_names L)) eqn:hu; [|discriminate]. intros [= <-].
  exists L. split; [reflexivity|]. split; [now apply names_unique_NoDup|]. intros x. apply sort_by_In.
Qed.

Lemma canon_x_spec ds xs :
  canon_x ds = Some xs ->
  exists L, omap (canon_decl_at (heads_of ds) 0) ds = Some L /\ NoDup (all_names L) /\ (forall x, In x xs <-> In x L).
Proof.
  unfold canon_x. destruct (canon_x_at 0 ds) as [ys|] eqn:h; [|discriminate].
  destruct (lean_readable ys); [|discriminate]. intros [= <-]. now apply canon_x_with_spec.
Qed.

Lemma canon_ctors_names h ce params cs cs' :
  omap (canon_ctor h ce params) cs = Some cs' -> map xk_name cs' = map (fun c => canon_name (xk_name c)) cs.
Proof.
  intros e. apply omap_Forall2 in e. induction e as [|c c' cs cs' hc _ ih]; [reflexivity|]. cbn. f_equal; [|exact ih].
  unfold canon_ctor in hc.
  destruct (canon_term h ce (xk_type c)); [|discriminate]. destruct (rename_pis params _); [|discriminate].
  now injection hc as <-.
Qed.

Lemma canon_ind_inv h m i d :
  canon_decl_at h m (XDInd i) = Some d ->
  exists j rs, d = XDInd j /\
    canon_decl_at h m (XDInd (without_recs i)) = Some (XDInd (without_recs j)) /\
    omap (canon_rec_at h (map xk_name (xi_ctors j)) m) (xi_recs i) = Some rs /\
    xi_recs j = sort_by (fun r => render_name (xrec_name r)) rs /\
    xi_name j = canon_name (xi_name i) /\ map xk_name (xi_ctors j) = map (fun c => canon_name (xk_name c)) (xi_ctors i).
Proof.
  cbn [canon_decl_at xi_univs xi_type xi_nparams xi_ctors xi_recs without_recs].
  destruct (cenv_at (xi_univs i) m) as [ce|]; [|discriminate].
  destruct (canon_term h ce (xi_type i)) as [ty|]; [|discriminate].
  destruct (pi_names (xi_nparams i) ty) as [params|]; [|discriminate].
  destruct (omap (canon_ctor h ce params) (xi_ctors i)) as [cs|] eqn:hcs; [|discriminate].
  destruct (omap (canon_rec_at h (map xk_name cs) m) (xi_recs i)) as [rs|] eqn:hrs; [|discriminate].
  intros [= <-]. eexists _, rs. split; [reflexivity|]. cbn [xi_ctors xi_name xi_recs]. split; [reflexivity|].
  split; [exact hrs|]. split; [reflexivity|]. split; [reflexivity|]. exact (canon_ctors_names _ _ _ _ _ hcs).
Qed.

Lemma is_canon_eq h x : is_canon h x = true -> canon_decl_at h 0 x = Some x.
Proof.
  unfold is_canon. destruct (canon_decl_at h 0 x) as [y|]; [|discriminate].
  intros e. apply xdecl_eqb_eq in e. now subst.
Qed.

Lemma is_canon_rec_eq h ctors r : is_canon_rec h ctors r = true -> canon_rec_at h ctors 0 r = Some r.
Proof.
  unfold is_canon_rec. destruct (canon_rec_at h ctors 0 r) as [y|]; [|discriminate].
  intros e. apply xrec_eqb_eq in e. now subst.
Qed.

(** A reading in normal form, equal to the input's declaration at [m]:
    the input's declaration at [m] is the reading. *)
Lemma same_at_eq h m x d : is_canon h x = true -> same_at h m x d = true -> canon_decl_at h m d = Some x.
Proof.
  intros hc. apply is_canon_eq in hc. unfold same_at. rewrite hc.
  destruct (canon_decl_at h m d) as [b|]; [|discriminate]. intros e. apply xdecl_eqb_eq in e. now subst.
Qed.

Lemma same_rec_at_eq h ctors m x r :
  is_canon_rec h ctors x = true -> same_rec_at h ctors m x r = true -> canon_rec_at h ctors m r = Some x.
Proof.
  intros hc. apply is_canon_rec_eq in hc. unfold same_rec_at. rewrite hc.
  destruct (canon_rec_at h ctors m r) as [b|]; [|discriminate]. intros e. apply xrec_eqb_eq in e. now subst.
Qed.

(** *** The input by name *)

Lemma render_name_inj a b : render_name a = render_name b -> a = b.
Proof.
  intros e.
  assert (hl : forall n, S (S (List.length n)) <= String.length (render_name n)).
  { intros n. rewrite render_name_eq, !length_app. cbn [String.length].
    pose proof (length_concat_render n). lia. }
  pose proof (parse_render_name a (render_name a) String.EmptyString (hl a)) as ha.
  pose proof (parse_render_name b (render_name a) String.EmptyString ltac:(rewrite e; apply hl)) as hb.
  rewrite append_nil in ha, hb. rewrite <- e, ha in hb.
  assert (hj : name_json a = name_json b) by congruence.
  apply (f_equal lean_name_of_json) in hj. rewrite !lean_name_of_name_json in hj. congruence.
Qed.

Lemma name_key_inj a b : name_key a = name_key b -> a = b.
Proof. unfold name_key. intros e. apply render_name_inj. exact (f_equal snd e). Qed.

Lemma fold_inv {A M} (f : M -> A -> M) (I : M -> Prop) l m :
  I m -> (forall m a, In a l -> I m -> I (f m a)) -> I (fold_left f l m).
Proof.
  induction l as [|a l ih] in m |- *; cbn; [auto|]. intros hm hs. apply ih; [apply hs; auto|].
  intros m' a' ha. apply hs. now right.
Qed.

Lemma find_add {V} k k' (v v' : V) m : KernameMap.find k (KernameMap.add k' v' m) = Some v ->
  (k = k' /\ v = v') \/ KernameMap.find k m = Some v.
Proof.
  rewrite KernameMapFact.F.add_o. destruct (KernameMapFact.F.eq_dec k' k) as [e|]; [|now right].
  intros [= <-]. left. apply kn_compare_eq in e. now subst.
Qed.

Lemma find_empty {V} k (v : V) : KernameMap.find k (KernameMap.empty V) = Some v -> False.
Proof. rewrite KernameMapFact.F.empty_o. discriminate. Qed.

Lemma ri_decls_find ds k d :
  KernameMap.find k (ri_decls (raw_input_of ds)) = Some d -> In d ds /\ k = name_key (canon_name (xdecl_name d)).
Proof.
  cbn [ri_decls raw_input_of]. revert k d.
  apply (fold_inv _ (fun m => forall k d, KernameMap.find k m = Some d -> In d ds /\ k = name_key (canon_name (xdecl_name d)))).
  - intros k d h. now apply find_empty in h.
  - intros m a ha hm k d h. apply find_add in h as [[-> ->]|h]; [now split|exact (hm _ _ h)].
Qed.

(** ** What an entry reads *)

(** A declaration that is neither a certificate nor a quotient primitive,
    read at the universe parameters [ns] of its mask-0 declaration. *)
Definition gen_read (ri : raw_input) (G : benv) (ns : list lean_name) (k : kername) (n : lean_name) (m : N)
    (r : bool) (d : Env.global_decl) (s s' : bstate) : Prop :=
  let be := {| be_names := ns; be_mask := m |} in
  let h := ri_heads ri in
  match d with
  | Env.InductiveDecl mb =>
    r = false /\ exists x, back_ind G be k mb = Some x /\ is_canon h (XDInd x) = true /\
      (m = 0%N -> s' = add_decl s (XDInd x)) /\
      (m <> 0%N -> exists i, KernameMap.find (name_key (canon_name n)) (ri_decls ri) = Some (XDInd i) /\
         same_at h m (XDInd x) (XDInd (without_recs i)) = true)
  | Env.ConstantDecl c =>
    if r then
      exists ki x, back_rec G be k c = Some (ki, x) /\
      (m = 0%N -> exists iname, decl_name_of ki = Some iname /\
         s' = {| bs_decls := bs_decls s; bs_recs := (iname, x) :: bs_recs s |}) /\
      (m <> 0%N -> exists i rr, KernameMap.find (name_key (canon_name n)) (ri_recs ri) = Some (i, rr) /\
         is_canon_rec h (map (fun c => canon_name (xk_name c)) (xi_ctors i)) x = true /\
         same_rec_at h (map (fun c => canon_name (xk_name c)) (xi_ctors i)) m x rr = true)
    else
      exists x, back_const G be k c = Some x /\ is_canon h (XDConst x) = true /\
      (m = 0%N -> s' = add_decl s (XDConst x)) /\
      (m <> 0%N -> exists raw, KernameMap.find (name_key (canon_name n)) (ri_decls ri) = Some raw /\
         same_at h m (XDConst x) raw = true)
  end.

Lemma entry_gen ri G s k d s' n m r :
  back_entry ri G s (k, d) = inr s' -> is_quot_cert k = false -> is_ctor_params_cert k = false ->
  decode_kn k = Some (n, m, r) -> (negb r && is_quot_primitive_name n) = false ->
  exists ns, names_at G (if r then kn_rec n 0 else kn n 0) (is_ind_decl d) = Some ns /\ names_unique ns = true /\
    gen_read ri G ns k n m r d s s'.
Proof.
  intros h hq hc hd h1. unfold back_entry, need, check, bfail in h. rewrite hq, hc, hd in h.
  cbv beta iota zeta in h. rewrite h1 in h.
  destruct (names_at G (if r then kn_rec n 0 else kn n 0) (is_ind_decl d)) as [ns|]; [|discriminate h].
  destruct (names_unique ns) eqn:hu; [|discriminate h]. exists ns. split; [reflexivity|]. split; [exact hu|].
  unfold gen_read. destruct d as [c|mb].
  - destruct r.
    + destruct (back_rec G _ k c) as [[ki x]|] eqn:hb; [|discriminate h].
      destruct (decl_name_of ki) as [iname|] eqn:hi; [|discriminate h]. exists ki, x. split; [reflexivity|].
      destruct (m =? 0)%N eqn:hm.
      * injection h as hs. apply N.eqb_eq in hm. split; [intros _; exists iname; split; [exact hi|]; symmetry; exact hs|intros e; contradiction].
      * apply N.eqb_neq in hm. split; [intros e; contradiction|intros _].
        destruct (KernameMap.find _ (ri_recs ri)) as [[i rr]|]; [|discriminate h].
        destruct (is_canon_rec _ _ x) eqn:h3; [|discriminate h].
        destruct (same_rec_at _ _ _ x rr) eqn:h4; [|discriminate h]. now exists i, rr.
    + destruct (back_const G _ k c) as [x|] eqn:hb; [|discriminate h].
      destruct (is_canon _ (XDConst x)) eqn:h3; [|discriminate h]. exists x. split; [reflexivity|]. split; [assumption|].
      destruct (m =? 0)%N eqn:hm.
      * injection h as <-. apply N.eqb_eq in hm. split; [now intros _|intros e; contradiction].
      * apply N.eqb_neq in hm. split; [intros e; contradiction|intros _].
        destruct (KernameMap.find _ (ri_decls ri)) as [raw|]; [|discriminate h].
        destruct (same_at _ _ _ raw) eqn:h4; [|discriminate h]. now exists raw.
  - destruct (back_ind G _ k mb) as [x|] eqn:hb; [|discriminate h].
    split.
    { unfold back_ind in hb. destruct (is_quot_kn k); [discriminate hb|]. rewrite hd in hb.
      destruct r; [discriminate hb|reflexivity]. }
    destruct (is_canon _ (XDInd x)) eqn:h3; [|discriminate h]. exists x. split; [reflexivity|]. split; [assumption|].
    destruct (m =? 0)%N eqn:hm.
    + injection h as <-. apply N.eqb_eq in hm. split; [now intros _|intros e; contradiction].
    + apply N.eqb_neq in hm. split; [intros e; contradiction|intros _].
      destruct (KernameMap.find _ (ri_decls ri)) as [[|i|]|]; try discriminate h.
      destruct (same_at _ _ _ _) eqn:h4; [|discriminate h]. now exists i.
Qed.

Lemma entry_cert ri G s k d s' :
  back_entry ri G s (k, d) = inr s' -> is_quot_cert k = true ->
  exists n m c ns q, decode_cert k = Some (n, m) /\ d = Env.ConstantDecl c /\
    names_at G (fst k, snd (kn n 0)) false = Some ns /\ names_unique ns = true /\
    back_quot_cert G {| be_names := ns; be_mask := m |} k c = Some q /\ is_canon (ri_heads ri) (XDQuot q) = true /\
    (m = 0%N -> s' = add_decl s (XDQuot q)) /\
    (m <> 0%N -> exists raw, KernameMap.find (name_key (canon_name n)) (ri_decls ri) = Some raw /\
       same_at (ri_heads ri) m (XDQuot q) raw = true).
Proof.
  intros h hq. unfold back_entry, need, check, bfail in h. rewrite hq in h. cbv beta iota zeta in h.
  destruct (decode_cert k) as [[n m]|] eqn:h0; [|discriminate h].
  destruct d as [c|mb]; cbn [as_const] in h; [|discriminate h].
  destruct (names_at G _ false) as [ns|] eqn:h5; [|discriminate h].
  destruct (names_unique ns) eqn:hu; [|discriminate h].
  destruct (back_quot_cert G _ k c) as [q|] eqn:hb; [|discriminate h].
  destruct (is_canon _ (XDQuot q)) eqn:h3; [|discriminate h].
  exists n, m, c, ns, q. do 6 (split; [first [reflexivity|eassumption]|]).
  destruct (xq_kind q).
  all: try (destruct (lookup G (kn n m)) as [p|]; [|discriminate h];
            destruct (univs_eqb _ _); [|discriminate h]).
  all: destruct (m =? 0)%N eqn:hm;
        [injection h as <-; apply N.eqb_eq in hm; split; [now intros _|intros e; contradiction]|].
  all: apply N.eqb_neq in hm; split; [intros e; contradiction|intros _].
  all: destruct (KernameMap.find _ (ri_decls ri)) as [raw|]; [|discriminate h].
  all: destruct (same_at _ _ _ raw) eqn:h4; [|discriminate h]; now exists raw.
Qed.

Lemma entry_certified G k u : certified G k u = inr tt -> exists cd, lookup G (quot_cert_of k) = Some cd.
Proof.
  unfold certified, need, check, bfail. destruct (lookup G (quot_cert_of k)) as [cd|]; [|discriminate]. now exists cd.
Qed.

(** A quotient primitive: the [Quot] block or a constant [Quot.lift] or
    [Quot.ind], with its certificate. *)
Lemma entry_quot ri G s k d s' n m :
  back_entry ri G s (k, d) = inr s' -> is_quot_cert k = false -> is_ctor_params_cert k = false ->
  decode_kn k = Some (n, m, false) -> is_quot_primitive_name n = true ->
  ((exists mb, d = Env.InductiveDecl mb /\ quot_block_ok k mb = true) \/
   (exists c, d = Env.ConstantDecl c /\ quot_const_ok k c = true)) /\
  exists cd, lookup G (quot_cert_of k) = Some cd.
Proof.
  intros h hq hc hd h1. unfold back_entry, need, check, bfail in h. rewrite hq, hc, hd in h.
  cbv beta iota zeta in h. rewrite h1 in h. cbn [negb andb] in h.
  destruct d as [c|mb].
  - destruct (quot_const_ok k c) eqn:hb; [|discriminate h].
    destruct (certified G k (Env.cst_universes c)) as [|[]] eqn:hcert; [discriminate h|].
    split; [right; now exists c|]. exact (entry_certified _ _ _ hcert).
  - destruct (quot_block_ok k mb) eqn:hb; [|discriminate h].
    destruct (certified G k (Env.ind_universes mb)) as [|[]] eqn:hcert; [discriminate h|].
    split; [left; now exists mb|]. exact (entry_certified _ _ _ hcert).
Qed.

(** ** Readings: their names and universe parameters *)

Lemma canon_name_idem n : canon_name (canon_name n) = canon_name n.
Proof. unfold canon_name at 1 2. now rewrite show_name_of_string. Qed.

Lemma back_const_name G be k c x :
  back_const G be k c = Some x -> exists n, decode_kn k = Some (n, be_mask be, false) /\
    xc_name x = canon_name n /\ xc_univs x = unmasked be.
Proof.
  unfold back_const. destruct (decode_kn k) as [[[n m] []]|]; try discriminate.
  destruct (negb (m =? be_mask be)%N || _) eqn:hc; [discriminate|].
  apply orb_false_iff in hc as [hm _]. apply negb_false_iff, N.eqb_eq in hm. subst m.
  destruct (lean_of_term _ _ _ _); [|discriminate].
  match goal with |- (match ?o with _ => _ end) = _ -> _ => destruct o; [|discriminate] end.
  intros [= <-]. now exists n.
Qed.

Lemma back_ind_name G be k mb x :
  back_ind G be k mb = Some x -> exists n, decode_kn k = Some (n, be_mask be, false) /\
    xi_name x = canon_name n /\ xi_univs x = unmasked be /\ xi_recs x = [] /\
    exists b, Env.ind_bodies mb = [b] /\ omap (back_ctor G be mb b (blk_at be k 0)) (Env.ind_ctors b) = Some (xi_ctors x).
Proof.
  unfold back_ind. destruct (is_quot_kn k); [discriminate|].
  destruct (decode_kn k) as [[[n m] []]|]; try discriminate.
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [discriminate|] end.
  apply orb_false_iff in hc as [hc _]. apply orb_false_iff in hc as [hm _].
  apply negb_false_iff, N.eqb_eq in hm. subst m.
  unfold block_body. destruct (Env.ind_bodies mb) as [|b [|]] eqn:hb; try discriminate.
  destruct (match Env.ind_finite mb with Finite => Some true | BiFinite => Some false | CoFinite => None end);
    [|discriminate].
  destruct (lean_of_term _ _ _ _); [|discriminate]. cbv zeta.
  destruct (omap _ (Env.ind_ctors b)) as [cs|] eqn:hcs; [|discriminate].
  intros [= <-]. exists n. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exists b. split; [reflexivity|exact hcs].
Qed.

Lemma back_rec_name G be k c ki x :
  back_rec G be k c = Some (ki, x) -> exists n, decode_kn k = Some (n, be_mask be, true) /\
    xrec_name x = canon_name n /\ xrec_univs x = unmasked be.
Proof.
  unfold back_rec. destruct (decode_kn k) as [[[n m] []]|]; try discriminate.
  destruct (negb (m =? be_mask be)%N || _) eqn:hc; [discriminate|].
  apply orb_false_iff in hc as [hm _]. apply negb_false_iff, N.eqb_eq in hm. subst m.
  destruct (rec_heads G k c) as [[[ii ds'] hs]|]; [|discriminate].
  destruct (block_of G (inductive_mind ii)) as [[mb b]|]; [|discriminate].
  destruct (omap _ _); [|discriminate]. destruct (lean_of_term _ _ _ _); [|discriminate].
  intros [= <- <-]. now exists n.
Qed.

Lemma back_quot_cert_name G be k c q :
  back_quot_cert G be k c = Some q -> exists n, decode_cert k = Some (n, be_mask be) /\
    xq_name q = canon_name n /\ xq_univs q = unmasked be /\ quot_kind_of n = Some (xq_kind q).
Proof.
  unfold back_quot_cert. destruct (is_quot_cert k); [|discriminate]. cbn [negb].
  destruct (decode_cert k) as [[n m]|]; [|discriminate].
  destruct (quot_kind_of n) as [kd|] eqn:hk; [|discriminate].
  destruct (Env.cst_body c); [|discriminate].
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [|discriminate] end.
  apply andb_prop in hc as [hc _]. apply andb_prop in hc as [hc _]. apply andb_prop in hc as [hm _].
  apply N.eqb_eq in hm. subst m.
  destruct (lean_of_term _ _ _ _); [|discriminate]. intros [= <-]. now exists n.
Qed.

(** *** Kernel names of the translation *)

Lemma decode_not_cert k n m r : decode_kn k = Some (n, m, r) -> is_quot_cert k = false /\ is_ctor_params_cert k = false.
Proof. intros h. apply decode_kn_spec in h. subst k. destruct r; split; reflexivity. Qed.

Lemma decode_kn_fst k n m : decode_kn k = Some (n, m, false) -> k = (MPfile ["LeanDirect"], snd k).
Proof. intros h. apply decode_kn_spec in h. now subst k. Qed.

Lemma decode_cert_of k n m : decode_kn k = Some (n, m, false) -> decode_cert (quot_cert_of k) = Some (n, m).
Proof.
  intros h. unfold decode_cert, quot_cert_of. cbn [snd]. rewrite <- (decode_kn_fst _ _ _ h), h. reflexivity.
Qed.

Lemma decode_cert_at0 k n m : decode_cert k = Some (n, m) -> decode_cert (fst k, snd (kn n 0)) = Some (n, 0%N).
Proof. intros _. unfold decode_cert. cbn [snd]. change (MPfile ["LeanDirect"], snd (kn n 0)) with (kn n 0). now rewrite decode_kn_kn. Qed.

Lemma is_quot_cert_at0 k n : is_quot_cert k = true -> is_quot_cert (fst k, snd (kn n 0)) = true.
Proof. unfold is_quot_cert. now cbn [fst]. Qed.

Lemma canon_kn_decode k n m r : decode_kn k = Some (n, m, r) -> canon_kn k = if r then kn_rec (canon_name n) m else kn (canon_name n) m.
Proof. apply decode_canon_kn. Qed.

(** *** Recursors in normal form name constructors in normal form *)

Lemma order_rules_ctors ctors rules rules' :
  order_rules ctors rules = Some rules' -> map xru_ctor rules' = ctors /\ Forall (fun q => In q rules) rules'.
Proof.
  unfold order_rules. destruct (negb _); [discriminate|]. intros h. apply omap_Forall2 in h.
  induction h as [|c q cs qs hq _ ih]; [split; constructor|]. destruct ih as [ih1 ih2]. cbn. split.
  - f_equal; [|exact ih1].
    destruct (filter (fun r => name_eqb (xru_ctor r) c) rules) as [|q' []] eqn:hf; try discriminate.
    injection hq as <-. assert (hin : In q' (filter (fun r => name_eqb (xru_ctor r) c) rules)) by (rewrite hf; now left).
    apply filter_In in hin as [_ hn]. now apply name_eqb_eq.
  - constructor; [|exact ih2].
    destruct (filter (fun r => name_eqb (xru_ctor r) c) rules) as [|q' []] eqn:hf; try discriminate.
    injection hq as <-. assert (hin : In q' (filter (fun r => name_eqb (xru_ctor r) c) rules)) by (rewrite hf; now left).
    now apply filter_In in hin as [? _].
Qed.

Lemma canon_rec_ctors h ctors m r r' :
  canon_rec_at h ctors m r = Some r' -> map canon_name ctors = ctors.
Proof.
  unfold canon_rec_at. destruct (cenv_at _ m); [|discriminate]. destruct (canon_term _ _ _); [|discriminate].
  destruct (omap _ (xrec_rules r)) as [rules|] eqn:hr; [|discriminate].
  destruct (order_rules ctors rules) as [rules'|] eqn:ho; [|discriminate]. intros _.
  apply order_rules_ctors in ho as [<- hall]. rewrite map_map. apply map_ext_in. intros q hq.
  rewrite Forall_forall in hall. specialize (hall q hq).
  destruct (omap_In_inv _ _ _ _ hr hall) as (q0 & _ & e).
  destruct (canon_term _ _ (xru_rhs q0)); [|discriminate]. injection e as <-. cbn. apply canon_name_idem.
Qed.

(** ** The names of the read-back *)

Definition names_of_decl (d : xdecl) : list lean_name :=
  match d with
  | XDInd i => xi_name i :: List.app (map xk_name (xi_ctors i)) (map xrec_name (xi_recs i))
  | d => [xdecl_name d]
  end.

Lemma all_names_flat ds : all_names ds = flat_map names_of_decl ds.
Proof. reflexivity. Qed.

Lemma NoDup_flat_map_elem {A B} (f : A -> list B) l a : NoDup (flat_map f l) -> In a l -> NoDup (f a).
Proof.
  induction l as [|c l ih]; cbn; [intros _ []|]. intros hnd [<-|ha].
  - exact (NoDup_app_remove_r _ _ hnd).
  - exact (ih (NoDup_app_remove_l _ _ hnd) ha).
Qed.

(** What a name of the read-back is: a constant (or [Quot.lift],
    [Quot.ind]), a recursor, an inductive type (or [Quot]), or the
    constructor [j] of the inductive [iname] (or [Quot.mk]). *)
Inductive ref_class := RConst | RRec | RInd | RCtor (iname : lean_name) (j : nat).

Definition decl_class (d : xdecl) (n : lean_name) (c : ref_class) : Prop :=
  match d with
  | XDConst x => xc_name x = n /\ c = RConst
  | XDQuot q =>
    xq_name q = n /\ c = match xq_kind q with QType => RInd | QCtor => RCtor quot_name 0 | _ => RConst end
  | XDInd j =>
    (xi_name j = n /\ c = RInd) \/
    (exists jj, nth_error (map xk_name (xi_ctors j)) jj = Some n /\ c = RCtor (xi_name j) jj) \/
    (In n (map xrec_name (xi_recs j)) /\ c = RRec)
  end.

Definition has_class (xs : list xdecl) (n : lean_name) (c : ref_class) : Prop :=
  exists d, In d xs /\ decl_class d n c.

Lemma decl_class_name d n c : decl_class d n c -> In n (names_of_decl d).
Proof.
  destruct d as [x|j|q]; cbn [decl_class names_of_decl xdecl_name In].
  - intros [-> _]. now left.
  - rewrite in_app_iff. intros [[-> _]|[(jj & h & _)|[h _]]]; [now left|right; left|now right; right].
    eapply nth_error_In. exact h.
  - intros [-> _]. now left.
Qed.

Lemma decl_class_unique d n c c' : NoDup (names_of_decl d) -> decl_class d n c -> decl_class d n c' -> c = c'.
Proof.
  destruct d as [x|j|q]; cbn [decl_class names_of_decl].
  - intros _ [_ ->] [_ ->]. reflexivity.
  - intros hnd. inversion hnd as [|? ? hn hnd']; subst.
    assert (hnth : forall jj, nth_error (map xk_name (xi_ctors j)) jj = Some n -> In n (map xk_name (xi_ctors j)))
      by (intros jj h; eapply nth_error_In; exact h).
    intros [[<- ->]|[(jj & hc & ->)|[hr ->]]] [[e ->]|[(jj' & hc' & ->)|[hr' ->]]]; try reflexivity.
    + exfalso. apply hn, in_app_iff. left. exact (hnth _ hc').
    + exfalso. apply hn, in_app_iff. now right.
    + exfalso. apply hn, in_app_iff. left. rewrite e. exact (hnth _ hc).
    + f_equal. exact (NoDup_nth_error_eq _ _ _ _ (NoDup_app_remove_r _ _ hnd') hc hc').
    + exfalso. exact (NoDup_app_disj _ _ _ hnd' (hnth _ hc) hr').
    + exfalso. apply hn, in_app_iff. right. now rewrite e.
    + exfalso. exact (NoDup_app_disj _ _ _ hnd' (hnth _ hc') hr).
  - intros _ [_ ->] [_ ->]. reflexivity.
Qed.

Section Unique.
  Context (xs L : list xdecl) (hL : NoDup (all_names L)) (hxs : forall x, In x xs <-> In x L).

  Lemma same_decl d d' n : In d xs -> In d' xs -> In n (names_of_decl d) -> In n (names_of_decl d') -> d = d'.
  Proof.
    intros hd hd' hn hn'. apply hxs in hd, hd'. rewrite all_names_flat in hL.
    exact (NoDup_flat_map_in _ _ _ _ _ hL hd hd' hn hn').
  Qed.

  Lemma decl_names_NoDup d : In d xs -> NoDup (names_of_decl d).
  Proof. intros hd. apply hxs in hd. rewrite all_names_flat in hL. exact (NoDup_flat_map_elem _ _ _ hL hd). Qed.

  (** A name of the read-back has one class. *)
  Lemma has_class_unique n c c' : has_class xs n c -> has_class xs n c' -> c = c'.
  Proof.
    intros (d & hd & hc) (d' & hd' & hc').
    pose proof (same_decl _ _ _ hd hd' (decl_class_name _ _ _ hc) (decl_class_name _ _ _ hc')) as <-.
    exact (decl_class_unique _ _ _ _ (decl_names_NoDup _ hd) hc hc').
  Qed.

  (** Two recursors of one name in the read-back are one. *)
  Lemma same_rec j j' x x' :
    In (XDInd j) xs -> In (XDInd j') xs -> In x (xi_recs j) -> In x' (xi_recs j') -> xrec_name x = xrec_name x' ->
    j = j' /\ x = x'.
  Proof.
    intros hj hj' hx hx' e.
    assert (hn : In (xrec_name x) (names_of_decl (XDInd j))) by (cbn; right; apply in_app_iff; right; now apply in_map).
    assert (hn' : In (xrec_name x) (names_of_decl (XDInd j'))) by (cbn; right; apply in_app_iff; right; rewrite e; now apply in_map).
    pose proof (same_decl _ _ _ hj hj' hn hn') as e'. injection e' as <-. split; [reflexivity|].
    pose proof (decl_names_NoDup _ hj) as hnd. cbn [names_of_decl] in hnd. apply NoDup_cons_iff in hnd as [_ hnd].
    exact (NoDup_map_in_inj _ _ _ _ (NoDup_app_remove_l _ _ hnd) hx hx' e).
  Qed.

  Lemma same_named d d' : In d xs -> In d' xs -> xdecl_name d = xdecl_name d' -> d = d'.
  Proof.
    intros hd hd' e. apply (same_decl _ _ (xdecl_name d) hd hd').
    - destruct d; cbn; now left.
    - rewrite e. destruct d'; cbn; now left.
  Qed.
End Unique.

Lemma without_recs_nil x : xi_recs x = [] -> without_recs x = x.
Proof. destruct x; cbn. now intros ->. Qed.

Lemma quot_block_ok_inv k mb :
  quot_block_ok k mb = true -> exists n mask b c, decode_kn k = Some (n, mask, false) /\ (mask < 2)%N /\
    Env.ind_bodies mb = [b] /\ Env.ind_ctors b = [c] /\ Env.cstr_name c = "Quot.mk" /\ n = quot_name.
Proof.
  unfold quot_block_ok. destruct (decode_kn k) as [[[n mask] []]|]; try discriminate.
  destruct (name_eqb n quot_name && (mask <? 2)%N) eqn:h1; [|discriminate]. cbn [andb].
  apply andb_prop in h1 as [hn h1]. apply N.ltb_lt in h1. apply name_eqb_eq in hn.
  destruct (Env.ind_bodies mb) as [|b [|]]; try discriminate. destruct (Env.ind_universes mb) as [|[]]; try discriminate.
  destruct (Env.ind_variance mb); try discriminate. intros h.
  repeat (apply andb_prop in h as [? h]).
  destruct (Env.ind_ctors b) as [|c [|]] eqn:hc; try discriminate.
  repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end.
  exists n, mask, b, c. repeat split; auto. now apply string_eqb_spec.
Qed.

Lemma quot_const_ok_inv k c :
  quot_const_ok k c = true ->
  exists n mask, decode_kn k = Some (n, mask, false) /\ (n = quot_lift_name \/ n = quot_ind_name).
Proof.
  unfold quot_const_ok. destruct (decode_kn k) as [[[n mask] []]|]; try discriminate.
  destruct (Env.cst_body c); [|discriminate]. destruct (Env.cst_universes c) as [|[]]; try discriminate.
  cbv zeta. destruct (name_eqb n quot_lift_name && _) eqn:h1.
  - intros _. exists n, mask. split; [reflexivity|]. left. apply andb_prop in h1 as [h1 _]. now apply name_eqb_eq.
  - destruct (name_eqb n quot_ind_name && _) eqn:h2; [|discriminate].
    intros _. exists n, mask. split; [reflexivity|]. right. apply andb_prop in h2 as [h2 _]. now apply name_eqb_eq.
Qed.

(** ** One environment read back *)

Lemma name_of_string_quot_mk : name_of_string "Quot.mk" = quot_mk_name.
Proof. reflexivity. Qed.

Definition gen_flags (n : lean_name) (r : bool) : Prop := (negb r && is_quot_primitive_name n) = false.

Definition class_erase (n : lean_name) (m : N) (c : ref_class) : term :=
  match c with
  | RConst => tConst (kn n m) []
  | RRec => tConst (kn_rec n m) []
  | RInd => tInd (ind (kn n m)) []
  | RCtor iname j => tConstruct (ind (kn iname m)) j []
  end.

Section EnvRead.
  Context (ds xs : list xdecl) (Σ : Env.global_env).
  Context (L : list xdecl) (hLnd : NoDup (all_names L)) (hLx : forall x, In x xs <-> In x L)
    (hLds : omap (canon_decl_at (heads_of ds) 0) ds = Some L).
  Context (stF : bstate) (A : list xdecl) (hnd : NoDup (map fst (Env.declarations Σ)))
    (hfold : fold_left (step_entry (raw_input_of ds) (benv_of Σ)) (List.rev (Env.declarations Σ))
               (inr {| bs_decls := []; bs_recs := [] |}) = inr stF)
    (hatt : attach_all (heads_of ds) (List.rev (bs_recs stF)) (List.rev (bs_decls stF)) = inr A)
    (hcw : canon_x_with (heads_of ds) 0 A = Some xs).

  Local Abbreviation G := (benv_of Σ).
  Local Abbreviation ri := (raw_input_of ds).
  Local Abbreviation h := (heads_of ds).

  Lemma entry_of k d : In (k, d) (Env.declarations Σ) ->
    exists s s', back_entry ri G s (k, d) = inr s' /\ st_incl s' stF.
  Proof. intros hin. apply (proj2 (fold_entries _ _ _ _ _ hfold)). now apply -> in_rev. Qed.

  Lemma in_xs_plain d : In d (bs_decls stF) -> match d with XDInd _ => False | _ => True end ->
    is_canon h d = true -> In d xs.
  Proof.
    intros hin hk hc. destruct (attach_all_spec _ _ _ _ hatt) as [h1 _].
    assert (hA : In d A).
    { specialize (h1 d (proj1 (in_rev _ _) hin)). destruct d; [exact h1|contradiction|exact h1]. }
    destruct (canon_x_with_spec _ _ _ _ hcw) as (LA & hoA & _ & hA').
    destruct (omap_In _ _ _ _ hoA hA) as (y & hy & hyin). rewrite (is_canon_eq _ _ hc) in hy.
    injection hy as <-. now apply hA'.
  Qed.

  Lemma in_xs_ind x : In (XDInd x) (bs_decls stF) -> is_canon h (XDInd x) = true -> xi_recs x = [] ->
    exists j, In (XDInd j) xs /\ without_recs j = x.
  Proof.
    intros hin hc hr. destruct (attach_all_spec _ _ _ _ hatt) as [h1 _].
    destruct (h1 _ (proj1 (in_rev _ _) hin)) as (i' & hA & e & _).
    destruct (canon_x_with_spec _ _ _ _ hcw) as (LA & hoA & _ & hA').
    destruct (omap_In _ _ _ _ hoA hA) as (y & hy & hyin).
    destruct (canon_ind_inv _ _ _ _ hy) as (j & rs & -> & hw & _).
    rewrite e, (without_recs_nil _ hr), (is_canon_eq _ _ hc) in hw. injection hw as hw.
    exists j. split; [now apply hA'|congruence].
  Qed.

  Lemma in_xs_rec iname r : In (iname, r) (bs_recs stF) -> exists j, In (XDInd j) xs /\ In r (xi_recs j).
  Proof.
    intros hin. destruct (attach_all_spec _ _ _ _ hatt) as [_ h2].
    destruct (h2 _ _ (proj1 (in_rev _ _) hin)) as (i & hA & _ & hr & hc).
    destruct (canon_x_with_spec _ _ _ _ hcw) as (LA & hoA & _ & hA').
    destruct (omap_In _ _ _ _ hoA hA) as (y & hy & hyin).
    destruct (canon_ind_inv _ _ _ _ hy) as (j & rs & -> & _ & hrs & hsort & _ & hnames).
    apply is_canon_rec_eq in hc. pose proof (canon_rec_ctors _ _ _ _ _ hc) as hcn.
    rewrite <- map_map with (f := xk_name) (g := canon_name) in hnames. rewrite hcn in hnames.
    rewrite hnames in hrs. destruct (omap_In _ _ _ _ hrs hr) as (r' & hr' & hin').
    rewrite hc in hr'. injection hr' as <-.
    exists j. split; [now apply hA'|]. rewrite hsort. now apply sort_by_In.
  Qed.

  (** The declaration of a name at mask 0 is read back into [xs]. *)
  Lemma mask0_in k0 d0 n r :
    In (k0, d0) (Env.declarations Σ) -> decode_kn k0 = Some (n, 0%N, r) -> gen_flags n r ->
    exists ns, names_at G k0 (is_ind_decl d0) = Some ns /\ names_unique ns = true /\
    match d0 with
    | Env.ConstantDecl c =>
      if r then exists ki x, back_rec G {| be_names := ns; be_mask := 0 |} k0 c = Some (ki, x) /\
                 exists j, In (XDInd j) xs /\ In x (xi_recs j)
      else exists x, back_const G {| be_names := ns; be_mask := 0 |} k0 c = Some x /\ In (XDConst x) xs
    | Env.InductiveDecl mb =>
      exists x, back_ind G {| be_names := ns; be_mask := 0 |} k0 mb = Some x /\
      exists j, In (XDInd j) xs /\ without_recs j = x
    end.
  Proof.
    intros hin hd f1. destruct (entry_of _ _ hin) as (s & s' & he & [hi1 hi2]).
    destruct (decode_not_cert _ _ _ _ hd) as [hq hc].
    destruct (entry_gen _ _ _ _ _ _ _ _ _ he hq hc hd f1) as (ns & hns & hu & hg).
    pose proof (decode_kn_spec _ _ _ _ hd) as ek. rewrite <- ek in hns.
    exists ns. split; [exact hns|]. split; [exact hu|]. unfold gen_read in hg. destruct d0 as [c|mb].
    - destruct r.
      + destruct hg as (ki & x & hb & h0 & _). destruct (h0 eq_refl) as (iname & _ & ->).
        exists ki, x. split; [exact hb|]. apply (in_xs_rec iname). apply hi2. now left.
      + destruct hg as (x & hb & hcn & h0 & _). rewrite (h0 eq_refl) in hi1.
        exists x. split; [exact hb|]. apply in_xs_plain; [apply hi1; now left|exact I|exact hcn].
    - destruct hg as (_ & x & hb & hcn & h0 & _). rewrite (h0 eq_refl) in hi1.
      exists x. split; [exact hb|]. apply in_xs_ind; [apply hi1; now left|exact hcn|].
      destruct (back_ind_name _ _ _ _ _ hb) as (? & _ & _ & _ & hr & _). exact hr.
  Qed.

  (** A quotient certificate: the certificate at mask 0 is read back. *)
  Lemma cert_chain kc dc n m :
    In (kc, dc) (Env.declarations Σ) -> is_quot_cert kc = true -> decode_cert kc = Some (n, m) ->
    exists q0, In (XDQuot q0) xs /\ xq_name q0 = canon_name n /\ quot_kind_of n = Some (xq_kind q0).
  Proof.
    intros hin hq hdc. destruct (entry_of _ _ hin) as (s & s' & he & _).
    destruct (entry_cert _ _ _ _ _ _ he hq) as (n1 & m1 & c & ns & q & hdc' & _ & hns & _).
    rewrite hdc in hdc'. injection hdc' as <- <-.
    unfold names_at in hns. destruct (lookup G (fst kc, snd (kn n 0))) as [d1|] eqn:hl; [|discriminate].
    apply lookup_In in hl. destruct (entry_of _ _ hl) as (s0 & s0' & he0 & [hi1 _]).
    destruct (entry_cert _ _ _ _ _ _ he0 (is_quot_cert_at0 _ _ hq)) as (n2 & m2 & c0 & ns0 & q0 & hdc0 & _ & _ & _ & hb0 & hcn0 & h0 & _).
    rewrite (decode_cert_at0 _ _ _ hdc) in hdc0. injection hdc0 as <- <-.
    rewrite (h0 eq_refl) in hi1.
    destruct (back_quot_cert_name _ _ _ _ _ hb0) as (n3 & hd3 & hn3 & _ & hk3).
    rewrite (decode_cert_at0 _ _ _ hdc) in hd3. injection hd3 as <-.
    exists q0. split; [apply in_xs_plain; [apply hi1; now left|exact I|exact hcn0]|]. now split.
  Qed.

  Lemma quot_kind_class n kd : quot_kind_of n = Some kd ->
    match kd with QType => RInd | QCtor => RCtor quot_name 0 | _ => RConst end =
    if name_eqb n quot_name then RInd else if name_eqb n quot_mk_name then RCtor quot_name 0 else RConst.
  Proof.
    unfold quot_kind_of. destruct (name_eqb n quot_name); [now intros [= <-]|].
    destruct (name_eqb n quot_mk_name); [now intros [= <-]|].
    destruct (name_eqb n quot_lift_name); [now intros [= <-]|].
    destruct (name_eqb n quot_ind_name); [now intros [= <-]|discriminate].
  Qed.

  (** The class of the name of a declaration of [Σ]. *)
  Lemma entry_class k d n m r :
    In (k, d) (Env.declarations Σ) -> decode_kn k = Some (n, m, r) ->
    has_class xs (canon_name n) (if r then RRec else if is_ind_decl d then RInd else RConst).
  Proof.
    intros hin hd. destruct (decode_not_cert _ _ _ _ hd) as [hq hc].
    destruct (entry_of _ _ hin) as (s & s' & he & _).
    destruct (negb r && is_quot_primitive_name n) eqn:f1.
    - apply andb_prop in f1 as [hr f1]. destruct r; [discriminate|]. clear hr.
      destruct (entry_quot _ _ _ _ _ _ _ _ he hq hc hd f1) as (hk & cd & hl).
      apply lookup_In in hl.
      destruct (cert_chain _ _ _ _ hl eq_refl (decode_cert_of _ _ _ hd)) as (q0 & hq0 & hn0 & hk0).
      exists (XDQuot q0). split; [exact hq0|]. cbn [decl_class]. split; [exact hn0|].
      rewrite (quot_kind_class _ _ hk0).
      destruct hk as [(mb & -> & hok)|(c & -> & hok)].
      + destruct (quot_block_ok_inv _ _ hok) as (n0 & mask & _ & _ & hd0 & _ & _ & _ & _ & ->).
        rewrite hd in hd0. injection hd0 as -> _. reflexivity.
      + destruct (quot_const_ok_inv _ _ hok) as (n0 & mask & hd0 & hn).
        rewrite hd in hd0. injection hd0 as <- _. destruct hn as [->| ->]; reflexivity.
    - destruct (entry_gen _ _ _ _ _ _ _ _ _ he hq hc hd f1) as (ns & hns & _ & hg).
        unfold names_at in hns. destruct (lookup G (if r then kn_rec n 0 else kn n 0)) as [d0|] eqn:hl; [|discriminate].
        destruct (Bool.eqb (is_ind_decl d0) (is_ind_decl d)) eqn:hk; [|discriminate]. apply eqb_prop in hk.
        apply lookup_In in hl.
        assert (hd0 : decode_kn (if r then kn_rec n 0 else kn n 0) = Some (n, 0%N, r))
          by (destruct r; [apply decode_kn_rec|apply decode_kn_kn]).
        destruct (mask0_in _ _ _ _ hl hd0 f1) as (ns0 & _ & _ & h0). rewrite <- hk.
        destruct d0 as [c0|mb0].
        * destruct r.
          -- destruct h0 as (ki & x & hb & j & hj & hx). exists (XDInd j). split; [exact hj|]. cbn [decl_class].
             right; right. split; [|reflexivity]. destruct (back_rec_name _ _ _ _ _ _ hb) as (n' & hd' & hn' & _).
             rewrite decode_kn_rec in hd'. injection hd' as <-. rewrite <- hn'. now apply in_map.
          -- destruct h0 as (x & hb & hx). exists (XDConst x). split; [exact hx|]. cbn [decl_class is_ind_decl].
             split; [|reflexivity]. destruct (back_const_name _ _ _ _ _ hb) as (n' & hd' & hn' & _).
             rewrite decode_kn_kn in hd'. injection hd' as <-. exact hn'.
        * destruct h0 as (x & hb & j & hj & hx). destruct (back_ind_name _ _ _ _ _ hb) as (n' & hd' & hn' & _).
          destruct r; [rewrite decode_kn_rec in hd'; discriminate|].
          rewrite decode_kn_kn in hd'. injection hd' as <-.
          exists (XDInd j). split; [exact hj|]. cbn [decl_class is_ind_decl]. left. split; [|reflexivity].
          rewrite <- hn', <- hx. reflexivity.
  Qed.

  (** A reference that reads names a declaration of the read-back, of its
      class ([ref_name] checks the kind of the declaration). *)
  Lemma ref_has_class t n m :
    ref_name G t = Some n -> ref_mask t = Some m ->
    exists c, has_class xs n c /\ erase_term (ref_head t) = class_erase n m c.
  Proof.
    unfold ref_mask. destruct t; cbn [ref_name ref_kn]; try discriminate.
    - (* tConst *)
      rename c into k.
      destruct (lookup G k) as [[cb|mb]|] eqn:hl; try discriminate.
      destruct (decode_kn k) as [[[nk mk] r]|] eqn:hd; [|discriminate]. intros [= <-] [= <-].
      apply lookup_In in hl. pose proof (entry_class _ _ _ _ _ hl hd) as hc.
      exists (if r then RRec else RConst). split; [exact hc|].
      cbn [ref_head erase_term]. rewrite (canon_kn_decode _ _ _ _ hd). now destruct r.
    - (* tInd *)
      destruct ind as [k [|ii]]; [|discriminate]. cbn [ref_kn inductive_mind inductive_ind].
      destruct (lookup G k) as [[cb|mb]|] eqn:hl; try discriminate.
      unfold decl_name_of. destruct (decode_kn k) as [[[nk mk] [|]]|] eqn:hd; try discriminate.
      intros [= <-] [= <-]. apply lookup_In in hl. pose proof (entry_class _ _ _ _ _ hl hd) as hc.
      exists RInd. split; [exact hc|]. cbn [ref_head erase_term]; unfold canon_ind; cbn [inductive_mind inductive_ind].
      rewrite (canon_kn_decode _ _ _ _ hd). reflexivity.
    - (* tConstruct *)
      destruct ind as [k [|ii]]; [|discriminate]. cbn [ref_kn inductive_mind inductive_ind].
      unfold ctor_name. destruct (lookup G k) as [[cb|mb]|] eqn:hl; try discriminate.
      destruct (Env.ind_bodies mb) as [|b [|]] eqn:hb; try discriminate.
      destruct (nth_error (Env.ind_ctors b) idx) as [cd|] eqn:hcd; [|discriminate].
      destruct (is_quot_kn k && _) eqn:hqk; [discriminate|]. intros [= <-].
      destruct (decode_kn k) as [[[nk mk] r]|] eqn:hd; [|discriminate]. intros [= <-].
      apply lookup_In in hl. destruct (decode_not_cert _ _ _ _ hd) as [hq hc].
      destruct (entry_of _ _ hl) as (s & s' & he & [hi1 _]).
      destruct (negb r && is_quot_primitive_name nk) eqn:f1.
      + apply andb_prop in f1 as [hr f1]. destruct r; [discriminate|]. clear hr.
        destruct (entry_quot _ _ _ _ _ _ _ _ he hq hc hd f1) as ([(mb' & e & hok)|(c' & e & _)] & _); [|discriminate e].
        injection e as <-.
        destruct (quot_block_ok_inv _ _ hok) as (n0 & mask & b0 & c0 & hd0 & hm & hb0 & hc0 & hn0 & hnq).
        rewrite hd in hd0. injection hd0 as <- <-. rewrite hb in hb0. injection hb0 as <-.
        rewrite hc0 in hcd. destruct idx as [|[]]; try discriminate. injection hcd as <-.
        subst nk.
        assert (hkq : is_quot_kn k = true).
        { rewrite (decode_kn_spec _ _ _ _ hd). unfold is_quot_kn.
          destruct mk as [|[|[]|]]; cbn in hm; try discriminate; try lia; reflexivity. }
        rewrite hkq in hqk. cbn [andb negb] in hqk.
        destruct (lookup G (quot_mk_cert k)) as [cq|] eqn:hcq; [|discriminate]. apply lookup_In in hcq.
        assert (hdq : decode_cert (quot_mk_cert k) = Some (quot_mk_name, mk)).
        { unfold quot_mk_cert, decode_cert. rewrite hd. cbn [snd].
          change (MPfile ["LeanDirect"], snd (kn quot_mk_name mk)) with (kn quot_mk_name mk).
          now rewrite decode_kn_kn. }
        destruct (cert_chain _ _ _ _ hcq eq_refl hdq) as (q0 & hq0 & hn0' & hk0).
        exists (RCtor quot_name 0). split.
        * exists (XDQuot q0). split; [exact hq0|]. cbn [decl_class]. rewrite hn0, name_of_string_quot_mk.
          split; [exact hn0'|]. cbn in hk0. now injection hk0 as <-.
        * cbn [ref_head erase_term]; unfold canon_ind; cbn [inductive_mind inductive_ind]. rewrite (canon_kn_decode _ _ _ _ hd).
          reflexivity.
      + destruct (entry_gen _ _ _ _ _ _ _ _ _ he hq hc hd f1) as (ns & _ & _ & hg).
        destruct hg as (-> & x & hbx & hcn & h0 & hm0).
        destruct (back_ind_name _ _ _ _ _ hbx) as (n' & hd' & hxn & _ & hxr & b' & hb' & hcs).
        rewrite hd in hd'. injection hd' as <-. rewrite hb in hb'. injection hb' as <-. cbn [be_mask] in *.
        destruct (omap_nth _ _ _ _ _ hcs hcd) as (xc & hxc & hnth).
        destruct (back_ctor_spec _ _ _ _ _ _ _ hxc) as (_ & _ & _ & hxcn).
        assert (hn : nth_error (map xk_name (xi_ctors x)) idx = Some (name_of_string (Env.cstr_name cd)))
          by (rewrite nth_error_map, hnth; cbn; now rewrite hxcn).
        exists (RCtor (canon_name nk) idx). split.
        2: { cbn [ref_head erase_term]; unfold canon_ind; cbn [inductive_mind inductive_ind]. rewrite (canon_kn_decode _ _ _ _ hd).
             reflexivity. }
        destruct (N.eq_dec mk 0) as [->|hne].
        * rewrite (h0 eq_refl) in hi1. destruct (in_xs_ind x ltac:(apply hi1; now left) hcn hxr) as (j & hj & hjx).
          exists (XDInd j). split; [exact hj|]. cbn [decl_class]. right; left. exists idx.
          rewrite <- hjx in hn, hxn. cbn in hn, hxn. split; [exact hn|]. now rewrite hxn.
        * destruct (hm0 hne) as (i & hfi & hsame). pose proof (same_at_eq _ _ _ _ hcn hsame) as hci.
          destruct (canon_ind_inv _ _ _ _ hci) as (x' & _ & e & _ & _ & _ & hxn' & hcn').
          injection e as <-. cbn [without_recs xi_name xi_ctors] in hxn', hcn'.
          destruct (ri_decls_find _ _ _ hfi) as [hid hkey]. apply name_key_inj in hkey. cbn [xdecl_name] in hkey.
          destruct (omap_In _ _ _ _ hLds hid) as (y & hy & hyL).
          destruct (canon_ind_inv _ _ _ _ hy) as (j & _ & -> & _ & _ & _ & hjn & hjc).
          exists (XDInd j). split; [now apply hLx|]. cbn [decl_class]. right; left. exists idx. split.
          -- rewrite hjc, <- hcn'. exact hn.
          -- now rewrite hjn, <- hkey.
  Qed.
End EnvRead.

(** ** Two environments read back alike resolve names alike *)

Theorem heads_agree_of_back ds Σ Σ' xs :
  back_x ds Σ = Some xs -> back_x ds Σ' = Some xs -> canon_x ds = Some xs ->
  heads_agree (benv_of Σ) (benv_of Σ').
Proof.
  intros hb hb' hc. destruct (canon_x_spec _ _ hc) as (L & hLds & hLnd & hLx).
  destruct (back_x_inv _ _ _ hb) as (hnd & stF & A & hf & ha & hcw).
  destruct (back_x_inv _ _ _ hb') as (hnd' & stF' & A' & hf' & ha' & hcw').
  intros t t' n m hn hn' hm hm'.
  destruct (ref_has_class _ _ _ _ hLx hLds _ _ hf ha hcw _ _ _ hn hm) as (c & hcl & ->).
  destruct (ref_has_class _ _ _ _ hLx hLds _ _ hf' ha' hcw' _ _ _ hn' hm') as (c' & hcl' & ->).
  now rewrite (has_class_unique _ _ hLnd hLx _ _ _ hcl hcl').
Qed.

(** ** A block refers to itself at its own instance *)

Lemma popcount_div2 m : popcount m = (if N.testbit m 0 then 1 else 0) + popcount (N.div2 m).
Proof. destruct m as [|[p|p|]]; reflexivity. Qed.

Lemma length_filter_map {A B} (f : B -> bool) (g : A -> B) l :
  List.length (filter f (map g l)) = List.length (filter (fun x => f (g x)) l).
Proof. induction l as [|a l ih]; cbn; [reflexivity|]. destruct (f (g a)); cbn; now rewrite ih. Qed.

Lemma popcount_count n m :
  N.shiftr m (N.of_nat n) = 0%N -> popcount m = List.length (filter (fun i => N.testbit m (N.of_nat i)) (seq 0 n)).
Proof.
  induction n as [|n ih] in m |- *.
  - rewrite N.shiftr_0_r. now intros ->.
  - intros hs. rewrite popcount_div2. change (seq 0 (S n)) with (0 :: seq 1 n). rewrite <- seq_shift.
    rewrite (ih (N.div2 m)).
    + assert (e : forall i, N.testbit m (N.of_nat (S i)) = N.testbit (N.div2 m) (N.of_nat i)).
      { intros i. rewrite N.div2_div, N.div2_bits. f_equal. lia. }
      cbn [filter]. change (N.of_nat 0) with 0%N.
      destruct (N.testbit m 0); cbn [List.length]; rewrite length_filter_map; cbv beta;
        rewrite (filter_ext (fun x => N.testbit m (N.of_nat (S x))) (fun i => N.testbit (N.div2 m) (N.of_nat i)) e);
        reflexivity.
    + rewrite N.div2_spec, N.shiftr_shiftr. replace (1 + N.of_nat n)%N with (N.of_nat (S n)) by lia. exact hs.
Qed.

Lemma length_filter_negb {A} (f : A -> bool) l :
  List.length (filter f l) + List.length (filter (fun x => negb (f x)) l) = List.length l.
Proof. induction l as [|a l ih]; cbn; [reflexivity|]. destruct (f a); cbn; lia. Qed.

Lemma length_filter_combine {B} (p : nat -> bool) (l : list nat) (ns : list B) :
  List.length l = List.length ns ->
  List.length (filter (fun '(i, _) => p i) (combine l ns)) = List.length (filter p l).
Proof.
  induction l as [|i l ih] in ns |- *; destruct ns as [|n ns]; cbn; try discriminate; [reflexivity|].
  intros e. destruct (p i); cbn; rewrite ih; auto.
Qed.

Lemma length_unmasked_at ns m :
  List.length (unmasked_at ns m) = List.length (filter (fun i => negb (N.testbit m (N.of_nat i))) (seq 0 (List.length ns))).
Proof.
  unfold unmasked_at. rewrite length_map.
  apply (length_filter_combine (fun i => negb (N.testbit m (N.of_nat i)))). now rewrite length_seq.
Qed.

Lemma lean_of_universe_lvar be x n :
  nth_error (unmasked be) x = Some n -> lean_of_universe be (Universe.of_level (Level.lvar x)) = Some (LvParam n).
Proof. intros h. unfold lean_of_universe. cbn. now rewrite h. Qed.

Definition unm (m : N) : nat * lean_name -> bool := fun '(i, _) => negb (N.testbit m (N.of_nat i)).

Lemma instance_own be (l : list (nat * lean_name)) i j :
  map fst l = seq i (List.length l) ->
  (forall p n, nth_error (map snd (filter (unm (be_mask be)) l)) p = Some n -> nth_error (unmasked be) (j + p) = Some n) ->
  lean_of_instance_from be (be_mask be) i (List.length l)
    (map (fun x => Universe.of_level (Level.lvar x)) (seq j (List.length (filter (unm (be_mask be)) l)))) =
  Some (map (fun '(i, n) => if N.testbit (be_mask be) (N.of_nat i) then LvZero else LvParam n) l).
Proof.
  induction l as [|[i0 n0] l ih] in i, j |- *; cbn [List.length map lean_of_instance_from]; intros hf hn;
    [reflexivity|].
  cbn [map fst seq] in hf. injection hf as -> hf.
  cbn [filter unm] in hn |- *. destruct (N.testbit (be_mask be) (N.of_nat i)) eqn:hb; cbn [negb] in hn |- *.
  - rewrite (ih (S i) j hf hn). reflexivity.
  - cbn [List.length seq map]. rewrite (lean_of_universe_lvar be j n0).
    + rewrite (ih (S i) (S j) hf); [reflexivity|]. intros p n h. replace (S j + p) with (j + S p) by lia. apply (hn (S p)). exact h.
    + rewrite <- (Nat.add_0_r j). apply (hn 0). reflexivity.
Qed.

Lemma map_fst_combine {A B} (l : list A) (l' : list B) : List.length l = List.length l' -> map fst (combine l l') = l.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l'; cbn; try discriminate; [reflexivity|]. intros e. f_equal. auto.
Qed.

(** The hypothesis of [back_ind_inj]. *)
Lemma own_reference G be k mb n :
  lookup G k = Some (Env.InductiveDecl mb) -> univs_ok be (Env.ind_universes mb) = true ->
  decode_kn k = Some (n, be_mask be, false) ->
  reference_of G be true k (own_instance be) = Some (be_mask be, own_levels be).
Proof.
  intros hl hu hd. unfold reference_of, univ_arity. rewrite hd, hl. cbn [is_ind_decl Bool.eqb decl_universes].
  unfold univs_ok in hu. destruct (Env.ind_universes mb) as [|[names cs]]; [discriminate|].
  apply andb_prop in hu as [hu _]. apply andb_prop in hu as [hu _]. apply andb_prop in hu as [hs hn].
  apply N.eqb_eq in hs. apply Nat.eqb_eq in hn.
  set (N := List.length (be_names be)) in *.
  assert (ha : List.length names + popcount (be_mask be) = N).
  { rewrite hn. unfold unmasked. rewrite length_unmasked_at, (popcount_count _ _ hs), Nat.add_comm.
    rewrite (length_filter_negb (fun i => N.testbit (be_mask be) (N.of_nat i))). apply length_seq. }
  rewrite ha. replace (N.shiftr (be_mask be) (N.of_nat N) =? 0)%N with true by (symmetry; now apply N.eqb_eq).
  unfold lean_of_instance, own_instance, own_levels.
  set (l := combine (seq 0 N) (be_names be)).
  assert (hlen : List.length l = N) by (unfold l; rewrite length_combine, length_seq; lia).
  assert (hfst : map fst l = seq 0 (List.length l)) by (rewrite hlen; apply map_fst_combine; now rewrite length_seq).
  assert (hum : unmasked be = map snd (filter (unm (be_mask be)) l)) by reflexivity.
  rewrite hum, length_map. rewrite <- hlen at 1. rewrite (instance_own be l 0 0 hfst); [reflexivity|].
  intros p n' h. now rewrite hum.
Qed.

(** ** Declarations read back alike *)

Lemma entry_decodes ri G s k d s' :
  back_entry ri G s (k, d) = inr s' -> is_quot_cert k = false -> is_ctor_params_cert k = false ->
  exists n m r, decode_kn k = Some (n, m, r).
Proof.
  unfold back_entry, need, check, bfail. intros h hq hc. rewrite hq, hc in h. cbv beta iota zeta in h.
  destruct (decode_kn k) as [[[n m] r]|]; [now exists n, m, r|discriminate h].
Qed.

Lemma back_ind_univs G be k mb x : back_ind G be k mb = Some x -> univs_ok be (Env.ind_universes mb) = true.
Proof.
  unfold back_ind. destruct (is_quot_kn k); [discriminate|].
  destruct (decode_kn k) as [[[n m] []]|]; try discriminate.
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [discriminate|] end.
  apply orb_false_iff in hc as [hc _]. apply orb_false_iff in hc as [_ hu]. now apply negb_false_iff in hu.
Qed.

Lemma canon_kn_cert k : is_quot_cert k = true -> canon_kn k = k.
Proof.
  intros h. unfold canon_kn. destruct (decode_kn k) as [[[n m] r]|] eqn:hd; [|reflexivity].
  apply decode_not_cert in hd. now rewrite (proj1 hd) in h.
Qed.

Lemma canon_kn_not_cert k n m r : decode_kn k = Some (n, m, r) -> is_quot_cert (canon_kn k) = false.
Proof. intros hd. rewrite (canon_kn_decode _ _ _ _ hd). now destruct r. Qed.

Lemma canon_kn_decoded k k' n m r n' m' r' :
  decode_kn k = Some (n, m, r) -> decode_kn k' = Some (n', m', r') -> canon_kn k = canon_kn k' ->
  r = r' /\ m = m' /\ canon_name n = canon_name n'.
Proof.
  intros hd hd' e. rewrite (canon_kn_decode _ _ _ _ hd), (canon_kn_decode _ _ _ _ hd') in e.
  apply (f_equal decode_kn) in e.
  destruct r, r'; rewrite ?decode_kn_kn, ?decode_kn_rec in e; inversion e; subst; auto.
Qed.

(** What a declaration that is not a certificate or a quotient primitive
    reads as at the universe parameters [ns], and what determines the
    reading: the read-back [xs] at mask 0, the input at a mask [m <> 0]. *)
Definition reads_as (ds xs : list xdecl) (G : benv) (k : kername) (n : lean_name) (m : N) (r : bool)
    (d : Env.global_decl) (ns : list lean_name) : Prop :=
  let be := {| be_names := ns; be_mask := m |} in
  match d with
  | Env.ConstantDecl c =>
    if r then
      exists ki x, back_rec G be k c = Some (ki, x) /\
      (exists j x0, In (XDInd j) xs /\ In x0 (xi_recs j) /\ xrec_name x0 = canon_name n /\ xrec_univs x0 = ns /\
         (m = 0%N -> x0 = x)) /\
      (m <> 0%N -> exists i rr, KernameMap.find (name_key (canon_name n)) (ri_recs (raw_input_of ds)) = Some (i, rr) /\
         canon_rec_at (heads_of ds) (map (fun c => canon_name (xk_name c)) (xi_ctors i)) m rr = Some x)
    else
      exists x, back_const G be k c = Some x /\
      (exists x0, In (XDConst x0) xs /\ xc_name x0 = canon_name n /\ xc_univs x0 = ns /\ (m = 0%N -> x0 = x)) /\
      (m <> 0%N -> exists raw, KernameMap.find (name_key (canon_name n)) (ri_decls (raw_input_of ds)) = Some raw /\
         canon_decl_at (heads_of ds) m raw = Some (XDConst x))
  | Env.InductiveDecl mb =>
    r = false /\ exists x, back_ind G be k mb = Some x /\
    (exists j, In (XDInd j) xs /\ xi_name j = canon_name n /\ xi_univs j = ns /\ (m = 0%N -> without_recs j = x)) /\
    (m <> 0%N -> exists i, KernameMap.find (name_key (canon_name n)) (ri_decls (raw_input_of ds)) = Some (XDInd i) /\
       canon_decl_at (heads_of ds) m (XDInd (without_recs i)) = Some (XDInd x))
  end.

Section EnvRead2.
  Context (ds xs : list xdecl) (Σ : Env.global_env).
  Context (stF : bstate) (A : list xdecl) (hnd : NoDup (map fst (Env.declarations Σ)))
    (hfold : fold_left (step_entry (raw_input_of ds) (benv_of Σ)) (List.rev (Env.declarations Σ))
               (inr {| bs_decls := []; bs_recs := [] |}) = inr stF)
    (hatt : attach_all (heads_of ds) (List.rev (bs_recs stF)) (List.rev (bs_decls stF)) = inr A)
    (hcw : canon_x_with (heads_of ds) 0 A = Some xs).

  Local Abbreviation G := (benv_of Σ).

  Lemma gen_reading k d n m r :
    In (k, d) (Env.declarations Σ) -> decode_kn k = Some (n, m, r) -> gen_flags n r ->
    exists ns, names_at G (if r then kn_rec n 0 else kn n 0) (is_ind_decl d) = Some ns /\ names_unique ns = true /\
      reads_as ds xs G k n m r d ns.
  Proof.
    intros hin hd f1. destruct (decode_not_cert _ _ _ _ hd) as [hq hc].
    destruct (entry_of _ _ _ hfold _ _ hin) as (s & s' & he & _).
    destruct (entry_gen _ _ _ _ _ _ _ _ _ he hq hc hd f1) as (ns & hns & hu & hg).
    exists ns. split; [exact hns|]. split; [exact hu|].
    set (k0 := if r then kn_rec n 0 else kn n 0) in hns.
    assert (hd0 : decode_kn k0 = Some (n, 0%N, r)) by (unfold k0; destruct r; [apply decode_kn_rec|apply decode_kn_kn]).
    unfold names_at in hns. destruct (lookup G k0) as [d0|] eqn:hl; [|discriminate].
    destruct (Bool.eqb (is_ind_decl d0) (is_ind_decl d)) eqn:hk; [|discriminate]. apply eqb_prop in hk.
    pose proof (lookup_In _ _ _ hl) as hin0.
    destruct (mask0_in _ _ _ _ _ hfold hatt hcw _ _ _ _ hin0 hd0 f1) as (ns0 & hns0 & _ & h0).
    unfold names_at in hns0. rewrite hl, hk, eqb_reflx in hns0. assert (ns0 = ns) as -> by congruence. clear hns0.
    (* at mask 0 the entry is its own mask-0 declaration *)
    assert (hself : m = 0%N -> k = k0 /\ d0 = d).
    { intros ->. pose proof (decode_kn_spec _ _ _ _ hd) as ek. assert (k = k0) as <- by (unfold k0; exact ek).
      split; [reflexivity|]. rewrite (In_lookup _ _ _ hnd hin) in hl. congruence. }
    unfold gen_read in hg. unfold reads_as. destruct d as [c|mb], d0 as [c0|mb0]; cbn [is_ind_decl] in hk; try discriminate hk.
    - destruct r.
      + destruct hg as (ki & x & hb & _ & hm). exists ki, x. split; [exact hb|]. split.
        * destruct h0 as (ki0 & x0 & hb0 & j & hj & hx0).
          destruct (back_rec_name _ _ _ _ _ _ hb0) as (n0 & hd0' & hn0 & hu0). rewrite hd0 in hd0'. injection hd0' as <-.
          exists j, x0. split; [exact hj|]. split; [exact hx0|]. split; [exact hn0|]. split; [rewrite hu0; apply unmasked_at_0|].
          intros hm0. destruct (hself hm0) as [ek ed]. injection ed as ->. subst m. rewrite <- ek in hb0. congruence.
        * intros hne. destruct (hm hne) as (i & rr & hfi & hcr & hsr). exists i, rr. split; [exact hfi|].
          exact (same_rec_at_eq _ _ _ _ _ hcr hsr).
      + destruct hg as (x & hb & hcn & _ & hm). exists x. split; [exact hb|]. split.
        * destruct h0 as (x0 & hb0 & hx0).
          destruct (back_const_name _ _ _ _ _ hb0) as (n0 & hd0' & hn0 & hu0). rewrite hd0 in hd0'. injection hd0' as <-.
          exists x0. split; [exact hx0|]. split; [exact hn0|]. split; [rewrite hu0; apply unmasked_at_0|].
          intros hm0. destruct (hself hm0) as [ek ed]. injection ed as ->. subst m. rewrite <- ek in hb0. congruence.
        * intros hne. destruct (hm hne) as (raw & hfi & hsa). exists raw. split; [exact hfi|].
          exact (same_at_eq _ _ _ _ hcn hsa).
    - destruct hg as (hr & x & hb & hcn & _ & hm). split; [exact hr|]. exists x. split; [exact hb|]. split.
      + destruct h0 as (x0 & hb0 & j & hj & hjx).
        destruct (back_ind_name _ _ _ _ _ hb0) as (n0 & hd0' & hn0 & hu0 & _). rewrite hd0 in hd0'. injection hd0' as <-.
        exists j. split; [exact hj|].
        split; [rewrite <- hn0, <- hjx; reflexivity|]. split; [rewrite <- (unmasked_at_0 ns); change (xi_univs j = unmasked {| be_names := ns; be_mask := 0 |}); rewrite <- hu0, <- hjx; reflexivity|].
        intros hm0. destruct (hself hm0) as [ek ed]. injection ed as ->. subst m. rewrite <- ek in hb0. congruence.
      + intros hne. destruct (hm hne) as (i & hfi & hsa). exists i. split; [exact hfi|].
        exact (same_at_eq _ _ _ _ hcn hsa).
  Qed.

  (** A quotient certificate: its reading, and the certificate at mask 0
      in [xs] with the same universe parameters. *)
  Lemma cert_reading k d :
    In (k, d) (Env.declarations Σ) -> is_quot_cert k = true ->
    exists n m c ns q, decode_cert k = Some (n, m) /\ d = Env.ConstantDecl c /\
      names_at G (fst k, snd (kn n 0)) false = Some ns /\ names_unique ns = true /\
      back_quot_cert G {| be_names := ns; be_mask := m |} k c = Some q /\
      (exists q0, In (XDQuot q0) xs /\ xq_name q0 = canon_name n /\ xq_univs q0 = ns /\ (m = 0%N -> q0 = q)) /\
      (m <> 0%N -> exists raw, KernameMap.find (name_key (canon_name n)) (ri_decls (raw_input_of ds)) = Some raw /\
         canon_decl_at (heads_of ds) m raw = Some (XDQuot q)).
  Proof.
    intros hin hq. destruct (entry_of _ _ _ hfold _ _ hin) as (s & s' & he & [hi1 _]).
    destruct (entry_cert _ _ _ _ _ _ he hq) as (n & m & c & ns & q & hdc & -> & hns & hu & hb & hcn & h0 & hm).
    exists n, m, c, ns, q. split; [exact hdc|]. split; [reflexivity|]. split; [exact hns|]. split; [exact hu|].
    split; [exact hb|]. split.
    - set (kc0 := (fst k, snd (kn n 0))) in hns.
      unfold names_at in hns. destruct (lookup G kc0) as [d1|] eqn:hl; [|discriminate].
      apply lookup_In in hl. destruct (entry_of _ _ _ hfold _ _ hl) as (s0 & s0' & he0 & [hi0 _]).
      destruct (entry_cert _ _ _ _ _ _ he0 (is_quot_cert_at0 _ _ hq))
        as (n2 & m2 & c0 & ns0 & q0 & hdc0 & e0 & hns0 & _ & hb0 & hcn0 & h00 & _).
      unfold kc0 in hdc0. rewrite (decode_cert_at0 _ _ _ hdc) in hdc0. injection hdc0 as <- <-.
      assert (ns0 = ns) as ->.
      { unfold names_at in hns0. change (fst kc0, snd (kn n 0)) with kc0 in hns0.
        rewrite (In_lookup _ _ _ hnd hl) in hns0. congruence. }
      destruct (back_quot_cert_name _ _ _ _ _ hb0) as (n3 & hd3 & hn3 & hu3 & _).
      unfold kc0 in hd3. rewrite (decode_cert_at0 _ _ _ hdc) in hd3. injection hd3 as <-.
      exists q0. split; [apply in_xs_plain with (ds := ds) (stF := stF) (A := A); auto; apply hi0; rewrite (h00 eq_refl); now left|].
      split; [exact hn3|]. split; [rewrite hu3; apply unmasked_at_0|].
      intros ->. assert (hk0 : kc0 = k).
      { unfold kc0. apply decode_cert_spec in hdc. destruct k as [mp l]. cbn [fst snd] in *. now rewrite hdc. }
      rewrite hk0 in hl. pose proof (In_lookup _ _ _ hnd hl) as l1. pose proof (In_lookup _ _ _ hnd hin) as l2.
      rewrite l1 in l2. injection l2 as l2. assert (c0 = c) as -> by congruence.
      unfold kc0 in hb0. rewrite <- hk0 in hb. unfold kc0 in hb. congruence.
    - intros hne. destruct (hm hne) as (raw & hfi & hsa). exists raw. split; [exact hfi|].
      exact (same_at_eq _ _ _ _ hcn hsa).
  Qed.
End EnvRead2.

(** ** The theorem *)

(** The [Quot] block and the constants [Quot.lift] and [Quot.ind]: fixed
    terms, compared with [LeanQuotient]'s, not read (recognised as
    [back_entry] does, [is_quot_primitive_name]). *)
Definition quot_fixed (k : kername) : bool :=
  match decode_kn k with
  | Some (n, _, false) => is_quot_primitive_name n
  | _ => false
  end.

(** The universe parameters and mask that [back_entry] reads the
    declaration [d] of kernel name [k] at: the mask of [k], and the
    universe parameters of the declaration of its name at mask 0 (of the
    same kind; for a quotient certificate, the certificate at mask 0). *)
Definition decl_env (G : benv) (k : kername) (d : Env.global_decl) : option back_env :=
  if is_quot_cert k then
    match decode_cert k with
    | Some (n, m) => option_map (fun ns => {| be_names := ns; be_mask := m |}) (names_at G (fst k, snd (kn n 0)) false)
    | None => None
    end
  else
    match decode_kn k with
    | Some (n, m, r) =>
      option_map (fun ns => {| be_names := ns; be_mask := m |}) (names_at G (if r then kn_rec n 0 else kn n 0) (is_ind_decl d))
    | None => None
    end.

Lemma decl_env_cert G k d n m ns :
  is_quot_cert k = true -> decode_cert k = Some (n, m) -> names_at G (fst k, snd (kn n 0)) false = Some ns ->
  decl_env G k d = Some {| be_names := ns; be_mask := m |}.
Proof. intros hq hdc hns. unfold decl_env. now rewrite hq, hdc, hns. Qed.

Lemma decl_env_gen G k d n m r ns :
  is_quot_cert k = false -> decode_kn k = Some (n, m, r) ->
  names_at G (if r then kn_rec n 0 else kn n 0) (is_ind_decl d) = Some ns ->
  decl_env G k d = Some {| be_names := ns; be_mask := m |}.
Proof. intros hq hd hns. unfold decl_env. now rewrite hq, hd, hns. Qed.

(** What the read-back does not determine, by the class of the kernel
    name: [LeanErase.erase_cert] for a quotient certificate, [erase_rec]
    for a recursor, [erase_const] for a constant, [erase_ind] for an
    inductive block. *)
Definition erase_decl (G : benv) (be : back_env) (k : kername) (d : Env.global_decl) : Env.global_decl :=
  match d with
  | Env.ConstantDecl c =>
    Env.ConstantDecl (if is_quot_cert k then erase_cert c
                      else match decode_kn k with Some (_, _, true) => erase_rec G k c | _ => erase_const c end)
  | Env.InductiveDecl m => Env.InductiveDecl (erase_ind G be k m)
  end.

Lemma gen_flags_of k n m r : decode_kn k = Some (n, m, r) -> quot_fixed k = false -> gen_flags n r.
Proof.
  intros hd hq. unfold quot_fixed in hq. rewrite hd in hq. unfold gen_flags. destruct r; [reflexivity|exact hq].
Qed.

Section Two.
  Context (ds xs L : list xdecl) (hLnd : NoDup (all_names L)) (hLx : forall x, In x xs <-> In x L)
    (hLds : omap (canon_decl_at (heads_of ds) 0) ds = Some L).
  Context (Σ Σ' : Env.global_env) (stF stF' : bstate) (A A' : list xdecl)
    (hnd : NoDup (map fst (Env.declarations Σ))) (hnd' : NoDup (map fst (Env.declarations Σ')))
    (hf : fold_left (step_entry (raw_input_of ds) (benv_of Σ)) (List.rev (Env.declarations Σ))
            (inr {| bs_decls := []; bs_recs := [] |}) = inr stF)
    (hf' : fold_left (step_entry (raw_input_of ds) (benv_of Σ')) (List.rev (Env.declarations Σ'))
            (inr {| bs_decls := []; bs_recs := [] |}) = inr stF')
    (ha : attach_all (heads_of ds) (List.rev (bs_recs stF)) (List.rev (bs_decls stF)) = inr A)
    (ha' : attach_all (heads_of ds) (List.rev (bs_recs stF')) (List.rev (bs_decls stF')) = inr A')
    (hcw : canon_x_with (heads_of ds) 0 A = Some xs) (hcw' : canon_x_with (heads_of ds) 0 A' = Some xs)
    (hag : heads_agree (benv_of Σ) (benv_of Σ')).

  Lemma not_cert_decodes S stS k d :
    fold_left (step_entry (raw_input_of ds) (benv_of S)) (List.rev (Env.declarations S))
      (inr {| bs_decls := []; bs_recs := [] |}) = inr stS ->
    In (k, d) (Env.declarations S) -> is_quot_cert k = false -> is_ctor_params_cert k = false ->
    exists n m r, decode_kn k = Some (n, m, r).
  Proof.
    intros hfS hin hq hc. destruct (entry_of _ _ _ hfS _ _ hin) as (s & s' & he & _).
    exact (entry_decodes _ _ _ _ _ _ he hq hc).
  Qed.

  Theorem decl_read_inj k d k' d' :
    In (k, d) (Env.declarations Σ) -> In (k', d') (Env.declarations Σ') -> canon_kn k = canon_kn k' ->
    is_ctor_params_cert k = false -> is_ctor_params_cert k' = false -> quot_fixed k = false -> quot_fixed k' = false ->
    exists be, decl_env (benv_of Σ) k d = Some be /\ decl_env (benv_of Σ') k' d' = Some be /\
      names_unique (be_names be) = true /\ decl_equiv (erase_decl (benv_of Σ) be k d) (erase_decl (benv_of Σ') be k' d').
  Proof.
    intros hin hin' hck hc hc' hqf hqf'.
    destruct (is_quot_cert k) eqn:hq; destruct (is_quot_cert k') eqn:hq'.
    - (* two quotient certificates *)
      rewrite (canon_kn_cert _ hq), (canon_kn_cert _ hq') in hck. subst k'.
      destruct (cert_reading _ _ _ _ _ hnd hf ha hcw _ _ hin hq)
        as (n & m & c & ns & q & hdc & -> & hns & hu & hb & (q0 & hq0 & hn0 & hu0 & hm0) & hm).
      destruct (cert_reading _ _ _ _ _ hnd' hf' ha' hcw' _ _ hin' hq')
        as (n' & m' & c' & ns' & q' & hdc' & -> & hns' & hu' & hb' & (q0' & hq0' & hn0' & hu0' & hm0') & hm').
      rewrite hdc in hdc'. injection hdc' as <- <-.
      pose proof (same_named _ _ hLnd hLx _ _ hq0 hq0' ltac:(cbn; congruence)) as e0. injection e0 as <-.
      assert (ns' = ns) as -> by congruence.
      assert (q' = q) as ->.
      { destruct (N.eq_dec m 0) as [->|hne]; [now rewrite <- (hm0 eq_refl), <- (hm0' eq_refl)|].
        destruct (hm hne) as (raw & hr & hcr). destruct (hm' hne) as (raw' & hr' & hcr').
        rewrite hr in hr'. injection hr' as <-. congruence. }
      exists {| be_names := ns; be_mask := m |}.
      split; [exact (decl_env_cert _ _ _ _ _ _ hq hdc hns)|]. split; [exact (decl_env_cert _ _ _ _ _ _ hq hdc hns')|].
      split; [exact hu|]. cbn [erase_decl decl_equiv]. rewrite hq.
      assert (hndu : NoDup (unmasked {| be_names := ns; be_mask := m |}))
        by exact (NoDup_unmasked_at _ _ (names_unique_NoDup _ hu)).
      exact (proj2 (back_quot_cert_inj _ _ _ _ _ _ _ _ hndu hag hb hb')).
    - exfalso. rewrite (canon_kn_cert _ hq) in hck.
      destruct (not_cert_decodes _ _ _ _ hf' hin' hq' hc') as (n' & m' & r' & hd').
      rewrite hck, (canon_kn_not_cert _ _ _ _ hd') in hq. discriminate.
    - exfalso. rewrite (canon_kn_cert _ hq') in hck.
      destruct (not_cert_decodes _ _ _ _ hf hin hq hc) as (n & m & r & hd).
      rewrite <- hck, (canon_kn_not_cert _ _ _ _ hd) in hq'. discriminate.
    - destruct (not_cert_decodes _ _ _ _ hf hin hq hc) as (n & m & r & hd).
      destruct (not_cert_decodes _ _ _ _ hf' hin' hq' hc') as (n' & m' & r' & hd').
      destruct (canon_kn_decoded _ _ _ _ _ _ _ _ hd hd' hck) as (<- & <- & hn).
      pose proof (entry_class _ _ _ _ _ hf ha hcw _ _ _ _ _ hin hd) as hcl.
      pose proof (entry_class _ _ _ _ _ hf' ha' hcw' _ _ _ _ _ hin' hd') as hcl'.
      rewrite <- hn in hcl'. pose proof (has_class_unique _ _ hLnd hLx _ _ _ hcl hcl') as ecl.
      destruct (gen_reading _ _ _ _ _ hnd hf ha hcw _ _ _ _ _ hin hd (gen_flags_of _ _ _ _ hd hqf)) as (ns & hns & hu & hr).
      destruct (gen_reading _ _ _ _ _ hnd' hf' ha' hcw' _ _ _ _ _ hin' hd' (gen_flags_of _ _ _ _ hd' hqf'))
        as (ns' & hns' & hu' & hr').
      assert (hndu : NoDup (unmasked {| be_names := ns; be_mask := m |}))
        by exact (NoDup_unmasked_at _ _ (names_unique_NoDup _ hu)).
      unfold reads_as in hr, hr'.
      destruct d as [c|mb], d' as [c'|mb']; cbn [erase_decl]; rewrite ?hq, ?hq', ?hd, ?hd'.
      + destruct r.
        * destruct hr as (ki & x & hb & (j & x0 & hj & hx0 & hn0 & hu0 & hm0) & hm).
          destruct hr' as (ki' & x' & hb' & (j' & x0' & hj' & hx0' & hn0' & hu0' & hm0') & hm').
          destruct (same_rec _ _ hLnd hLx _ _ _ _ hj hj' hx0 hx0' ltac:(congruence)) as [_ <-].
          assert (ns' = ns) as -> by congruence.
          assert (x' = x) as ->.
          { destruct (N.eq_dec m 0) as [->|hne]; [now rewrite <- (hm0 eq_refl), <- (hm0' eq_refl)|].
            destruct (hm hne) as (i & rr & hfi & hcr). destruct (hm' hne) as (i' & rr' & hfi' & hcr').
            rewrite <- hn, hfi in hfi'. injection hfi' as <- <-. congruence. }
          exists {| be_names := ns; be_mask := m |}.
          split; [exact (decl_env_gen _ _ _ _ _ _ _ hq hd hns)|]. split; [exact (decl_env_gen _ _ _ _ _ _ _ hq' hd' hns')|].
          split; [exact hu|]. cbn [decl_equiv].
          exact (proj2 (back_rec_inj _ _ _ _ _ _ _ _ _ _ hndu hag hb hb')).
        * destruct hr as (x & hb & (x0 & hx0 & hn0 & hu0 & hm0) & hm).
          destruct hr' as (x' & hb' & (x0' & hx0' & hn0' & hu0' & hm0') & hm').
          pose proof (same_named _ _ hLnd hLx _ _ hx0 hx0' ltac:(cbn; congruence)) as e0. injection e0 as <-.
          assert (ns' = ns) as -> by congruence.
          assert (x' = x) as ->.
          { destruct (N.eq_dec m 0) as [->|hne]; [now rewrite <- (hm0 eq_refl), <- (hm0' eq_refl)|].
            destruct (hm hne) as (raw & hfi & hcr). destruct (hm' hne) as (raw' & hfi' & hcr').
            rewrite <- hn, hfi in hfi'. injection hfi' as <-. congruence. }
          exists {| be_names := ns; be_mask := m |}.
          split; [exact (decl_env_gen _ _ _ _ _ _ _ hq hd hns)|]. split; [exact (decl_env_gen _ _ _ _ _ _ _ hq' hd' hns')|].
          split; [exact hu|]. cbn [decl_equiv].
          exact (proj2 (back_const_inj _ _ _ _ _ _ _ _ hndu hag hb hb')).
      + destruct hr' as [-> _]. cbn in ecl. discriminate ecl.
      + destruct hr as [-> _]. cbn in ecl. discriminate ecl.
      + destruct hr as [-> (x & hb & (j & hj & hn0 & hu0 & hm0) & hm)].
        destruct hr' as [_ (x' & hb' & (j' & hj' & hn0' & hu0' & hm0') & hm')].
        pose proof (same_named _ _ hLnd hLx _ _ hj hj' ltac:(cbn; congruence)) as e0. injection e0 as <-.
        assert (ns' = ns) as -> by congruence.
        assert (x' = x) as ->.
        { destruct (N.eq_dec m 0) as [->|hne]; [now rewrite <- (hm0 eq_refl), <- (hm0' eq_refl)|].
          destruct (hm hne) as (i & hfi & hcr). destruct (hm' hne) as (i' & hfi' & hcr').
          rewrite <- hn, hfi in hfi'. injection hfi' as <-. congruence. }
        exists {| be_names := ns; be_mask := m |}.
        split; [exact (decl_env_gen _ _ _ _ _ _ _ hq hd hns)|]. split; [exact (decl_env_gen _ _ _ _ _ _ _ hq' hd' hns')|].
        split; [exact hu|]. cbn [decl_equiv].
        refine (proj2 (back_ind_inj _ _ _ _ _ _ _ _ hndu hag _ _ hb hb')).
        * exact (own_reference _ _ _ _ n (In_lookup _ _ _ hnd hin) (back_ind_univs _ _ _ _ _ hb) hd).
        * exact (own_reference _ _ _ _ n' (In_lookup _ _ _ hnd' hin') (back_ind_univs _ _ _ _ _ hb') hd').
  Qed.
End Two.

(** Two checked environments that the Lean read-back reads as the same
    file of the same input: their declarations of the same name (after
    [canon_kn]) are equal up to the erasure, at the same universe
    parameters and mask ([be], which [decl_env] determines on either
    side; its parameters are distinct); the [Quot] block, [Quot.lift] and
    [Quot.ind] (fixed terms) and the constructor-parameter certificates
    (inlined into the constructor types) are left out. *)
Theorem lean_back_inj f Σ Σ' g :
  back_lean f Σ = Some g -> back_lean f Σ' = Some g ->
  forall k d k' d',
    In (k, d) (Env.declarations (norm_template Σ)) -> In (k', d') (Env.declarations (norm_template Σ')) ->
    canon_kn k = canon_kn k' ->
    is_ctor_params_cert k = false -> is_ctor_params_cert k' = false -> quot_fixed k = false -> quot_fixed k' = false ->
    exists be, decl_env (benv_of (norm_template Σ)) k d = Some be /\
      decl_env (benv_of (norm_template Σ')) k' d' = Some be /\ names_unique (be_names be) = true /\
      decl_equiv (erase_decl (benv_of (norm_template Σ)) be k d) (erase_decl (benv_of (norm_template Σ')) be k' d').
Proof.
  unfold back_lean. destruct (resolve f) as [ds| |]; try discriminate.
  destruct (canon_x ds) as [xs|] eqn:hc; [|discriminate].
  destruct (back_x ds (norm_template Σ)) as [ys|] eqn:hb; [|discriminate].
  destruct (list_eqb xdecl_eqb ys xs) eqn:he; [|discriminate]. intros _.
  destruct (back_x ds (norm_template Σ')) as [ys'|] eqn:hb'; [|discriminate].
  destruct (list_eqb xdecl_eqb ys' xs) eqn:he'; [|discriminate]. intros _.
  apply (list_eqb_eq _ _ _ xdecl_eqb_eq) in he, he'. subst ys ys'.
  pose proof (heads_agree_of_back _ _ _ _ hb hb' hc) as hag.
  destruct (canon_x_spec _ _ hc) as (L & hLds & hLnd & hLx).
  destruct (back_x_inv _ _ _ hb) as (hnd & stF & A & hf & ha & hcw).
  destruct (back_x_inv _ _ _ hb') as (hnd' & stF' & A' & hf' & ha' & hcw').
  intros k d k' d'. exact (decl_read_inj _ _ _ hLnd hLx _ _ _ _ _ _ hnd hnd' hf hf' ha ha' hcw hcw' hag k d k' d').
Qed.

(** ** Every declaration of the read-back at mask 0 comes from the environment *)

(** What an entry adds: nothing, a declaration at mask 0, or a recursor
    at mask 0. *)
Definition added0 (k : kername) (x : xdecl) : Prop :=
  match x with
  | XDConst c => exists n, decode_kn k = Some (n, 0%N, false) /\ xc_name c = canon_name n
  | XDInd i => exists n, decode_kn k = Some (n, 0%N, false) /\ xi_name i = canon_name n /\ xi_recs i = []
  | XDQuot _ => True
  end.

Definition added0_rec (k : kername) (x : xrec) : Prop :=
  exists n, decode_kn k = Some (n, 0%N, true) /\ xrec_name x = canon_name n.

Lemma entry_shape ri G s k d s' :
  back_entry ri G s (k, d) = inr s' ->
  s' = s \/ (exists x, s' = add_decl s x /\ added0 k x) \/
  (exists iname x, s' = {| bs_decls := bs_decls s; bs_recs := (iname, x) :: bs_recs s |} /\ added0_rec k x).
Proof.
  unfold back_entry, need, check, bfail, certified. intros h.
  destruct_matches_eqn h; injection h as <-; try (left; reflexivity).
  all: repeat match goal with H : (?m =? 0)%N = true |- _ => apply N.eqb_eq in H; subst m end.
  all: first
    [ right; left; eexists; split; [reflexivity|]; cbn [added0];
      first
        [ exact I
        | match goal with H : (match back_ind ?G ?be ?k ?m with _ => _ end) = _ |- _ =>
            destruct (back_ind G be k m) as [x1|] eqn:hx; [|discriminate H];
            destruct (back_ind_name _ _ _ _ _ hx) as (n0 & hd0 & hn0 & _ & hr0 & _);
            exists n0; cbn [be_mask] in hd0; split; [exact hd0|]; split; congruence end
        | match goal with H : (match back_const ?G ?be ?k ?c with _ => _ end) = _ |- _ =>
            destruct (back_const G be k c) as [x1|] eqn:hx; [|discriminate H];
            destruct (back_const_name _ _ _ _ _ hx) as (n0 & hd0 & hn0 & _);
            exists n0; cbn [be_mask] in hd0; split; [exact hd0|]; congruence end ]
    | right; right; do 2 eexists; split; [reflexivity|]; unfold added0_rec;
      match goal with H : (match back_rec ?G ?be ?k ?c with _ => _ end) = _ |- _ =>
        destruct (back_rec G be k c) as [[ki1 x1]|] eqn:hx; [|discriminate H];
        destruct (back_rec_name _ _ _ _ _ _ hx) as (n0 & hd0 & hn0 & _);
        exists n0; cbn [be_mask] in hd0; split; [exact hd0|]; congruence end ].
Qed.

Section From.
  Context (ri : raw_input) (Σ : Env.global_env).

  Definition from_decl (y : xdecl) : Prop := exists k d, In (k, d) (Env.declarations Σ) /\ added0 k y.
  Definition from_rec (p : lean_name * xrec) : Prop := exists k d, In (k, d) (Env.declarations Σ) /\ added0_rec k (snd p).
  Definition from_state (s : bstate) : Prop :=
    (forall y, In y (bs_decls s) -> from_decl y) /\ (forall p, In p (bs_recs s) -> from_rec p).

  Lemma fold_from L st stF :
    fold_left (step_entry ri (benv_of Σ)) L (inr st) = inr stF ->
    (forall kd, In kd L -> In kd (Env.declarations Σ)) -> from_state st -> from_state stF.
  Proof.
    induction L as [|[k d] L ih] in st |- *; cbn [fold_left]; [intros [= <-]; auto|].
    change (step_entry ri (benv_of Σ) (inr st) (k, d)) with (back_entry ri (benv_of Σ) st (k, d)).
    destruct (back_entry ri (benv_of Σ) st (k, d)) as [e|s'] eqn:he; [now rewrite fold_entry_inl|].
    intros hf hL [hd hr]. apply (ih s' hf); [intros kd hin; apply hL; now right|].
    assert (hin : In (k, d) (Env.declarations Σ)) by (apply hL; now left).
    destruct (entry_shape _ _ _ _ _ _ he) as [->|[(x & -> & hx)|(iname & x & -> & hx)]]; [split; auto| |].
    - split; [|exact hr]. intros y [<-|hy]; [|now apply hd]. now exists k, d.
    - split; [exact hd|]. intros p [<-|hp]; [|now apply hr]. now exists k, d.
  Qed.
End From.

Lemma attach_all_from hs rs xs A :
  attach_all hs rs xs = inr A ->
  forall a, In a A -> match a with
    | XDInd i' => exists i0, In (XDInd i0) xs /\ without_recs i' = without_recs i0 /\
                  forall r, In r (xi_recs i') -> In r (xi_recs i0) \/ exists iname, In (iname, r) rs
    | a => In a xs
    end.
Proof.
  induction rs as [|[iname r] rs ih] in xs |- *; cbn [attach_all].
  - intros [= <-] [c|i|q] ha; [exact ha| |exact ha]. exists i. split; [exact ha|]. split; [reflexivity|]. now left.
  - destruct (existsb _ xs); [|discriminate]. destruct (forallb _ xs); [|discriminate].
    intros hA a ha. specialize (ih _ hA a ha).
    destruct a as [c|i'|q].
    + unfold attach in ih. apply in_map_iff in ih as ([c0|i0|q0] & e & hin); try discriminate.
      * now injection e as ->.
      * destruct (name_eqb (xi_name i0) iname); discriminate.
    + destruct ih as (i1 & hi1 & e1 & hr1). unfold attach in hi1. apply in_map_iff in hi1 as ([c0|i0|q0] & e & hin);
        try discriminate.
      exists i0. split; [exact hin|].
      destruct (name_eqb (xi_name i0) iname); injection e as e; subst i1.
      * split; [rewrite e1; reflexivity|]. intros r' hr'. destruct (hr1 r' hr') as [h|(iname' & h)].
        -- cbn [xi_recs] in h. apply in_app_iff in h as [h|[<-|[]]]; [now left|right; exists iname; now left].
        -- right. exists iname'. now right.
      * split; [exact e1|]. intros r' hr'. destruct (hr1 r' hr') as [h|(iname' & h)]; [now left|].
        right. exists iname'. now right.
    + unfold attach in ih. apply in_map_iff in ih as ([c0|i0|q0] & e & hin); try discriminate.
      * destruct (name_eqb (xi_name i0) iname); discriminate.
      * now injection e as ->.
Qed.

Lemma canon_const_inv h m c d : canon_decl_at h m (XDConst c) = Some d -> exists c', d = XDConst c' /\ xc_name c' = canon_name (xc_name c).
Proof.
  cbn [canon_decl_at]. destruct (cenv_at _ m); [|discriminate]. destruct (canon_term _ _ _); [|discriminate].
  match goal with |- (match ?o with _ => _ end) = _ -> _ => destruct o; [|discriminate] end.
  intros [= <-]. now eexists.
Qed.

Lemma canon_decl_kind h m a d :
  canon_decl_at h m a = Some d ->
  match d with
  | XDConst c' => exists c, a = XDConst c /\ xc_name c' = canon_name (xc_name c)
  | XDInd j => exists i, a = XDInd i
  | XDQuot _ => True
  end.
Proof.
  destruct a as [c|i|q].
  - intros h0. destruct (canon_const_inv _ _ _ _ h0) as (c' & -> & e). now exists c.
  - intros h0. destruct (canon_ind_inv _ _ _ _ h0) as (j & _ & -> & _). now exists i.
  - cbn [canon_decl_at]. destruct (cenv_at _ m); [|discriminate]. destruct (canon_term _ _ _); [|discriminate].
    now intros [= <-].
Qed.

Lemma canon_rec_name h ctors m r r' : canon_rec_at h ctors m r = Some r' -> xrec_name r' = canon_name (xrec_name r).
Proof.
  unfold canon_rec_at. destruct (cenv_at _ m); [|discriminate]. destruct (canon_term _ _ _); [|discriminate].
  destruct (omap _ _); [|discriminate]. destruct (order_rules _ _); [|discriminate]. now intros [= <-].
Qed.

(** Every declaration of the read-back at mask 0 (other than a quotient
    primitive) is read from a declaration of the checked environment: the
    two environments have the same mask-0 names. *)
Lemma from_xs ds xs Σ stF A n :
  fold_left (step_entry (raw_input_of ds) (benv_of Σ)) (List.rev (Env.declarations Σ))
    (inr {| bs_decls := []; bs_recs := [] |}) = inr stF ->
  attach_all (heads_of ds) (List.rev (bs_recs stF)) (List.rev (bs_decls stF)) = inr A ->
  canon_x_with (heads_of ds) 0 A = Some xs ->
  forall d c, In d xs -> decl_class d n c -> match c with RCtor _ _ => False | _ => True end ->
  (forall q, d <> XDQuot q) ->
  exists k d0 n0, In (k, d0) (Env.declarations Σ) /\
    decode_kn k = Some (n0, 0%N, match c with RRec => true | _ => false end) /\ canon_name n0 = n.
Proof.
  intros hf ha hcw d c hd hc hnc hnq.
  assert (hst : from_state Σ stF).
  { apply (fold_from (raw_input_of ds) Σ _ _ _ hf); [intros kd hin; now apply in_rev|split; intros _ []]. }
  destruct hst as [hsd hsr].
  destruct (canon_x_with_spec _ _ _ _ hcw) as (LA & hoA & _ & hA).
  apply hA in hd. destruct (omap_In_inv _ _ _ _ hoA hd) as (a & haA & hca).
  pose proof (attach_all_from _ _ _ _ ha a haA) as hfrom.
  pose proof (canon_decl_kind _ _ _ _ hca) as hk. destruct d as [c'|j|q]; [| |now destruct (hnq q)].
  - destruct hk as (c0 & -> & hn0). cbn [decl_class] in hc. destruct hc as [<- ->].
    apply in_rev in hfrom. destruct (hsd _ hfrom) as (k & d0 & hin & n1 & hd1 & hn1).
    exists k, d0, n1. split; [exact hin|]. split; [exact hd1|]. rewrite hn0, hn1. now rewrite canon_name_idem.
  - destruct hk as (i & ->). destruct hfrom as (i0 & hi0 & e0 & hr0). apply in_rev in hi0.
    destruct (hsd _ hi0) as (k & d0 & hin & n1 & hd1 & hn1 & hrec1).
    destruct (canon_ind_inv _ _ _ _ hca) as (j' & rs & e & _ & hrs & hsort & hjn & _). injection e as <-.
    cbn [decl_class] in hc. destruct hc as [[<- ->]|[(jj & hjj & hc)|[hrn ->]]].
    + exists k, d0, n1. split; [exact hin|]. split; [exact hd1|].
      rewrite hjn, (f_equal xi_name e0 : xi_name i = xi_name i0), hn1. now rewrite canon_name_idem.
    + rewrite hc in hnc. destruct hnc.
    + apply in_map_iff in hrn as (x0 & <- & hx0). rewrite hsort in hx0. apply sort_by_In in hx0.
      destruct (omap_In_inv _ _ _ _ hrs hx0) as (r1 & hr1 & hcr1).
      destruct (hr0 r1 hr1) as [hin1|(iname & hin1)]; [rewrite hrec1 in hin1; destruct hin1|].
      apply in_rev in hin1. destruct (hsr _ hin1) as (k2 & d1 & hin2 & n2 & hd2 & hn2). cbn [snd] in hn2.
      exists k2, d1, n2. split; [exact hin2|]. split; [exact hd2|].
      rewrite (canon_rec_name _ _ _ _ _ hcr1), hn2. now rewrite canon_name_idem.
Qed.

(** The two environments have the same declarations at mask 0, by name:
    every declaration of the first whose kernel name decodes at mask 0
    ([decode_kn]; not a quotient certificate or a constructor-parameter
    certificate, which do not decode), other than the quotient primitives
    ([quot_fixed]), has one of the same name (after [canon_kn]) in the
    second.  The specialisations at a mask [m <> 0] are not covered. *)
Theorem lean_back_cover f Σ Σ' g :
  back_lean f Σ = Some g -> back_lean f Σ' = Some g ->
  forall k d n r, In (k, d) (Env.declarations (norm_template Σ)) -> decode_kn k = Some (n, 0%N, r) ->
    quot_fixed k = false ->
    exists k' d', In (k', d') (Env.declarations (norm_template Σ')) /\ canon_kn k = canon_kn k'.
Proof.
  unfold back_lean. destruct (resolve f) as [ds| |]; try discriminate.
  destruct (canon_x ds) as [xs|] eqn:hc; [|discriminate].
  destruct (back_x ds (norm_template Σ)) as [ys|] eqn:hb; [|discriminate].
  destruct (list_eqb xdecl_eqb ys xs) eqn:he; [|discriminate]. intros _.
  destruct (back_x ds (norm_template Σ')) as [ys'|] eqn:hb'; [|discriminate].
  destruct (list_eqb xdecl_eqb ys' xs) eqn:he'; [|discriminate]. intros _.
  apply (list_eqb_eq _ _ _ xdecl_eqb_eq) in he, he'. subst ys ys'.
  destruct (back_x_inv _ _ _ hb) as (hnd & stF & A & hf & ha & hcw).
  destruct (back_x_inv _ _ _ hb') as (hnd' & stF' & A' & hf' & ha' & hcw').
  intros k d n r hin hd hqf.
  destruct (gen_reading _ _ _ _ _ hnd hf ha hcw _ _ _ _ _ hin hd (gen_flags_of _ _ _ _ hd hqf)) as (ns & _ & _ & hr).
  assert (hw : exists dx c, In dx xs /\ decl_class dx (canon_name n) c /\ (r = match c with RRec => true | _ => false end) /\
                 match c with RCtor _ _ => False | _ => True end /\ (forall q, dx <> XDQuot q)).
  { unfold reads_as in hr. destruct d as [c|mb].
    - destruct r.
      + destruct hr as (ki & x & _ & (j & x0 & hj & hx0 & hn0 & _) & _). exists (XDInd j), RRec.
        split; [exact hj|]. split; [right; right; split; [rewrite <- hn0; now apply in_map|reflexivity]|].
        split; [reflexivity|]. split; [exact I|discriminate].
      + destruct hr as (x & _ & (x0 & hx0 & hn0 & _) & _). exists (XDConst x0), RConst.
        split; [exact hx0|]. split; [now split|]. split; [reflexivity|]. split; [exact I|discriminate].
    - destruct hr as (-> & x & _ & (j & hj & hn0 & _) & _). exists (XDInd j), RInd.
      split; [exact hj|]. split; [left; now split|]. split; [reflexivity|]. split; [exact I|discriminate]. }
  destruct hw as (dx & c & hdx & hcl & hrc & hnc & hnq).
  destruct (from_xs _ _ _ _ _ _ hf' ha' hcw' _ _ hdx hcl hnc hnq) as (k' & d' & n' & hin' & hd' & hn').
  exists k', d'. split; [exact hin'|].
  rewrite (canon_kn_decode _ _ _ _ hd), (canon_kn_decode _ _ _ _ hd'), hn', <- hrc. reflexivity.
Qed.
