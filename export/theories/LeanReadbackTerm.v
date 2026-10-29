(* Distributed under the terms of the MIT license. *)
(** * Reading the translation of a term back

    The read-back of [LeanBack] applied to what the translation of
    [LeanTranslate] writes ([LeanTranslateRun]): the levels of
    [LeanTranslate.level] read back ([LeanBack.lean_of_sort]) to their
    normal form [LeanNorm.ce_level], the translated expressions
    ([LeanTranslateRun.tr]) to [LeanNorm.canon_expr], also once annotated
    with their projections ([read_ann]); the erasure of relevances, the
    contraction ([read_contract], of plain terms with projections) and the
    products of plain terms.
    Recursor bodies are read in [LeanReadbackRec], the file in
    [LeanReadback]. *)
From Stdlib Require Import List NArith Bool Lia Sorted Permutation SetoidList.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes UnivConstraintType.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJson ExportJsonTerm TemplateContract LeanAst LeanQuotient LeanTranslate
  LeanNorm LeanNormProps LeanBack LeanErase LeanBackInj LeanBackSpec LeanTranslateRun.
Import ListNotations.
Local Open Scope bs_scope.

Set Default Goal Selector "!".

(** ** Universe contexts *)

(** [universe_context ns m], unfolded: the environment, the names of the
    unmasked parameters, and their number. *)
Fixpoint ugen (ns : list lean_name) (m : N) (pos idx : nat) : uenv * list name * nat :=
  match ns with
  | [] => ([], [], idx)
  | n :: ns =>
    if N.testbit m (N.of_nat pos) then
      let '(e, nm, k) := ugen ns m (S pos) idx in ((n, Sort.sSProp) :: e, nm, k)
    else
      let '(e, nm, k) := ugen ns m (S pos) (S idx) in
      ((n, Sort.sType (Universe.of_level (Level.lvar idx))) :: e, nNamed (show_name n) :: nm, k)
  end.

Definition uc_step (mask : N) : uenv * nat * list name * UnivConstraintSet.t -> nat * lean_name ->
    uenv * nat * list name * UnivConstraintSet.t :=
  fun '(env, index, names, cs) '(i, n) =>
      if N.testbit mask (N.of_nat i) then ((env ++ [(n, Sort.sSProp)])%list, index, names, cs)
      else
        let u := Universe.of_level (Level.lvar index) in
        ((env ++ [(n, Sort.sType u)])%list, S index, (names ++ [nNamed (show_name n)])%list,
         UnivConstraintSet.add (UnivConstraint.make type1_universe ConstraintType.Le u) cs).

Definition type1_le (i : nat) : UnivConstraint.t :=
  UnivConstraint.make type1_universe ConstraintType.Le (Universe.of_level (Level.lvar i)).

Lemma uc_fold ns m pos env idx names cs :
  let '(e, nm, k) := ugen ns m pos idx in
  exists cs', fold_left (uc_step m) (combine (seq pos (List.length ns)) ns) (env, idx, names, cs) =
    ((env ++ e)%list, k, (names ++ nm)%list, cs') /\ idx <= k /\
    (forall c, UnivConstraintSet.In c cs' <-> UnivConstraintSet.In c cs \/ exists i, idx <= i < k /\ c = type1_le i).
Proof.
  induction ns as [|n ns ih] in pos, env, idx, names, cs |- *; cbn [ugen].
  - exists cs. rewrite !app_nil_r. split; [reflexivity|]. split; [lia|]. intros c. split; [now left|].
    intros [h|(i & hi & _)]; [exact h|lia].
  - cbn [List.length seq combine fold_left].
    change (uc_step m (env, idx, names, cs) (pos, n)) with
      (if N.testbit m (N.of_nat pos) then ((env ++ [(n, Sort.sSProp)])%list, idx, names, cs)
       else ((env ++ [(n, Sort.sType (Universe.of_level (Level.lvar idx)))])%list, S idx,
             (names ++ [nNamed (show_name n)])%list,
             UnivConstraintSet.add (UnivConstraint.make type1_universe ConstraintType.Le
               (Universe.of_level (Level.lvar idx))) cs)).
    destruct (N.testbit m (N.of_nat pos)).
    + specialize (ih (S pos) (env ++ [(n, Sort.sSProp)])%list idx names cs).
      destruct (ugen ns m (S pos) idx) as [[e nm] k]. destruct ih as (cs' & h & hk & hc).
      exists cs'. rewrite <- app_assoc in h. split; [exact h|]. split; [exact hk|exact hc].
    + specialize (ih (S pos) (env ++ [(n, Sort.sType (Universe.of_level (Level.lvar idx)))])%list (S idx)
        (names ++ [nNamed (show_name n)])%list
        (UnivConstraintSet.add (UnivConstraint.make type1_universe ConstraintType.Le
           (Universe.of_level (Level.lvar idx))) cs)).
      destruct (ugen ns m (S pos) (S idx)) as [[e nm] k]. destruct ih as (cs' & h & hk & hc).
      exists cs'. rewrite <- !app_assoc in h. split; [exact h|]. split; [lia|].
      intros c. rewrite hc, UnivConstraintSet.add_spec. split.
      * intros [[->|h']|(i & hi & ->)]; [right; exists idx; split; [lia|reflexivity]|now left|right; exists i; split;
          [lia|reflexivity]].
      * intros [h'|(i & hi & ->)]; [now left; right|].
        destruct (Nat.eq_dec i idx) as [->|ne]; [left; now left|right; exists i; split; [lia|reflexivity]].
Qed.

Lemma universe_context_spec ns m env uctx :
  universe_context ns m = IOk (env, uctx) ->
  let '(e, nm, k) := ugen ns m 0 0 in
  env = e /\ exists cs, uctx = Polymorphic_ctx (nm, cs) /\
    forall c, UnivConstraintSet.In c cs <-> exists i, i < k /\ c = type1_le i.
Proof.
  unfold universe_context. destruct Nat.ltb; [discriminate|].
  pose proof (uc_fold ns m 0 [] 0 [] UnivConstraintSet.empty) as h.
  destruct (ugen ns m 0 0) as [[e nm] k]. destruct h as (cs' & h & _ & hc).
  match goal with |- context [fold_left ?f ?l ?a] =>
    match type of h with fold_left _ ?l' ?a' = _ => change (fold_left f l a) with (fold_left (uc_step m) l' a') end end.
  rewrite h. cbn.
  intros [= <- <-]. split; [reflexivity|]. exists cs'. split; [reflexivity|].
  intros c. rewrite hc. split.
  - intros [h'|(i & hi & ->)]; [now apply UnivConstraintSet.empty_spec in h'|exists i; split; [lia|reflexivity]].
  - intros (i & hi & ->). right. exists i. split; [lia|reflexivity].
Qed.

(** The unmasked parameters from position [pos]. *)
Fixpoint unmasked_from (ns : list lean_name) (m : N) (pos : nat) : list lean_name :=
  match ns with
  | [] => []
  | n :: ns => if N.testbit m (N.of_nat pos) then unmasked_from ns m (S pos) else n :: unmasked_from ns m (S pos)
  end.

Lemma unmasked_at_from ns m : unmasked_at ns m = unmasked_from ns m 0.
Proof.
  unfold unmasked_at. generalize 0 as pos. induction ns as [|n ns ih]; intros pos; [reflexivity|].
  cbn [List.length seq combine filter unmasked_from]. destruct (N.testbit m (N.of_nat pos)); cbn [negb map snd].
  - apply ih.
  - f_equal. apply ih.
Qed.

Lemma unmasked_from_map f ns m pos : unmasked_from (map f ns) m pos = map f (unmasked_from ns m pos).
Proof.
  induction ns as [|n ns ih] in pos |- *; [reflexivity|]. cbn. destruct N.testbit; cbn; now rewrite ih.
Qed.

Lemma ugen_names ns m pos idx :
  let '(e, nm, k) := ugen ns m pos idx in
  nm = map (fun n => nNamed (show_name n)) (unmasked_from ns m pos) /\ k = idx + List.length nm.
Proof.
  induction ns as [|n ns ih] in pos, idx |- *; cbn [ugen unmasked_from]; [split; [reflexivity|cbn; lia]|].
  destruct (N.testbit m (N.of_nat pos)).
  - specialize (ih (S pos) idx). destruct (ugen ns m (S pos) idx) as [[e nm] k]. exact ih.
  - specialize (ih (S pos) (S idx)). destruct (ugen ns m (S pos) (S idx)) as [[e nm] k].
    destruct ih as [-> ->]. cbn. split; [reflexivity|lia].
Qed.

Lemma ugen_assoc n ns m pos idx :
  uassoc n (fst (fst (ugen ns m pos idx))) =
  match param_at n ns m pos idx with
  | Some None => Some Sort.sSProp
  | Some (Some i) => Some (Sort.sType (Universe.of_level (Level.lvar i)))
  | None => None
  end.
Proof.
  induction ns as [|n' ns ih] in pos, idx |- *; [reflexivity|]. cbn [ugen param_at].
  destruct (N.testbit m (N.of_nat pos)).
  - specialize (ih (S pos) idx). destruct (ugen ns m (S pos) idx) as [[e nm] k]. cbn [fst uassoc] in ih |- *.
    destruct (name_eqb n n'); [reflexivity|exact ih].
  - specialize (ih (S pos) (S idx)). destruct (ugen ns m (S pos) (S idx)) as [[e nm] k]. cbn [fst uassoc] in ih |- *.
    destruct (name_eqb n n'); [reflexivity|exact ih].
Qed.

(** ** Levels: the translation's sorts represent the normal form *)

Definition atom_expr (a : atom) : LevelExpr.t :=
  match a with (None, k) => (Level.lzero, k) | (Some i, k) => (Level.lvar i, k) end.

Definition rep (s : Sort.t) (v : nlevel) : Prop :=
  match s, v with
  | Sort.sSProp, None => True
  | Sort.sType u, Some l => LevelExprSet.elements (Universe.t_set u) = map atom_expr l
  | _, _ => False
  end.

Lemma atom_expr_lt a b : atom_lt a b -> LevelExpr.lt (atom_expr a) (atom_expr b).
Proof.
  unfold atom_lt. destruct a as [[i|] k], b as [[i'|] k']; cbn; try discriminate.
  - destruct (Nat.compare i i') eqn:e; try discriminate.
    + apply Nat.compare_eq in e. subst. intros h. apply Nat.compare_lt_iff in h. now constructor.
    + intros _. apply Nat.compare_lt_iff in e. constructor. now constructor.
  - intros _. constructor. constructor.
  - intros h. apply Nat.compare_lt_iff in h. now constructor.
Qed.

Lemma atom_expr_inj a b : atom_expr a = atom_expr b -> a = b.
Proof. destruct a as [[i|] k], b as [[i'|] k']; cbn; congruence. Qed.

Lemma sorted_atom_expr l : Sorted atom_lt l -> Sorted LevelExpr.lt (map atom_expr l).
Proof.
  induction 1 as [|a l _ ih h]; cbn; constructor; [exact ih|].
  destruct h as [|b l hb]; constructor. now apply atom_expr_lt.
Qed.

Lemma sorted_unique {A} (lt : A -> A -> Prop) `{RelationClasses.StrictOrder A lt} (l1 l2 : list A) :
  Sorted lt l1 -> Sorted lt l2 -> (forall x, In x l1 <-> In x l2) -> l1 = l2.
Proof.
  intros s1 s2. apply Sorted_StronglySorted in s1, s2; try exact RelationClasses.StrictOrder_Transitive.
  induction s1 as [|a l1 s1 ih h1] in l2, s2 |- *; intros hm.
  - destruct l2 as [|b l2]; [reflexivity|]. destruct (proj2 (hm b) (or_introl eq_refl)).
  - destruct s2 as [|b l2 s2 h2]; [destruct (proj1 (hm a) (or_introl eq_refl))|].
    assert (a = b) as <-.
    { destruct (proj1 (hm a) (or_introl eq_refl)) as [->|ha]; [reflexivity|].
      destruct (proj2 (hm b) (or_introl eq_refl)) as [->|hb]; [reflexivity|].
      eapply Forall_forall in h1; [|exact hb]. eapply Forall_forall in h2; [|exact ha].
      exfalso. eapply RelationClasses.StrictOrder_Irreflexive. etransitivity; eassumption. }
    f_equal. apply ih; [exact s2|]. intros x. split; intros hx.
    + destruct (proj1 (hm x) (or_intror hx)) as [<-|h]; [|exact h].
      eapply Forall_forall in h1; [|exact hx]. now apply RelationClasses.StrictOrder_Irreflexive in h1.
    + destruct (proj2 (hm x) (or_intror hx)) as [<-|h]; [|exact h].
      eapply Forall_forall in h2; [|exact hx]. now apply RelationClasses.StrictOrder_Irreflexive in h2.
Qed.

Lemma elements_of (u : LevelExprSet.t) l :
  Sorted LevelExpr.lt l -> (forall x, In x l <-> LevelExprSet.In x u) -> LevelExprSet.elements u = l.
Proof.
  intros hs hm. apply (@sorted_unique _ LevelExpr.lt LevelExpr.lt_strorder); [apply LevelExprSet.elements_spec2|exact hs|].
  intros x. rewrite hm, <- LevelExprSet.elements_spec1, InA_alt. split.
  - intros h. now exists x.
  - intros (y & <- & h). exact h.
Qed.

Lemma In_atoms_union a l1 l2 : In a (atoms_union l1 l2) <-> In a l1 \/ In a l2.
Proof.
  induction l1 as [|x l1 ih1] in l2 |- *; [cbn; tauto|].
  induction l2 as [|y l2 ih2]; [rewrite atoms_union_nil_r; cbn; tauto|].
  rewrite atoms_union_cons. destruct (atom_compare x y) eqn:e.
  - apply atom_compare_eq in e. subst y. cbn. rewrite ih1. tauto.
  - cbn. rewrite ih1. cbn. tauto.
  - cbn. rewrite ih2. cbn. tauto.
Qed.

Lemma rep_super s v : rep s v -> wf_nl v -> rep (Sort.super s) (nl_succ v).
Proof.
  destruct s as [| |u], v as [l|]; cbn; try easy.
  - intros h (hne & hs & _). apply elements_of.
    + now apply sorted_atom_expr, succ_atoms_sorted.
    + intros x. split.
      * intros hx. apply (proj2 (Universe.map_spec LevelExpr.succ u x)).
        apply in_map_iff in hx as ([b k] & <- & hx). apply in_map_iff in hx as ([b' k'] & e & hx).
        injection e as <- <-. exists (atom_expr (b', k')). split.
        -- assert (hh : InA eq (atom_expr (b', k')) (LevelExprSet.elements (Universe.t_set u))).
           { rewrite h. apply In_InA; [exact eq_equivalence|]. apply in_map. exact hx. }
           exact (proj1 (LevelExprSet.elements_spec1 _ _) hh).
        -- destruct b'; reflexivity.
      * intros hx. apply (proj1 (Universe.map_spec LevelExpr.succ u x)) in hx as (e0 & he0 & ->).
        apply (proj2 (LevelExprSet.elements_spec1 _ _)) in he0.
        change (LevelExprSet.elements (Universe.t_set u)) with (LevelExprSet.elements u) in h. rewrite h in he0.
        apply InA_alt in he0 as (e1 & <- & he1). apply in_map_iff in he1 as ([b k] & <- & hin).
        apply in_map_iff. exists (b, S k). split; [destruct b; reflexivity|]. apply in_map_iff. now exists (b, k).
Qed.

Lemma rep_sup sa a sb b : rep sa a -> rep sb b -> wf_nl a -> wf_nl b -> rep (Sort.sup sa sb) (nl_max a b).
Proof.
  destruct sa as [| |u1], a as [l1|], sb as [| |u2], b as [l2|]; cbn [rep Sort.sup Sort.sup_ nl_max]; try easy.
  intros h1 h2 (_ & hs1 & _) (_ & hs2 & _). apply elements_of.
  - now apply sorted_atom_expr, atoms_union_sorted.
  - intros x. unfold Universe.sup. rewrite Universe.union_spec, <- !LevelExprSet.elements_spec1, h1, h2.
    rewrite !InA_alt. split.
    + intros hx. apply in_map_iff in hx as (a & <- & ha). apply In_atoms_union in ha as [ha|ha];
        [left|right]; exists (atom_expr a); split; [reflexivity|now apply in_map| reflexivity|now apply in_map].
    + intros [(y & <- & hy)|(y & <- & hy)]; apply in_map_iff in hy as (a & <- & ha); apply in_map; apply In_atoms_union;
        [now left|now right].
Qed.

Lemma level_rep ns m l s v :
  level (fst (fst (ugen ns m 0 0))) l = IOk s -> eval_level ns m l = Some v -> rep s v.
Proof.
  induction l as [|a ih|a iha b ihb|a iha b ihb|n] in s, v |- *; cbn [level eval_level].
  - intros [= <-] [= <-]. exact I.
  - destruct (level _ a) as [sa| |]; cbn [ibind]; try discriminate. intros [= <-].
    destruct (eval_level ns m a) as [va|] eqn:ea; cbn; [|discriminate]. intros [= <-].
    apply rep_super; [now apply ih|exact (eval_level_wf _ _ _ _ ea)].
  - destruct (level _ b) as [sb| |]; cbn [ibind]; try discriminate.
    destruct (level _ a) as [sa| |]; cbn [ibind]; try discriminate. intros [= <-].
    destruct (eval_level ns m a) as [va|] eqn:ea; [|discriminate].
    destruct (eval_level ns m b) as [vb|] eqn:eb; [|discriminate]. intros [= <-].
    apply rep_sup; [now apply iha|now apply ihb|exact (eval_level_wf _ _ _ _ ea)|exact (eval_level_wf _ _ _ _ eb)].
  - destruct (level _ b) as [sb| |] eqn:lb; cbn [ibind]; try discriminate.
    destruct (eval_level ns m b) as [vb|] eqn:eb; [|discriminate].
    destruct (eval_level ns m a) as [va|] eqn:ea; [|discriminate].
    pose proof (ihb _ _ eq_refl eq_refl) as hb.
    destruct (Sort.is_sprop sb) eqn:hsp.
    + intros [= <-]. destruct sb, vb; try discriminate; cbn in hb; try easy; intros [= <-]; exact I.
    + destruct (level _ a) as [sa| |]; cbn [ibind]; try discriminate. intros [= <-].
      destruct vb as [lvb|]; [|destruct sb; cbn in hb, hsp; easy].
      intros [= <-]. apply rep_sup; [now apply iha|exact hb|exact (eval_level_wf _ _ _ _ ea)|exact (eval_level_wf _ _
        _ _ eb)].
  - rewrite ugen_assoc. destruct (param_at n ns m 0 0) as [[i|]|]; cbn; try discriminate; intros [= <-] [= <-]; cbn;
      reflexivity.
Qed.

(** ** Reading sorts and instances *)

Definition bea (ns : list lean_name) (m : N) : back_env := {| be_names := map canon_name ns; be_mask := m |}.

Lemma unmasked_bea ns m : unmasked (bea ns m) = map canon_name (unmasked_at ns m).
Proof. unfold unmasked, bea. cbn [be_names be_mask]. now rewrite !unmasked_at_from, unmasked_from_map. Qed.

Lemma read_exprs be cn a l : unmasked be = cn ->
  lean_of_exprs be (atom_expr a) (map atom_expr l) = xlev_of_atoms cn a l.
Proof.
  intros hcn. assert (he : forall a, lean_of_expr be (atom_expr a) = xlev_of_atom cn a).
  { intros [[i|] [|k]]; cbn; try reflexivity; now rewrite hcn. }
  induction l as [|a' l ih] in a |- *; cbn [map lean_of_exprs xlev_of_atoms]; [apply he|].
  rewrite he, ih. reflexivity.
Qed.

Lemma read_rep be cn s v : unmasked be = cn -> rep s v -> lean_of_sort be s = xlev_of cn v.
Proof.
  intros hcn. destruct s as [| |u], v as [l|]; cbn; try easy.
  intros h. unfold lean_of_universe. rewrite h. destruct l as [|a l]; [reflexivity|]. cbn [map].
  now apply read_exprs.
Qed.

Lemma cenv_at_eq ns m ce : cenv_at ns m = Some ce ->
  ce = {| ce_names := ns; ce_mask := m; ce_canon := map canon_name (unmasked_at ns m) |}.
Proof. unfold cenv_at. destruct (_ || _ || _); [discriminate|]. now intros [= <-]. Qed.

Lemma read_level ns m ce l s x : cenv_at ns m = Some ce ->
  level (fst (fst (ugen ns m 0 0))) l = IOk s -> ce_level ce l = Some x -> lean_of_sort (bea ns m) s = Some x.
Proof.
  intros hce hl. apply cenv_at_eq in hce as ->. unfold ce_level. cbn [ce_names ce_mask ce_canon].
  destruct (eval_level ns m l) as [v|] eqn:ev; [|discriminate]. cbn. intros hx. rewrite <- hx.
  apply read_rep; [apply unmasked_bea|exact (level_rep _ _ _ _ _ hl ev)].
Qed.

Lemma fold_lor_zero l a : fold_left N.lor l a = 0%N -> a = 0%N /\ Forall (fun x => x = 0%N) l.
Proof.
  induction l as [|x l ih] in a |- *; cbn; [easy|]. intros h. destruct (ih _ h) as [h1 h2].
  apply N.lor_eq_0_iff in h1 as [-> ->]. split; [reflexivity|]. now constructor.
Qed.

Lemma sort_mask_zero ss : sort_mask ss = 0%N -> forallb (fun s => negb (Sort.is_sprop s)) ss = true.
Proof.
  unfold sort_mask, mapi. intros h. apply fold_lor_zero in h as [_ h]. revert h. generalize 0.
  induction ss as [|s ss ih]; intros n h; [reflexivity|]. cbn in h |- *. inversion h as [|? ? hs hss]; subst.
  rewrite (ih (S n) hss), andb_true_r. destruct (Sort.is_sprop s); [|reflexivity].
  discriminate hs.
Qed.


(** An instance of the translation, read at the mask of its sorts. *)
Lemma read_instance_from ns m ce us ss u xs M j :
  cenv_at ns m = Some ce ->
  imap (level (fst (fst (ugen ns m 0 0)))) us = IOk ss -> instance_of ss = IOk u ->
  omap (ce_level ce) us = Some xs ->
  (forall k s, nth_error ss k = Some s -> N.testbit M (N.of_nat (j + k)) = Sort.is_sprop s) ->
  lean_of_instance_from (bea ns m) M j (List.length ss) u = Some xs.
Proof.
  intros hce. induction us as [|l us ih] in ss, u, xs, j |- *; cbn [imap].
  - intros [= <-]. cbn. intros [= <-] [= <-] _. reflexivity.
  - destruct (level _ l) as [s| |] eqn:hl; cbn [ibind]; try discriminate.
    destruct (imap _ us) as [ss'| |] eqn:hus; cbn [ibind]; try discriminate. intros [= <-] hu.
    cbn [omap]. destruct (ce_level ce l) as [x|] eqn:hx; [|discriminate].
    destruct (omap (ce_level ce) us) as [xs'|] eqn:hxs; [|discriminate]. intros [= <-] hbits.
    assert (hb' : forall k s, nth_error ss' k = Some s -> N.testbit M (N.of_nat (S j + k)) = Sort.is_sprop s).
    { intros k s' hk. rewrite <- (hbits (S k) s' hk). f_equal. lia. }
    cbn [List.length lean_of_instance_from]. pose proof (hbits 0 s eq_refl) as h0. rewrite Nat.add_0_r in h0.
    rewrite h0.
    destruct s as [| |v]; cbn [Sort.is_sprop].
    + cbn [instance_of] in hu. rewrite (ih ss' u xs' (S j) eq_refl hu eq_refl hb').
      apply cenv_at_eq in hce. subst ce. unfold ce_level in hx. cbn [ce_names ce_mask ce_canon] in hx.
      destruct (eval_level ns m l) as [vl|] eqn:ev; [|discriminate].
      pose proof (level_rep _ _ _ _ _ hl ev) as hr. destruct vl; [contradiction|]. cbn in hx. now injection hx as <-.
    + discriminate hu.
    + cbn [instance_of] in hu. destruct (instance_of ss') as [u'| |] eqn:hu'; cbn [ibind] in hu; try discriminate.
      injection hu as <-. pose proof (read_level _ _ _ _ _ _ hce hl hx) as hr. cbn [lean_of_sort] in hr. rewrite hr.
      rewrite (ih ss' u' xs' (S j) eq_refl hu' eq_refl hb'). reflexivity.
Qed.

Lemma read_instance ns m ce us ss u xs :
  cenv_at ns m = Some ce ->
  imap (level (fst (fst (ugen ns m 0 0)))) us = IOk ss -> instance_of ss = IOk u ->
  omap (ce_level ce) us = Some xs -> lean_of_instance (bea ns m) (sort_mask ss) (List.length ss) u = Some xs.
Proof.
  intros hce hss hu hxs. apply (read_instance_from ns m ce us ss u xs _ 0 hce hss hu hxs).
  intros k s hk. cbn. rewrite sort_mask_bit, hk. reflexivity.
Qed.


(** ** The normal form at every mask *)

Lemma param_at_some n ns m m' pos idx idx' :
  param_at n ns m pos idx <> None -> param_at n ns m' pos idx' <> None.
Proof.
  induction ns as [|n' ns ih] in pos, idx, idx' |- *; cbn [param_at]; [easy|].
  destruct (name_eqb n n'); [discriminate|]. apply ih.
Qed.

Lemma eval_level_some ns m m' l : eval_level ns m l <> None -> eval_level ns m' l <> None.
Proof.
  induction l as [|a ih|a iha b ihb|a iha b ihb|n]; cbn [eval_level]; try easy.
  - destruct (eval_level ns m a); [|easy]. destruct (eval_level ns m' a); [easy|]. intros _. now apply ih.
  - destruct (eval_level ns m a) eqn:ea; [|easy]. destruct (eval_level ns m b) eqn:eb; [|easy]. intros _.
    destruct (eval_level ns m' a); [|now apply iha]. destruct (eval_level ns m' b); [easy|now apply ihb].
  - destruct (eval_level ns m b) eqn:eb; [|easy]. destruct (eval_level ns m a) eqn:ea; [|easy]. intros _.
    destruct (eval_level ns m' b) as [vb|]; [|now apply ihb]. destruct (eval_level ns m' a); [|now apply iha].
    now destruct vb.
  - destruct (param_at n ns m 0 0) eqn:hp; [|easy]. intros _.
    destruct (param_at n ns m' 0 0) eqn:hp'; [easy|]. exfalso. exact (param_at_some n ns m m' 0 0 0 ltac:(congruence) hp').
Qed.

Definition atoms_lt (n : nat) (v : nlevel) : Prop :=
  match v with None => True | Some l => Forall (fun a => match fst a with Some i => i < n | None => True end) l end.

Lemma param_at_bound n ns m pos idx i :
  param_at n ns m pos idx = Some (Some i) -> i < idx + List.length (unmasked_from ns m pos).
Proof.
  induction ns as [|n' ns ih] in pos, idx |- *; cbn [param_at unmasked_from]; [discriminate|].
  destruct (N.testbit m (N.of_nat pos)); destruct (name_eqb n n').
  - discriminate.
  - apply ih.
  - intros [= <-]. cbn. lia.
  - intros h. apply ih in h. cbn. lia.
Qed.

Lemma atoms_lt_succ n v : atoms_lt n v -> atoms_lt n (nl_succ v).
Proof.
  destruct v as [l|]; cbn; [|constructor; [cbn; exact I|constructor]].
  intros h. apply Forall_map. eapply Forall_impl; [exact h|]. now intros [b k].
Qed.

Lemma atoms_lt_max n a b : atoms_lt n a -> atoms_lt n b -> atoms_lt n (nl_max a b).
Proof.
  destruct a as [l1|], b as [l2|]; cbn; try easy. intros h1 h2. apply Forall_forall. intros x hx.
  apply In_atoms_union in hx as [hx|hx]; [exact (proj1 (Forall_forall _ _) h1 x hx)|exact (proj1 (Forall_forall _ _)
    h2 x hx)].
Qed.

Lemma eval_level_bound ns m l v : eval_level ns m l = Some v -> atoms_lt (List.length (unmasked_at ns m)) v.
Proof.
  induction l as [|a ih|a iha b ihb|a iha b ihb|n] in v |- *; cbn [eval_level].
  - now intros [= <-].
  - destruct (eval_level ns m a) eqn:e; cbn; [|discriminate]. intros [= <-]. now apply atoms_lt_succ, ih.
  - destruct (eval_level ns m a) eqn:ea; [|discriminate]. destruct (eval_level ns m b) eqn:eb; [|discriminate].
    intros [= <-]. now apply atoms_lt_max; [apply iha|apply ihb].
  - destruct (eval_level ns m b) as [b'|] eqn:eb; [|discriminate].
    destruct (eval_level ns m a) as [a'|] eqn:ea; [|discriminate].
    destruct b' as [s|]; intros e; injection e as e; subst v; [|exact I].
    apply atoms_lt_max; [now apply iha|now apply ihb].
  - destruct (param_at n ns m 0 0) as [[i|]|] eqn:hp; cbn; intros [= <-]; cbn; [|exact I].
    constructor; [|constructor]. cbn. apply param_at_bound in hp. rewrite unmasked_at_from. lia.
Qed.

Lemma xlev_of_atom_some cn a : a <> (None, 0) -> match fst a with Some i => i < List.length cn | None => True end ->
  xlev_of_atom cn a <> None.
Proof.
  destruct a as [[i|] [|k]]; cbn [fst xlev_of_atom]; intros h1 h2; try easy;
    destruct (nth_error cn i) eqn:e; cbn; try easy; apply nth_error_None in e; lia.
Qed.

Lemma xlev_of_some cn v : wf_nl v -> atoms_lt (List.length cn) v -> xlev_of cn v <> None.
Proof.
  destruct v as [[|a l]|]; cbn [xlev_of]; [intros (h & _); congruence| |discriminate].
  intros (_ & _ & hz) hb. revert a hz hb. induction l as [|a' l ih]; intros a hz hb; cbn [xlev_of_atoms].
  - inversion hz as [|? ? hza _]; subst. inversion hb as [|? ? hba _]; subst. now apply xlev_of_atom_some.
  - inversion hz as [|? ? hza hz']; subst. inversion hb as [|? ? hba hb']; subst.
    pose proof (xlev_of_atom_some cn a hza hba) as ha.
    destruct (xlev_of_atom cn a); [|easy]. specialize (ih a' hz' hb'). destruct (xlev_of_atoms cn a' l); easy.
Qed.

Lemma ce_level_mask ns m m' ce ce' l :
  cenv_at ns m = Some ce -> cenv_at ns m' = Some ce' -> ce_level ce l <> None -> ce_level ce' l <> None.
Proof.
  intros h h'. apply cenv_at_eq in h, h'. subst ce ce'. unfold ce_level. cbn [ce_names ce_mask ce_canon].
  destruct (eval_level ns m l) eqn:e; [|easy]. intros _.
  destruct (eval_level ns m' l) as [v|] eqn:e'.
  - cbn. apply xlev_of_some; [exact (eval_level_wf _ _ _ _ e')|]. rewrite length_map. exact (eval_level_bound _ _ _ _ e').
  - exfalso. revert e'. apply (eval_level_some _ m); congruence.
Qed.

Lemma omap_some {A B} (f g : A -> option B) l : (forall x, In x l -> f x <> None -> g x <> None) ->
  omap f l <> None -> omap g l <> None.
Proof.
  induction l as [|x l ih]; cbn [omap]; intros h; [easy|]. destruct (f x) eqn:fx; [|easy].
  destruct (g x) eqn:gx; [|exfalso; apply (h x (or_introl eq_refl)); congruence].
  destruct (omap f l); [|easy]. intros _. destruct (omap g l); [easy|]. exfalso. apply ih; [|easy|easy].
  intros y hy. apply h. now right.
Qed.

Lemma canon_expr_mask ns m m' ce ce' e :
  cenv_at ns m = Some ce -> cenv_at ns m' = Some ce' -> canon_expr ce e <> None -> canon_expr ce' e <> None.
Proof.
  intros h h'. induction e; cbn [canon_expr]; try easy.
  - unfold option_map. destruct (ce_level ce l) eqn:e; [|easy]. intros _.
    destruct (ce_level ce' l) eqn:e'; [easy|]. exfalso. revert e'. apply (ce_level_mask ns m m' ce ce' l h h'). congruence.
  - destruct (omap (ce_level ce) us) eqn:e; [|easy]. intros _. destruct (omap (ce_level ce') us) eqn:e'; [easy|].
    exfalso. revert e'. apply (omap_some (ce_level ce)); [|congruence]. intros x _.
    exact (ce_level_mask ns m m' ce ce' x h h').
  - destruct (canon_expr ce e1); [|easy]. destruct (canon_expr ce e2); [|easy]. intros _.
    destruct (canon_expr ce' e1); [|exfalso; now apply IHe1]. destruct (canon_expr ce' e2); [easy|exfalso; now apply IHe2].
  - destruct (canon_expr ce e1); [|easy]. destruct (canon_expr ce e2); [|easy]. intros _.
    destruct (canon_expr ce' e1); [|exfalso; now apply IHe1]. destruct (canon_expr ce' e2); [easy|exfalso; now apply IHe2].
  - destruct (canon_expr ce e1); [|easy]. destruct (canon_expr ce e2); [|easy]. intros _.
    destruct (canon_expr ce' e1); [|exfalso; now apply IHe1]. destruct (canon_expr ce' e2); [easy|exfalso; now apply IHe2].
  - destruct (canon_expr ce e1); [|easy]. destruct (canon_expr ce e2); [|easy]. destruct (canon_expr ce e3); [|easy].
    intros _. destruct (canon_expr ce' e1); [|exfalso; now apply IHe1].
    destruct (canon_expr ce' e2); [|exfalso; now apply IHe2].
    destruct (canon_expr ce' e3); [easy|exfalso; now apply IHe3].
  - destruct (canon_expr ce e); [|easy]. intros _. destruct (canon_expr ce' e); [easy|exfalso; now apply IHe].
Qed.

Lemma cenv_at_mask ns m ce : cenv_at ns 0 = Some ce -> N.shiftr m (N.of_nat (List.length ns)) = 0%N ->
  exists ce', cenv_at ns m = Some ce'.
Proof.
  unfold cenv_at. rewrite N.shiftr_0_l. intros h hm. rewrite hm. cbn [N.eqb negb orb] in h |- *.
  rewrite orb_false_r in h |- *. destruct (Nat.ltb _ _ || _); [discriminate|]. now eexists.
Qed.

Lemma name_of_binder_binder n : name_of_binder (binder n) = canon_name n.
Proof. destruct n as [|c n]; reflexivity. Qed.


(** ** Plain terms *)

(** Induction on plain terms. *)
Lemma plain_ind (P : term -> Prop) :
  (forall n, P (tRel n)) -> (forall s, P (tSort s)) -> (forall k u, P (tConst k u)) ->
  (forall i u, P (tInd i u)) -> (forall i k u, P (tConstruct i k u)) ->
  (forall f xs, isApp f = false -> xs <> [] -> plainb f = true -> Forall (fun x => plainb x = true) xs ->
     P f -> Forall P xs -> P (tApp f xs)) ->
  (forall na a b, plainb a = true -> plainb b = true -> P a -> P b -> P (tProd na a b)) ->
  (forall na a b, plainb a = true -> plainb b = true -> P a -> P b -> P (tLambda na a b)) ->
  (forall na v a b, plainb v = true -> plainb a = true -> plainb b = true -> P v -> P a -> P b -> P (tLetIn na v a b)) ->
  forall t, plainb t = true -> P t.
Proof.
  intros hrel hsort hconst hind hctor happ hprod hlam hlet t.
  induction t using term_export_ind; intros ht; cbn [plainb] in ht; try discriminate; auto.
  all: match goal with
    | |- _ (tProd _ _ _) => apply andb_prop in ht as [ha hb]; apply hprod; auto
    | |- _ (tLambda _ _ _) => apply andb_prop in ht as [ha hb]; apply hlam; auto
    | |- _ (tLetIn _ _ _ _) => rewrite !andb_true_iff in ht; destruct ht as [[hp ha] hb]; apply hlet; auto
    | |- _ (tApp _ ?args) =>
      rewrite !andb_true_iff in ht; destruct ht as [[[h1 h2] hf] hxs];
      assert (hxs' : Forall (fun x => plainb x = true) args) by (apply Forall_forall, forallb_forall; exact hxs);
      apply happ; auto; [now apply negb_true_iff|now destruct args|];
      clear -H hxs'; induction hxs' as [|x xs hx _ ihx]; constructor; inversion H; auto
    end.
Qed.

Lemma plainb_mkApps f xs : isApp f = false -> xs <> [] -> mkApps f xs = tApp f xs.
Proof. intros h hx. now apply app_not_app. Qed.

Lemma erase_pinvert_plain t : plainb t = true -> erase_pinvert t = t.
Proof.
  revert t. apply plain_ind; try (intros; cbn [erase_pinvert]; congruence).
  intros f xs _ _ _ _ ihf ihxs. cbn [erase_pinvert]. rewrite ihf. f_equal.
  induction ihxs as [|x l hx _ ih]; cbn; [reflexivity|]. now rewrite hx, ih.
Qed.

Lemma strip_casts_plain t : plainb t = true -> strip_casts t = t.
Proof.
  revert t. apply plain_ind; try (intros; cbn [strip_casts]; congruence).
  intros f xs hf hxs _ _ ihf ihxs. cbn [strip_casts]. rewrite ihf.
  replace (map strip_casts xs) with xs; [exact (app_not_app f xs hf hxs)|].
  clear -ihxs. induction ihxs as [|x l hx _ ih]; cbn; [reflexivity|]. f_equal; [symmetry; exact hx|exact ih].
Qed.

(** Plain terms with projections, in the forms of [step_project]. *)
Definition rel_body (b : branch term) : bool := match bbody b with tRel _ => true | _ => false end.

Fixpoint qplainb (t : term) : bool :=
  match t with
  | tRel _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ => true
  | tApp f xs => negb (isApp f) && negb (is_nil xs) && qplainb f && forallb qplainb xs
  | tProd _ a b | tLambda _ a b => qplainb a && qplainb b
  | tLetIn _ v a b => qplainb v && qplainb a && qplainb b
  | tProj _ c => qplainb c
  | tCase _ _ c [b] => qplainb c && rel_body b
  | _ => false
  end.

Lemma qplainb_tApp f xs : isApp f = false -> xs <> [] ->
  qplainb (tApp f xs) = qplainb f && forallb qplainb xs.
Proof. intros h hx. cbn [qplainb]. rewrite h. destruct xs; [congruence|]. reflexivity. Qed.

Lemma qplain_ind (P : term -> Prop) :
  (forall n, P (tRel n)) -> (forall s, P (tSort s)) -> (forall k u, P (tConst k u)) ->
  (forall i u, P (tInd i u)) -> (forall i k u, P (tConstruct i k u)) ->
  (forall f xs, isApp f = false -> xs <> [] -> qplainb f = true -> Forall (fun x => qplainb x = true) xs ->
     P f -> Forall P xs -> P (tApp f xs)) ->
  (forall na a b, qplainb a = true -> qplainb b = true -> P a -> P b -> P (tProd na a b)) ->
  (forall na a b, qplainb a = true -> qplainb b = true -> P a -> P b -> P (tLambda na a b)) ->
  (forall na v a b, qplainb v = true -> qplainb a = true -> qplainb b = true -> P v -> P a -> P b ->
     P (tLetIn na v a b)) ->
  (forall p c, qplainb c = true -> P c -> P (tProj p c)) ->
  (forall ci p c bctx r, qplainb c = true -> P c ->
    P (tCase ci p c [{| bcontext := bctx; bbody := tRel r |}])) ->
  forall t, qplainb t = true -> P t.
Proof.
  intros hrel hsort hconst hind hctor happ hprod hlam hlet hproj hcase t.
  induction t using term_export_ind; intros ht; cbn [qplainb] in ht; try discriminate; auto.
  all: match goal with
    | |- _ (tProd _ _ _) => apply andb_prop in ht as [ha hb]; apply hprod; auto
    | |- _ (tLambda _ _ _) => apply andb_prop in ht as [ha hb]; apply hlam; auto
    | |- _ (tLetIn _ _ _ _) => rewrite !andb_true_iff in ht; destruct ht as [[hp ha] hb]; apply hlet; auto
    | |- _ (tApp _ ?args) =>
      rewrite !andb_true_iff in ht; destruct ht as [[[h1 h2] hf] hxs];
      assert (hxs' : Forall (fun x => qplainb x = true) args) by (apply Forall_forall, forallb_forall;
        exact hxs);
      apply happ; auto; [now apply negb_true_iff|now destruct args|];
      clear -H hxs'; induction hxs' as [|x xs hx _ ihx]; constructor; inversion H; auto
    | |- _ (tProj _ _) => apply hproj; auto
    | |- _ (tCase _ _ _ ?brs) =>
      destruct brs as [|[bctx body] [|]]; try discriminate ht; apply andb_prop in ht as [hc hb];
      destruct body; try discriminate hb; apply hcase; auto
    end.
Qed.

Lemma plain_qplain t : plainb t = true -> qplainb t = true.
Proof.
  revert t. apply plain_ind; intros; cbn [qplainb]; rewrite ?andb_true_iff; repeat split; auto.
  - now apply negb_true_iff.
  - destruct xs; [congruence|reflexivity].
  - apply forallb_forall. intros x hx. eapply Forall_forall in H4; [exact H4|exact hx].
Qed.

Lemma qplain_proj_form n k c P : proj_form n k c P -> qplainb c = true -> qplainb P = true.
Proof. destruct 1; cbn; intros h; now rewrite h. Qed.

(** What an annotation is made of. *)
Lemma f2_qplain (xs ys : list term) : Forall2 (fun _ y => qplainb y = true) xs ys ->
  forallb qplainb ys = true.
Proof. induction 1 as [|x y l l' h _ ih]; [reflexivity|]. cbn. now rewrite h, ih. Qed.

Lemma ann_qplain t T : ann t T -> qplainb T = true.
Proof.
  revert t T. apply (ann_ind' (fun t T => qplainb T = true)).
  - intros t ht. destruct t; destruct ht; reflexivity.
  - intros f xs f' xs' _ hf _ ihxs ha hne. cbn [qplainb]. rewrite ha, hf.
    destruct xs' as [|y ys]; [congruence|].
    exact (f2_qplain _ _ ihxs).
  - intros. cbn. now rewrite H1, H3.
  - intros. cbn. now rewrite H1, H3.
  - intros. cbn. now rewrite H1, H3, H5.
  - intros s n k c rest c' P rest' _ _ hc hP _ ihr. pose proof (qplain_proj_form _ _ _ _ hP hc) as hp.
    destruct rest' as [|r rest']; [exact hp|]. pose proof (proj_form_not_app _ _ _ _ hP) as hna.
    rewrite app_not_app by (congruence || discriminate). cbn [qplainb]. rewrite hna, hp.
    exact (f2_qplain _ _ ihr).
Qed.

(** [norm_term] strips casts and inversion data in the predicates of
    eliminations only. *)
Lemma sc_qplain t : qplainb t = true ->
  qplainb (strip_casts (erase_pinvert t)) = true /\ isApp (strip_casts (erase_pinvert t)) = isApp t /\
  forall G be, lean_of_term G be (strip_casts (erase_pinvert t)) = lean_of_term G be t.
Proof.
  revert t. apply qplain_ind; try (intros; cbn; repeat split; reflexivity).
  - intros f xs hf hxs _ _ (h1 & h2 & h3) ihxs. cbn [erase_pinvert strip_casts].
    rewrite map_map, app_not_app; [|now rewrite h2|now destruct xs].
    assert (hl : Forall (fun x => qplainb (strip_casts (erase_pinvert x)) = true /\
      forall G be, lean_of_term G be (strip_casts (erase_pinvert x)) = lean_of_term G be x) xs)
      by (eapply Forall_impl; [exact ihxs|]; intros x (a & _ & c); now split).
    split; [|split; [reflexivity|]].
    + cbn [qplainb]. rewrite h1, h2, hf. cbn. destruct xs; [congruence|]. cbn [is_nil negb andb].
      apply forallb_forall. intros y hy. apply in_map_iff in hy as (x & <- & hx).
      exact (proj1 (proj1 (Forall_forall _ _) hl x hx)).
    + intros G be. cbn [lean_of_term]. rewrite h3.
      replace (omap (lean_of_term G be) (map (fun x => strip_casts (erase_pinvert x)) xs))
        with (omap (lean_of_term G be) xs); [reflexivity|].
      clear -hl. induction hl as [|x l [_ hx] _ ih]; cbn; [reflexivity|]. now rewrite hx, ih.
  - intros na a b _ _ (a1 & _ & a3) (b1 & _ & b3). cbn [erase_pinvert strip_casts qplainb lean_of_term].
    rewrite a1, b1. split; [reflexivity|]. split; [reflexivity|]. intros. now rewrite a3, b3.
  - intros na a b _ _ (a1 & _ & a3) (b1 & _ & b3). cbn [erase_pinvert strip_casts qplainb lean_of_term].
    rewrite a1, b1. split; [reflexivity|]. split; [reflexivity|]. intros. now rewrite a3, b3.
  - intros na v a b _ _ _ (v1 & _ & v3) (a1 & _ & a3) (b1 & _ & b3).
    cbn [erase_pinvert strip_casts qplainb lean_of_term].
    rewrite v1, a1, b1. split; [reflexivity|]. split; [reflexivity|]. intros. now rewrite v3, a3, b3.
  - intros p c _ (c1 & _ & c3). cbn [erase_pinvert strip_casts qplainb]. split; [exact c1|].
    split; [reflexivity|]. intros. destruct p as [[k [|ii]] np j]; cbn [lean_of_term]; [|reflexivity].
    now rewrite c3.
  - intros ci p c bctx r _ (c1 & _ & c3). cbn [erase_pinvert strip_casts qplainb map bbody rel_body].
    rewrite c1. split; [reflexivity|]. split; [reflexivity|]. intros.
    destruct ci as [[k [|ii]] np rl]; cbn [lean_of_term]; [|reflexivity]. now rewrite c3.
Qed.

Lemma name_of_binder_erase na : name_of_binder (erase_aname na) = name_of_binder na.
Proof. reflexivity. Qed.

Lemma read_erase_plain G be t : plainb t = true ->
  lean_of_term G be (erase_relevance t) = lean_of_term G be t.
Proof.
  intros h. revert t h.
  apply (plain_ind (fun t => lean_of_term G be (erase_relevance t) = lean_of_term G be t));
    try (intros; reflexivity).
  - intros f xs hf hxs _ _ ihf ihxs. cbn [erase_relevance lean_of_term]. rewrite ihf.
    replace (omap (lean_of_term G be) (map erase_relevance xs)) with (omap (lean_of_term G be) xs);
      [reflexivity|].
    clear -ihxs. induction ihxs as [|x l hx _ ih]; cbn; [reflexivity|]. now rewrite hx, ih.
  - intros na a b _ _ iha ihb. cbn [erase_relevance lean_of_term]. now rewrite iha, ihb.
  - intros na a b _ _ iha ihb. cbn [erase_relevance lean_of_term]. now rewrite iha, ihb.
  - intros na v a b _ _ _ ihv iha ihb. cbn [erase_relevance lean_of_term]. now rewrite ihv, iha, ihb.
Qed.

Lemma first_dup_none seen ks :
  NoDup ks -> (forall k, In k ks -> ~ KernameSet.In k seen) -> first_dup_kn seen ks = None.
Proof.
  induction 1 as [|k ks hk hnd ih] in seen |- *; intros hs; cbn; [reflexivity|].
  destruct (KernameSet.mem k seen) eqn:hm.
  { apply KernameSet.mem_spec in hm. exfalso. exact (hs k (or_introl eq_refl) hm). }
  apply ih. intros k' hin h. apply KernameSet.add_spec in h as [->|h]; [exact (hk hin)|].
  exact (hs k' (or_intror hin) h).
Qed.

Lemma expected_constraints_spec n c :
  UnivConstraintSet.In c (expected_constraints n) <-> exists i, i < n /\ c = type1_le i.
Proof.
  unfold expected_constraints. assert (h : forall l s, UnivConstraintSet.In c (fold_left (fun cs i =>
    UnivConstraintSet.add (UnivConstraint.make type1_universe ConstraintType.Le (Universe.of_level (Level.lvar i))) cs)
    l s) <-> UnivConstraintSet.In c s \/ exists i, In i l /\ c = type1_le i).
  { induction l as [|i l ih]; intros s; cbn [fold_left].
    - split; [now left|]. intros [h|(i & [] & _)]. exact h.
    - rewrite ih, UnivConstraintSet.add_spec. split.
      + intros [[->|h]|(j & hj & ->)]; [right; exists i; split; [now left|reflexivity]|now left|right; exists j; split;
          [now right|reflexivity]].
      + intros [h|(j & [<-|hj] & ->)].
        * left. now right.
        * left. now left.
        * right. exists j. split; [exact hj|reflexivity]. }
  rewrite h. split.
  - intros [h'|(i & hi & ->)]; [now apply UnivConstraintSet.empty_spec in h'|]. apply in_seq in hi. exists i.
    split; [lia|reflexivity].
  - intros (i & hi & ->). right. exists i. split; [apply in_seq; lia|reflexivity].
Qed.

Lemma ugen_mask0 ns pos idx :
  ugen ns 0 pos idx = (map (fun '(i, n) => (n, Sort.sType (Universe.of_level (Level.lvar i))))
                          (combine (seq idx (List.length ns)) ns),
                       map (fun n => nNamed (show_name n)) ns, idx + List.length ns).
Proof.
  induction ns as [|n ns ih] in pos, idx |- *; cbn [ugen]; [cbn; now rewrite Nat.add_0_r|].
  rewrite N.bits_0, ih. cbn. now rewrite Nat.add_succ_r.
Qed.

(** ** The normal form of a file *)

Lemma canon_x_parts ds xs : canon_x ds = Some xs ->
  exists xs0, omap (canon_decl_at (heads_of ds) 0) ds = Some xs0 /\ names_unique (all_names xs0) = true /\
    xs = sort_by xdecl_key xs0.
Proof.
  rewrite canon_x_eq. destruct omap as [xs0|]; [|discriminate]. destruct names_unique eqn:hu; [|discriminate].
  destruct lean_readable; [|discriminate]. intros [= <-]. now exists xs0.
Qed.

Lemma canon_decl_name H m d y : canon_decl_at H m d = Some y -> xdecl_name y = canon_name (xdecl_name d).
Proof.
  destruct d as [c|i|q]; cbn [canon_decl_at].
  - destruct cenv_at; [|discriminate]. destruct canon_term; [|discriminate].
    destruct (match xc_body c with Some b => _ | None => _ end); [|discriminate]. now intros [= <-].
  - destruct cenv_at; [|discriminate]. destruct canon_term; [|discriminate]. destruct pi_names; [|discriminate].
    destruct omap; [|discriminate]. destruct omap; [|discriminate]. now intros [= <-].
  - destruct cenv_at; [|discriminate]. destruct canon_term; [|discriminate]. now intros [= <-].
Qed.

Lemma canon_x_names_nodup ds xs : canon_x ds = Some xs ->
  NoDup (map (fun d => render_name (canon_name (xdecl_name d))) ds).
Proof.
  intros h. destruct (canon_x_parts _ _ h) as (xs0 & ho & hu & _).
  apply names_unique_spec, NoDup_decl_keys in hu. apply omap_Forall2 in ho.
  replace (map (fun d => render_name (canon_name (xdecl_name d))) ds) with (map xdecl_key xs0); [exact hu|].
  clear -ho. induction ho as [|d y l ys e _ ih]; [reflexivity|]. cbn. rewrite ih. f_equal.
  unfold xdecl_key. now rewrite (canon_decl_name _ _ _ _ e).
Qed.

Lemma canon_x_inj ds xs d1 d2 : canon_x ds = Some xs -> In d1 ds -> In d2 ds ->
  canon_name (xdecl_name d1) = canon_name (xdecl_name d2) -> d1 = d2.
Proof.
  intros h h1 h2 e. apply (NoDup_map_in_inj _ _ _ _ (canon_x_names_nodup _ _ h) h1 h2). cbn. now rewrite e.
Qed.

Lemma canon_x_nodup ds xs : canon_x ds = Some xs -> NoDup ds.
Proof. intros h. exact (NoDup_map_inv _ _ (canon_x_names_nodup _ _ h)). Qed.

Lemma is_quot_cert_kn n m : is_quot_cert (kn n m) = false.
Proof. reflexivity. Qed.

Lemma is_ctor_params_cert_kn n m : is_ctor_params_cert (kn n m) = false.
Proof. reflexivity. Qed.


Lemma omap_perm {A B} (f : A -> option B) l l' m m' :
  omap f l = Some l' -> omap f m = Some m' -> Permutation l m -> Permutation l' m'.
Proof.
  intros hl hm hp. apply omap_Forall2 in hl, hm.
  assert (hd : forall (x : A) y, f x = Some y -> y = match f x with Some y => y | None => y end).
  { intros x y ->. reflexivity. }
  destruct l' as [|y0 l'].
  - inversion hl; subst. apply Permutation_nil in hp as ->. now inversion hm.
  - set (g := fun x => match f x with Some y => y | None => y0 end).
    assert (el : forall l l', Forall2 (fun x y => f x = Some y) l l' -> l' = map g l).
    { intros k k' hk. induction hk as [|x y k k' e _ ih]; [reflexivity|]. cbn. unfold g at 1. now rewrite e, ih. }
    rewrite (el _ _ hl), (el _ _ hm). now apply Permutation_map.
Qed.


(** ** Reading the translation of an expression *)

Section ReadTr.
Variable ds : list xdecl.
Variable G : benv.
(** The declarations of [G] that the reading may meet. *)
Variable Pres : kername -> Prop.
Hypothesis HGc : forall c m, In (XDConst c) ds -> Pres (kn (xc_name c) m) ->
  N.shiftr m (N.of_nat (List.length (xc_univs c))) = 0%N ->
  univ_arity G false (kn (xc_name c) m) m = Some (List.length (xc_univs c)).
Hypothesis HGi : forall i m, In (XDInd i) ds -> Pres (kn (xi_name i) m) ->
  N.shiftr m (N.of_nat (List.length (xi_univs i))) = 0%N ->
  univ_arity G true (kn (xi_name i) m) m = Some (List.length (xi_univs i)).
Hypothesis HGk : forall i m j c, In (XDInd i) ds -> Pres (kn (xi_name i) m) -> nth_error (xi_ctors i) j = Some c ->
  ctor_name G (kn (xi_name i) m) j = Some (canon_name (xk_name c)).
Hypothesis HGr : forall i r m, rec_in ds i r -> Pres (kn_rec (xrec_name r) m) ->
  N.shiftr m (N.of_nat (List.length (xrec_univs r))) = 0%N ->
  univ_arity G false (kn_rec (xrec_name r) m) m = Some (List.length (xrec_univs r)).
Hypothesis HGq : forall q m, In (XDQuot q) ds -> Pres (kn (xq_name q) m) ->
  N.shiftr m (N.of_nat (List.length (xq_univs q))) = 0%N ->
  univ_arity G false (kn (xq_name q) m) m = Some (List.length (xq_univs q)).

Abbreviation syms := (symbol_table ds).

Lemma read_ref ns m ce n us ss t xs :
  cenv_at ns m = Some ce ->
  imap (level (fst (fst (ugen ns m 0 0)))) us = IOk ss ->
  omap (ce_level ce) us = Some xs -> tref syms n ss = IOk t -> Forall Pres (term_refs t) ->
  lean_of_term G (bea ns m) t = Some (XConst (canon_name n) xs).
Proof.
  intros hce hss hxs. unfold tref. destruct (symbol_of syms n) as [s| |] eqn:hs; cbn [ibind]; try discriminate.
  pose proof (symbol_kinds ds n s hs) as hk.
  destruct Nat.ltb; [discriminate|]. destruct (negb _) eqn:har; [discriminate|].
  apply negb_false_iff, Nat.eqb_eq in har.
  destruct (instance_of ss) as [u| |] eqn:hu; cbn [ibind]; try discriminate. intros [= <-] hpres.
  pose proof (read_instance _ _ _ _ _ _ _ hce hss hu hxs) as hri.
  pose proof (sort_mask_shiftr ss) as hsh.
  destruct s as [c|i|i j|i r|q].
  5: { destruct hk as [hin <-]. cbn [symbol_univs] in har. rewrite har in hsh.
       cbn [ref_term term_refs] in hpres |- *. inversion hpres as [|? ? hp _]; subst. cbn [lean_of_term].
       rewrite decode_kn_kn. unfold reference_of. rewrite decode_kn_kn.
       rewrite (HGq q _ hin hp hsh), hsh. cbn [N.eqb]. rewrite <- har, hri. reflexivity. }
  all: cbn [ref_term term_refs ind inductive_mind] in hpres |- *;
    inversion hpres as [|? ? hp _]; subst; cbn [lean_of_term]; try (unfold ind; cbv iota).
  - destruct hk as [hin <-]. rewrite decode_kn_kn. unfold reference_of. rewrite decode_kn_kn.
    cbn [symbol_univs] in har. rewrite har in hsh. rewrite (HGc c _ hin hp hsh), hsh. cbn [N.eqb].
    rewrite <- har, hri. reflexivity.
  - destruct hk as [hin <-]. unfold decl_name_of. rewrite decode_kn_kn. unfold reference_of.
    rewrite decode_kn_kn. cbn [symbol_univs] in har. rewrite har in hsh. rewrite (HGi i _ hin hp hsh), hsh. cbn [N.eqb].
    rewrite <- har, hri. reflexivity.
  - destruct hk as (hin & c & hc & <-). rewrite (HGk i _ j c hin hp hc). unfold reference_of.
    rewrite decode_kn_kn. cbn [symbol_univs] in har. rewrite har in hsh. rewrite (HGi i _ hin hp hsh), hsh. cbn [N.eqb].
    rewrite <- har, hri. reflexivity.
  - destruct hk as [hr <-]. rewrite decode_kn_rec. unfold reference_of. rewrite decode_kn_rec.
    cbn [symbol_univs] in har. rewrite har in hsh. rewrite (HGr i r _ hr hp hsh), hsh. cbn [N.eqb].
    rewrite <- har, hri. reflexivity.
Qed.

Lemma read_nat_chain be k tz ts :
  lean_of_term G be tz = Some (XConst nat_zero_name []) ->
  lean_of_term G be ts = Some (XConst nat_succ_name []) ->
  lean_of_term G be (Nat.iter k (fun acc => app ts [acc]) tz) = Some (nat_chain k).
Proof.
  intros hz hs. induction k as [|k ih]; [exact hz|].
  unfold nat_chain. rewrite !Nat.iter_succ. fold (nat_chain k). cbv beta.
  unfold app at 1. rewrite read_mkApps, hs. cbn [omap]. rewrite ih. reflexivity.
Qed.

Lemma Forall_app_inv {A} (P : A -> Prop) l l' : Forall P (l ++ l') -> Forall P l /\ Forall P l'.
Proof. intros h. split; apply Forall_forall; intros x hx; apply (proj1 (Forall_forall _ _) h); apply in_app_iff; auto. Qed.

Lemma Forall_refs_app1 (P : kername -> Prop) f x : Forall P (term_refs (app f [x])) ->
  Forall P (term_refs f) /\ Forall P (term_refs x).
Proof.
  unfold app. intros h. destruct f; cbn [mkApps term_refs flat_map] in h |- *; rewrite ?app_nil_r in h;
    try exact (Forall_app_inv _ _ _ h).
  rewrite flat_map_app in h. cbn [flat_map] in h. rewrite app_nil_r in h.
  apply Forall_app_inv in h as [h1 h2]. apply Forall_app_inv in h2 as [h2 h3]. split; [|exact h3].
  apply Forall_app_intro; assumption.
Qed.

Lemma Forall_refs_nat_iter (P : kername -> Prop) k succ zero :
  Forall P (term_refs (Nat.iter (S k) (fun acc => app succ [acc]) zero)) ->
  Forall P (term_refs succ) /\ Forall P (term_refs zero).
Proof.
  induction k as [|k ih]; intros h; rewrite Nat.iter_succ in h; apply Forall_refs_app1 in h as [h1 h2];
    [split; [exact h1|exact h2]|]. split; [exact h1|exact (proj2 (ih h2))].
Qed.

Theorem read_tr ns m env uctx ce e t x :
  universe_context ns m = IOk (env, uctx) -> cenv_at ns m = Some ce -> core_e e ->
  tr syms env e = IOk t -> Forall Pres (term_refs t) -> canon_expr ce e = Some x ->
  lean_of_term G (bea ns m) t = Some x.
Proof.
  intros hu hce. pose proof (universe_context_spec _ _ _ _ hu) as hspec.
  destruct (ugen ns m 0 0) as [[e0 nm] k] eqn:hg. destruct hspec as [-> _].
  replace e0 with (fst (fst (ugen ns m 0 0))) by now rewrite hg. clear hg.
  induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s]
    in t, x |- *; intros hc; cbn [tr canon_expr].
  - intros [= <-] _ [= <-]. cbn. now rewrite N2Nat.id.
  - destruct (level _ l) as [srt| |] eqn:hl; cbn [ibind]; try discriminate. intros [= <-] _.
    destruct (ce_level ce l) as [y|] eqn:hy; cbn; [|discriminate]. intros [= <-].
    cbn [lean_of_term]. now rewrite (read_level _ _ _ _ _ _ hce hl hy).
  - destruct (imap _ us) as [ss| |] eqn:hss; cbn [ibind]; try discriminate. intros ht hp.
    destruct (omap (ce_level ce) us) as [xs|] eqn:hxs; [|discriminate]. intros [= <-].
    exact (read_ref _ _ _ _ _ _ _ _ hce hss hxs ht hp).
  - destruct hc as [hcf hca].
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ f) as [tf| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    apply Forall_refs_app1 in hp as [hpf hpa].
    destruct (canon_expr ce f) as [xf|] eqn:hxf; [|discriminate].
    destruct (canon_expr ce a) as [xa|] eqn:hxa; [|discriminate]. intros [= <-].
    change (lean_of_term G (bea ns m) (mkApps tf [ta]) = Some (XApp xf xa)).
    rewrite read_mkApps, (ihf tf xf hcf eq_refl hpf eq_refl). cbn [omap].
    rewrite (iha ta xa hca eq_refl hpa eq_refl). reflexivity.
  - destruct hc as [hca hcb].
    destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpa hpb].
    destruct (canon_expr ce a) as [xa|] eqn:hxa; [|discriminate].
    destruct (canon_expr ce b) as [xb|] eqn:hxb; [|discriminate]. intros [= <-].
    cbn [lean_of_term option_map].
    rewrite (iha ta xa hca eq_refl hpa eq_refl), (ihb tb xb hcb eq_refl hpb eq_refl).
    now rewrite name_of_binder_binder.
  - destruct hc as [hca hcb].
    destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpa hpb].
    destruct (canon_expr ce a) as [xa|] eqn:hxa; [|discriminate].
    destruct (canon_expr ce b) as [xb|] eqn:hxb; [|discriminate]. intros [= <-].
    cbn [lean_of_term option_map].
    rewrite (iha ta xa hca eq_refl hpa eq_refl), (ihb tb xb hcb eq_refl hpb eq_refl).
    now rewrite name_of_binder_binder.
  - destruct hc as (hca & hcv & hcb).
    destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ v) as [tv| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpv hp]. apply Forall_app_inv in hp as [hpa hpb].
    destruct (canon_expr ce a) as [xa|] eqn:hxa; [|discriminate].
    destruct (canon_expr ce v) as [xv|] eqn:hxv; [|discriminate].
    destruct (canon_expr ce b) as [xb|] eqn:hxb; [|discriminate]. intros [= <-].
    cbn [lean_of_term option_map].
    rewrite (iha ta xa hca eq_refl hpa eq_refl), (ihv tv xv hcv eq_refl hpv eq_refl),
      (ihb tb xb hcb eq_refl hpb eq_refl).
    now rewrite name_of_binder_binder.
  - destruct hc.
  - rewrite parse_decimal_value. destruct (decimal_value s) as [kk|]; [|discriminate].
    destruct (100000 <? kk)%N; [discriminate|].
    destruct (tref _ _ []) as [tz| |] eqn:hz; cbn [ibind]; try discriminate.
    destruct (tref _ (nat_name ++ [NStr "succ"])%list []) as [ts| |] eqn:hsu; cbn [ibind]; try discriminate.
    intros [= <-] hp [= <-]. destruct (N.to_nat kk) as [|k'].
    + exact (read_ref ns m ce _ [] [] _ [] hce eq_refl eq_refl hz hp).
    + destruct (Forall_refs_nat_iter _ _ _ _ hp) as [hps hpz]. apply read_nat_chain.
      * exact (read_ref ns m ce _ [] [] _ [] hce eq_refl eq_refl hz hpz).
      * exact (read_ref ns m ce _ [] [] _ [] hce eq_refl eq_refl hsu hps).
  - discriminate.
Qed.

Lemma tr_plainb env e t : core_e e -> tr syms env e = IOk t -> plainb t = true.
Proof.
  induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s]
    in t |- *; cbn [tr core_e]; intros hc.
  - now intros [= <-].
  - destruct level; cbn; try discriminate. now intros [= <-].
  - destruct imap; cbn [ibind]; try discriminate. apply tref_plain.
  - destruct hc as [hcf hca]. destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ f) as [tf| |]; cbn [ibind]; try discriminate. intros [= <-]. apply plainb_app; auto.
  - destruct hc as [hca hcb]. destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-]. cbn.
    now rewrite (iha _ hca eq_refl), (ihb _ hcb eq_refl).
  - destruct hc as [hca hcb]. destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-]. cbn.
    now rewrite (iha _ hca eq_refl), (ihb _ hcb eq_refl).
  - destruct hc as (hca & hcv & hcb). destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ v) as [tv| |]; cbn [ibind]; try discriminate. intros [= <-]. cbn.
    now rewrite (iha _ hca eq_refl), (ihv _ hcv eq_refl), (ihb _ hcb eq_refl).
  - destruct hc.
  - destruct parse_decimal; [|discriminate]. destruct (_ <? _)%N; [discriminate|].
    destruct (tref _ _ []) as [tz| |] eqn:hz; cbn [ibind]; try discriminate.
    destruct (tref _ (nat_name ++ [NStr "succ"])%list []) as [tsu| |] eqn:hsu; cbn [ibind]; try discriminate.
    intros [= <-]. apply plainb_nat_iter; eapply tref_plain; eassumption.
  - discriminate.
Qed.

Lemma proj_form_refs n k c P : proj_form n k c P -> term_refs P = term_refs c.
Proof. destruct 1; cbn; now rewrite ?app_nil_r. Qed.

Lemma read_proj_form be n k c P x : proj_form n k c P -> lean_of_term G be c = Some x ->
  lean_of_term G be P = Some (XProj (canon_name n) (N.of_nat k) x).
Proof.
  destruct 1 as [m np c hq|m ci p bctx c hci hq hk]; intros h.
  - cbn [lean_of_term ind]. rewrite hq. unfold decl_name_of at 1. rewrite decode_kn_kn. cbn. now rewrite h.
  - destruct ci as [ci_i np rl]. cbn in hci. subst ci_i. cbn [lean_of_term ind].
    replace (Nat.ltb (List.length bctx - 1 - k) (List.length bctx)) with true by (symmetry;
      apply Nat.ltb_lt; lia).
    rewrite hq. cbn [negb andb]. unfold decl_name_of at 1. rewrite decode_kn_kn. cbn. rewrite h.
    do 3 f_equal. lia.
Qed.

(** The reading of an annotation of what [tr] writes. *)
Theorem read_ann ns m env uctx ce e t T x :
  universe_context ns m = IOk (env, uctx) -> cenv_at ns m = Some ce ->
  tr syms env e = IOk t -> ann t T -> Forall Pres (term_refs T) -> canon_expr ce e = Some x ->
  lean_of_term G (bea ns m) T = Some x.
Proof.
  intros hu hce.
  assert (hcore : forall e t T x, core_e e -> tr syms env e = IOk t -> ann t T -> Forall Pres (term_refs T) ->
    canon_expr ce e = Some x -> lean_of_term G (bea ns m) T = Some x).
  { intros e0 t0 T0 x0 hc ht ha hp hx. pose proof (tr_plainb _ _ _ hc ht) as hpt.
    destruct (ann_plain_inv _ _ hpt ha) as [hpT he].
    rewrite <- read_erase_plain, he, read_erase_plain by assumption.
    apply (read_tr ns m env uctx ce e0 t0 x0 hu hce hc ht); [|exact hx]. now rewrite <- (ann_refs _ _ ha). }
  induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s]
    in t, T, x |- *; intros ht ha hp hx; try (refine (hcore _ _ _ _ _ ht ha hp hx); exact I);
      cbn [tr canon_expr] in ht, hx.
  - destruct (tr _ _ a) as [ta| |] eqn:hta; cbn [ibind] in ht; try discriminate.
    destruct (tr _ _ f) as [tf| |] eqn:htf; cbn [ibind] in ht; try discriminate. injection ht as <-.
    destruct (ann_app1_inv _ _ _ (tr_pplain ds _ _ _ htf) ha) as (Tf & Ta & haf & haa & ->).
    apply Forall_refs_app1 in hp as [hpf hpa].
    destruct (canon_expr ce f) as [xf|]; [|discriminate].
    destruct (canon_expr ce a) as [xa|]; [|discriminate].
    injection hx as <-. rewrite read_mkApps, (ihf _ _ _ eq_refl haf hpf eq_refl). cbn [omap].
    rewrite (iha _ _ _ eq_refl haa hpa eq_refl). reflexivity.
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind] in ht; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind] in ht; try discriminate. injection ht as <-.
    destruct (ann_lam_inv _ _ _ _ ha) as (na' & A & B & -> & e & haa & hab).
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpa hpb].
    destruct (canon_expr ce a) as [xa|]; [|discriminate].
    destruct (canon_expr ce b) as [xb|]; [|discriminate].
    injection hx as <-. cbn [lean_of_term option_map].
    rewrite (iha _ _ _ eq_refl haa hpa eq_refl), (ihb _ _ _ eq_refl hab hpb eq_refl).
    now rewrite <- name_of_binder_erase, e, name_of_binder_erase, name_of_binder_binder.
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind] in ht; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind] in ht; try discriminate. injection ht as <-.
    destruct (ann_prod_inv _ _ _ _ ha) as (na' & A & B & -> & e & haa & hab).
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpa hpb].
    destruct (canon_expr ce a) as [xa|]; [|discriminate].
    destruct (canon_expr ce b) as [xb|]; [|discriminate].
    injection hx as <-. cbn [lean_of_term option_map].
    rewrite (iha _ _ _ eq_refl haa hpa eq_refl), (ihb _ _ _ eq_refl hab hpb eq_refl).
    now rewrite <- name_of_binder_erase, e, name_of_binder_erase, name_of_binder_binder.
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind] in ht; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind] in ht; try discriminate.
    destruct (tr _ _ v) as [tv| |]; cbn [ibind] in ht; try discriminate. injection ht as <-.
    destruct (ann_let_inv _ _ _ _ _ ha) as (na' & V & A & B & -> & e & hav & haa & hab).
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpv hp]. apply Forall_app_inv in hp as [hpa hpb].
    destruct (canon_expr ce a) as [xa|]; [|discriminate].
    destruct (canon_expr ce v) as [xv|]; [|discriminate].
    destruct (canon_expr ce b) as [xb|]; [|discriminate].
    injection hx as <-. cbn [lean_of_term option_map].
    rewrite (ihv _ _ _ eq_refl hav hpv eq_refl), (iha _ _ _ eq_refl haa hpa eq_refl),
      (ihb _ _ _ eq_refl hab hpb eq_refl).
    now rewrite <- name_of_binder_erase, e, name_of_binder_erase, name_of_binder_binder.
  - destruct (tr _ _ c) as [tc| |]; cbn [ibind] in ht; try discriminate. injection ht as <-.
    destruct (ann_proj_inv _ _ _ ha) as (n & k & c' & hs & hc & hP).
    change (projection_var (projection_prefix ^ render_name tn ^ ":" ^ string_of_N j) = Some (render_name n,
      k))
      in hs.
    rewrite projection_var_spec in hs.
    pose proof (f_equal (fun o => match o with Some (a, _) => a | None => String.EmptyString end) hs) as hn.
    pose proof (f_equal (fun o => match o with Some (_, b) => b | None => 0%N end) hs) as hk.
    cbv beta iota in hn, hk. subst k. apply render_name_inj in hn as ->.
    rewrite (proj_form_refs _ _ _ _ hP) in hp.
    destruct (canon_expr ce c) as [xc|]; [|discriminate]. injection hx as <-.
    rewrite (read_proj_form _ _ _ _ _ _ hP (ihc _ _ _ eq_refl hc hp eq_refl)). now rewrite N2Nat.id.
Qed.

End ReadTr.

(** ** The normal form commutes with the reading *)

Lemma contract_x_fold H xs f :
  contract_x H (fold_left XApp xs f) = fold_left XApp (map (contract_x H) xs) (contract_x H f).
Proof. induction xs as [|x xs ih] in f |- *; [reflexivity|]. cbn [fold_left map]. now rewrite ih. Qed.

Lemma read_not_app G be t x : isApp t = false -> lean_of_term G be t = Some x -> xnot_app x = true.
Proof.
  destruct t; try discriminate; cbn [lean_of_term]; intros _ h;
    repeat match type of h with
    | context [match ?m with _ => _ end] => destruct m; try discriminate h
    end; try (injection h as <-); try reflexivity; unfold option_map in h;
    repeat match type of h with
    | context [match ?m with _ => _ end] => destruct m; try discriminate h
    end; try (injection h as <-); reflexivity.
Qed.

Lemma fold_XApp_not_bvar xs f n : xs <> [] -> fold_left XApp xs f <> XBVar n.
Proof.
  intros hne. destruct xs as [|x xs] using rev_ind; [congruence|]. rewrite fold_left_app. cbn. discriminate.
Qed.

Lemma read_bvar G be t n : qplainb t = true -> lean_of_term G be t = Some (XBVar n) ->
  t = tRel (N.to_nat n).
Proof.
  intros hp h. destruct t; cbn [qplainb] in hp; try discriminate hp.
  1: { cbn in h. injection h as <-. now rewrite Nat2N.id. }
  all: try (cbn [lean_of_term] in h; unfold option_map in h; repeat match type of h with
      | context [match ?m with _ => _ end] => destruct m; try discriminate h end; discriminate h).
  cbn [lean_of_term] in h. destruct (lean_of_term G be t) as [f'|]; [|discriminate].
  destruct (omap _ args) as [xs'|] eqn:ho; [|discriminate]. injection h as h.
  rewrite !andb_true_iff in hp. destruct hp as [[[_ hne] _] _].
  exfalso. refine (fold_XApp_not_bvar xs' f' n _ h). intros ->. destruct args; [discriminate|].
  cbn in ho. destruct lean_of_term; [|discriminate]. destruct omap; discriminate.
Qed.

Definition flag_of (d : Env.context_decl) : bool := match decl_body d with Some _ => true | None => false end.

Ltac kill_read h := cbn [lean_of_term] in h; try unfold option_map in h;
  repeat match type of h with context [match ?m with _ => _ end] => destruct m; try discriminate h end;
  try discriminate h.

Lemma peel_read G be T : qplainb T = true -> forall X,
  lean_of_term G be T = Some X ->
  let '(Δ, body) := peel_binders T in let '(d, bx) := peel_x X in
  d = map flag_of Δ /\ lean_of_term G be body = Some bx.
Proof.
  revert T. apply (qplain_ind (fun T => forall X, lean_of_term G be T = Some X ->
    let '(Δ, body) := peel_binders T in let '(d, bx) := peel_x X in
    d = map flag_of Δ /\ lean_of_term G be body = Some bx)).
  1-5: intros; match goal with h : lean_of_term _ _ ?t = Some ?X |- _ =>
         destruct X; cbn [peel_binders peel_x]; try (split; [reflexivity|exact h]); kill_read h end.
  - intros f xs hf hxs _ _ _ _ X h. cbn [peel_binders lean_of_term] in h |- *.
    destruct (lean_of_term G be f) as [f'|]; [|discriminate].
    destruct (omap (lean_of_term G be) xs) as [xs'|] eqn:ho; [|discriminate]. injection h as <-.
    destruct xs' as [|x' xs'] using rev_ind.
    { destruct xs; [congruence|]. cbn in ho. destruct lean_of_term; [|discriminate]. destruct omap; discriminate. }
    rewrite fold_left_app. cbn [fold_left peel_x]. split; [reflexivity|]. now rewrite ?fold_left_app.
  - intros na a b _ _ _ _ X h. cbn [peel_binders].
    destruct X; cbn [peel_x]; try (split; [reflexivity|exact h]); kill_read h.
  - intros na a b _ _ _ ihb X h. cbn [lean_of_term option_map] in h.
    destruct (lean_of_term G be a) as [A'|]; [|discriminate].
    destruct (lean_of_term G be b) as [b'|] eqn:hb; [|discriminate]. injection h as <-.
    specialize (ihb b' eq_refl). cbn [peel_binders peel_x]. destruct (peel_binders b) as [D body].
    destruct (peel_x b') as [d bx]. destruct ihb as [-> hbody]. split; [|exact hbody].
    unfold flag_of. rewrite map_app. reflexivity.
  - intros na v a b _ _ _ _ _ ihb X h. cbn [lean_of_term option_map] in h.
    destruct (lean_of_term G be v) as [v'|]; [|discriminate].
    destruct (lean_of_term G be a) as [A'|]; [|discriminate].
    destruct (lean_of_term G be b) as [b'|] eqn:hb; [|discriminate]. injection h as <-.
    specialize (ihb b' eq_refl). cbn [peel_binders peel_x]. destruct (peel_binders b) as [D body].
    destruct (peel_x b') as [d bx]. destruct ihb as [-> hbody]. split; [|exact hbody].
    unfold flag_of. rewrite map_app. reflexivity.
  - intros p c _ _ X h. cbn [peel_binders].
    destruct X; cbn [peel_x]; try (split; [reflexivity|exact h]); kill_read h.
  - intros ci p c bctx r _ _ X h. cbn [peel_binders].
    destruct X; cbn [peel_x]; try (split; [reflexivity|exact h]); kill_read h.
Qed.

Lemma ext_list_x Δ :
  ext_list Δ = map (fun n => tRel (N.to_nat n)) (ext_x_rec [] 0 (map flag_of Δ)).
Proof.
  unfold ext_list. change (@nil term) with (map (fun n : N => tRel (N.to_nat n)) []). change 0%N with (N.of_nat 0).
  generalize (@nil N) as acc. generalize 0 as p.
  induction Δ as [|d Δ ih]; intros p acc; [reflexivity|]. cbn [ext_list_rec map ext_x_rec].
  unfold flag_of. destruct (decl_body d); rewrite <- Nat2N.inj_succ, <- ih; [reflexivity|].
  cbn [map]. now rewrite Nat2N.id.
Qed.

Lemma rels_bvars G be args args' ns :
  Forall (fun a => qplainb a = true) args ->
  Forall2 (fun a a' => lean_of_term G be a = Some a') args args' ->
  rels_eqb args (map (fun n => tRel (N.to_nat n)) ns) = bvars_eqb args' ns.
Proof.
  intros hp h. induction h as [|a a' args args' ha _ ih] in ns, hp |- *; destruct ns as [|n ns];
    try reflexivity; try (destruct a, a'; reflexivity).
  inversion hp as [|? ? hpa hps]; subst. cbn [map rels_eqb bvars_eqb].
  destruct a' as [m| | | | | | | | |].
  2-10: destruct a; try reflexivity; cbn in ha; try (injection ha as ha; discriminate ha).
  apply read_bvar in ha; [|exact hpa]. subst a. cbn [rels_eqb]. rewrite ih by exact hps. f_equal.
  apply eq_true_iff_eq. rewrite Nat.eqb_eq, N.eqb_eq. split.
  - intros e. apply (f_equal N.of_nat) in e. now rewrite !N2Nat.id in e.
  - now intros ->.
Qed.

Section Contract.
Variable ds : list xdecl.
Hypothesis Hcnames : NoDup (map (fun n => name_key (canon_name n)) (all_names ds)).
Variable G : benv.
Variable be : back_env.
Variable Pres : kername -> Prop.
Hypothesis HGk : forall i m j c, In (XDInd i) ds -> Pres (kn (xi_name i) m) -> nth_error (xi_ctors i) j = Some c ->
  ctor_name G (kn (xi_name i) m) j = Some (canon_name (xk_name c)).

Abbreviation H := (heads_of ds).

(** The references of a translated term: to the input's declarations,
    at some mask, present. *)
Definition ref_atom (t : term) : Prop :=
  match t with
  | tConst k _ => (exists c m, In (XDConst c) ds /\ k = kn (xc_name c) m) \/
      (exists i r m, rec_in ds i r /\ k = kn_rec (xrec_name r) m) \/
      (exists q m, In (XDQuot q) ds /\ k = kn (xq_name q) m)
  | tInd i _ => exists i' m, In (XDInd i') ds /\ i = ind (kn (xi_name i') m)
  | tConstruct i j _ =>
    exists i' m c, In (XDInd i') ds /\ i = ind (kn (xi_name i') m) /\ Pres (kn (xi_name i') m) /\
      nth_error (xi_ctors i') j = Some c
  | _ => True
  end.

Fixpoint refs_ok (t : term) : Prop :=
  match t with
  | tApp f xs => refs_ok f /\ (fix go l := match l with [] => True | x :: l => refs_ok x /\ go l end) xs
  | tProd _ a b | tLambda _ a b => refs_ok a /\ refs_ok b
  | tLetIn _ v a b => refs_ok v /\ refs_ok a /\ refs_ok b
  | tProj _ c | tCase _ _ c _ => refs_ok c
  | t => ref_atom t
  end.

Lemma refs_ok_app f xs : refs_ok (tApp f xs) <-> refs_ok f /\ Forall refs_ok xs.
Proof.
  cbn [refs_ok]. split; intros [hf hxs]; split; try exact hf.
  - induction xs as [|x xs ih]; [constructor|]. destruct hxs as [h1 h2]. constructor; [exact h1|exact (ih h2)].
  - induction hxs as [|x xs h1 _ ih]; [exact I|]. split; [exact h1|exact ih].
Qed.

(** A name of a declaration that it does not make a head is no head. *)
Lemma not_head d n : In d ds -> In n (LeanNormProps.names_of d) ->
  ~ In (name_key (canon_name n)) (head_keys d) ->
  KernameSet.mem (name_key (canon_name n)) H = false.
Proof.
  intros hd hn hk. destruct (KernameSet.mem _ H) eqn:h; [|reflexivity]. exfalso.
  apply heads_of_mem, in_flat_map in h as (d' & hd' & hk').
  assert (hn' : exists n', In n' (LeanNormProps.names_of d') /\
    name_key (canon_name n') = name_key (canon_name n)).
  { destruct d' as [c|i|q]; cbn [head_keys] in hk'; [destruct hk'| |destruct hk'].
    cbn [map] in hk'. destruct hk' as [e|hk']; [exists (xi_name i); split; [now left|exact e]|].
    rewrite map_map in hk'. apply in_map_iff in hk' as (c & e & hc). exists (xk_name c). split; [|exact e].
    right. apply in_app_iff. left. now apply in_map. }
  destruct hn' as (n' & hin' & e).
  pose proof Hcnames as hcn. rewrite all_names_flat in hcn.
  pose proof (flat_map_nodup_same LeanNormProps.names_of (fun n => name_key (canon_name n)) ds d' d n' n
    hcn hd' hd
    hin' hn e) as <-.
  exact (hk hk').
Qed.

Lemma const_not_head c : In (XDConst c) ds -> KernameSet.mem (name_key (canon_name (xc_name c))) H = false.
Proof. intros hc. apply (not_head (XDConst c)); [exact hc|now left|intros []]. Qed.

Lemma qconst_not_head q : In (XDQuot q) ds -> KernameSet.mem (name_key (canon_name (xq_name q))) H = false.
Proof. intros hq. apply (not_head (XDQuot q)); [exact hq|now left|intros []]. Qed.

Lemma rec_not_head i r : rec_in ds i r -> KernameSet.mem (name_key (canon_name (xrec_name r))) H = false.
Proof.
  intros [hi hr]. apply (not_head (XDInd i)); [exact hi|right; apply in_app_iff; right; now apply in_map|].
  intros hk.
  pose proof Hcnames as hcn. rewrite all_names_flat in hcn.
  pose proof (LeanNormProps.NoDup_flat_map_in (fun n => name_key (canon_name n)) LeanNormProps.names_of ds _ hcn hi) as hnd.
  cbn [LeanNormProps.names_of] in hnd. change (xi_name i :: (map xk_name (xi_ctors i) ++ map xrec_name (xi_recs i))%list)
    with ((xi_name i :: map xk_name (xi_ctors i)) ++ map xrec_name (xi_recs i))%list in hnd.
  rewrite map_app in hnd. apply LeanNormProps.NoDup_app_inv in hnd as (_ & _ & hdis).
  apply (hdis (name_key (canon_name (xrec_name r)))); [exact hk|].
  rewrite map_map. now apply (in_map (fun x => name_key (canon_name (xrec_name x)))).
Qed.

Lemma ind_head i : In (XDInd i) ds -> KernameSet.mem (name_key (canon_name (xi_name i))) H = true.
Proof. intros hi. apply heads_of_mem, in_flat_map. exists (XDInd i). split; [exact hi|now left]. Qed.

Lemma ctor_head i c : In (XDInd i) ds -> In c (xi_ctors i) -> KernameSet.mem (name_key (canon_name (xk_name c))) H = true.
Proof.
  intros hi hc. apply heads_of_mem, in_flat_map. exists (XDInd i). split; [exact hi|]. right.
  apply in_map_iff. exists (xk_name c). split; [reflexivity|]. now apply in_map.
Qed.

(** The heads of the normal forms of both sides agree. *)
Lemma head_agree h x : qplainb h = true -> isApp h = false -> refs_ok h ->
  lean_of_term G be h = Some x -> is_head h = is_head_x H x.
Proof.
  intros hp ha hr hx. destruct h; cbn [qplainb] in hp; try discriminate hp; cbn [is_head].
  - cbn in hx. now injection hx as <-.
  - cbn in hx. unfold option_map in hx. destruct lean_of_sort; [|discriminate]. now injection hx as <-.
  - cbn [lean_of_term] in hx. destruct lean_of_term; [|discriminate]. destruct lean_of_term; [|discriminate].
    now injection hx as <-.
  - cbn [lean_of_term] in hx. destruct lean_of_term; [|discriminate]. destruct lean_of_term; [|discriminate].
    now injection hx as <-.
  - cbn [lean_of_term] in hx. destruct lean_of_term; [|discriminate]. destruct lean_of_term; [|discriminate].
    destruct lean_of_term; [|discriminate]. now injection hx as <-.
  - discriminate ha.
  - destruct hr as [(c0 & m0 & hc0 & ->)|[(i0 & r0 & m0 & hr0 & ->)|(q & m0 & hq & ->)]];
      cbn [lean_of_term] in hx;
        [rewrite decode_kn_kn in hx|rewrite decode_kn_rec in hx|rewrite decode_kn_kn in hx];
      (destruct reference_of; [|discriminate]); injection hx as <-; cbn [is_head_x];
      [now rewrite const_not_head|now rewrite (rec_not_head i0 r0 hr0)|now rewrite (qconst_not_head q hq)].
  - destruct hr as (i' & m0 & hi & ->); cbn [lean_of_term LeanQuotient.ind] in hx;
      unfold decl_name_of in hx; rewrite decode_kn_kn in hx;
      (destruct reference_of; [|discriminate]); injection hx as <-; cbn [is_head_x].
    now rewrite ind_head.
  - destruct hr as (i' & m0 & c0 & hi & -> & hpr & hc0).
    cbn [lean_of_term LeanQuotient.ind] in hx. rewrite (HGk i' _ _ c0 hi hpr hc0) in hx.
    destruct reference_of; [|discriminate]. injection hx as <-. cbn [is_head_x].
    rewrite (ctor_head i' c0 hi); [reflexivity|now apply nth_error_In in hc0].
  - (* tCase: a projection *)
    cbn [lean_of_term] in hx. repeat match type of hx with context [match ?m with _ => _ end] =>
      destruct m; try discriminate hx end. injection hx as <-. reflexivity.
  - (* tProj *)
    cbn [lean_of_term] in hx. repeat match type of hx with context [match ?m with _ => _ end] =>
      destruct m; try discriminate hx end. injection hx as <-. reflexivity.
Qed.

Lemma omap_Forall2' {A B} (f : A -> option B) l l' : omap f l = Some l' -> Forall2 (fun x y => f x = Some y) l l'.
Proof. apply omap_Forall2. Qed.

Lemma refs_plain_body T : qplainb T = true -> refs_ok T ->
  qplainb (snd (peel_binders T)) = true /\ refs_ok (snd (peel_binders T)).
Proof.
  induction T; cbn [peel_binders]; try (intros; split; assumption).
  - cbn [qplainb refs_ok]. intros hp [_ hr]. apply andb_prop in hp as [_ hp].
    specialize (IHT2 hp hr). destruct (peel_binders T2) as [D body]. cbn in IHT2 |- *. exact IHT2.
  - cbn [qplainb refs_ok]. intros hp (_ & _ & hr). apply andb_prop in hp as [_ hp].
    specialize (IHT3 hp hr). destruct (peel_binders T3) as [D body]. cbn in IHT3 |- *. exact IHT3.
Qed.

(** The contraction of an eta-expanded head reads as the contraction of
    its reading. *)
Lemma eta_read T X : qplainb T = true -> refs_ok T -> lean_of_term G be T = Some X ->
  (exists na A B, T = tLambda na A B) \/ (exists na v A B, T = tLetIn na v A B) ->
  lean_of_term G be (contract_node T) = Some (eta_x H X).
Proof.
  intros hp hr hx hbind. pose proof (peel_read G be T hp X hx) as hpeel.
  pose proof (refs_plain_body T hp hr) as [hpb hrb].
  unfold contract_node, eta_head, eta_x.
  destruct (peel_binders T) as [D body] eqn:hpe. destruct (peel_x X) as [d bx] eqn:hpx.
  destruct hpeel as [-> hbody]. cbn [snd] in hpb, hrb.
  assert (hD : D <> []).
  { intros ->. destruct hbind as [(na & A & B & ->)|(na & v & A & B & ->)]; cbn [peel_binders] in hpe;
      destruct (peel_binders _) as [D' b']; injection hpe as e _; apply app_eq_nil in e as [_ e]; discriminate e. }
  destruct D as [|d0 D]; [congruence|]. cbn [map].
  rewrite ext_list_x. cbn [map] in *. set (ns := ext_x_rec [] 0 (flag_of d0 :: map flag_of D)).
  destruct (isApp body) eqn:hab.
  - destruct body as [| | | | | | | |h args| | | | | | | | | | |]; try discriminate hab.
    cbn [qplainb] in hpb. rewrite !andb_true_iff in hpb. destruct hpb as [[[hh1 hh2] hhp] hargs].
    apply negb_true_iff in hh1. apply refs_ok_app in hrb as [hrh hrargs].
    cbn [lean_of_term] in hbody. destruct (lean_of_term G be h) as [h'|] eqn:hh; [|discriminate].
    destruct (omap (lean_of_term G be) args) as [args'|] eqn:ha; [|discriminate]. injection hbody as <-.
    rewrite (deapp_x_fold args' h' [] (read_not_app G be h h' hh1 hh)), app_nil_r.
    rewrite (head_agree h h' hhp hh1 hrh hh).
    rewrite (rels_bvars G be args args' ns); [|apply Forall_forall, forallb_forall; exact hargs|now apply omap_Forall2].
    destruct (is_head_x H h' && bvars_eqb args' ns); [exact hh|exact hx].
  - pose proof (read_not_app G be body bx hab hbody) as hna.
    assert (hd : deapp_x bx [] = (bx, [])) by (destruct bx; try discriminate hna; reflexivity).
    rewrite hd. rewrite <- (head_agree body bx hpb hab hrb hbody).
    replace (bvars_eqb [] ns) with (is_nil (map (fun n => tRel (N.to_nat n)) ns)) by (destruct ns; reflexivity).
    destruct body; try discriminate hab;
      (destruct (is_head _ && is_nil _); [exact hbody|exact hx]).
Qed.

Lemma eta_head_ok T h : qplainb T = true -> refs_ok T -> eta_head T = Some h ->
  qplainb h = true /\ refs_ok h /\ isApp h = false.
Proof.
  intros hp hr. pose proof (refs_plain_body T hp hr) as [hpb hrb]. unfold eta_head.
  destruct (peel_binders T) as [D body]. cbn [snd] in hpb, hrb. destruct D; [discriminate|].
  destruct body; try (destruct (is_head _ && _) eqn:e; [|discriminate]; intros [= <-];
    apply andb_prop in e as [e _]; discriminate e).
  all: try (destruct (is_head _ && _) eqn:e; [|discriminate]; intros [= <-]; now split).
  destruct (is_head _ && _) eqn:e; [|discriminate]. intros [= <-].
  cbn [qplainb] in hpb. rewrite !andb_true_iff in hpb. destruct hpb as [[[h1 _] h3] _].
  apply refs_ok_app in hrb as [hrh _]. split; [exact h3|]. split; [exact hrh|now apply negb_true_iff].
Qed.

Lemma contract_ok t : qplainb t = true -> refs_ok t ->
  qplainb (contract_heads t) = true /\ refs_ok (contract_heads t) /\ isApp (contract_heads t) = isApp t.
Proof.
  intros hp. revert t hp. apply (qplain_ind (fun t => refs_ok t ->
    qplainb (contract_heads t) = true /\ refs_ok (contract_heads t) /\ isApp (contract_heads t) = isApp t));
    try (intros; cbn; repeat split; assumption).
  - intros f xs hf hxs hpf hpxs ihf ihxs hr. apply refs_ok_app in hr as [hrf hrxs].
    destruct (ihf hrf) as (h1 & h2 & h3). cbn [contract_heads].
    assert (hxs' : Forall (fun x => qplainb (contract_heads x) = true /\ refs_ok (contract_heads x)) xs).
    { clear -ihxs hrxs hpxs. induction ihxs as [|x l hx _ ih]; [constructor|].
      inversion hrxs as [|? ? hrx hrl]; inversion hpxs as [|? ? hpx hpl]; subst.
      destruct (hx hrx) as (a & b & _). constructor; [now split|now apply ih]. }
    rewrite app_not_app; [|rewrite h3; exact hf|now destruct xs].
    split; [|split; [|reflexivity]].
    + rewrite qplainb_tApp; [|rewrite h3; exact hf|now destruct xs]. rewrite h1. cbn.
      apply forallb_forall. intros y hy. apply in_map_iff in hy as (x & <- & hx).
      eapply Forall_forall in hxs'; [|exact hx]. exact (proj1 hxs').
    + apply refs_ok_app. split; [exact h2|]. apply Forall_map. eapply Forall_impl; [exact hxs'|]. now intros x [_ h].
  - intros na a b hpa hpb iha ihb hr. destruct hr as [hra hrb]. destruct (iha hra) as (a1 & a2 & _).
    destruct (ihb hrb) as (b1 & b2 & _). cbn. rewrite a1, b1. repeat split; assumption.
  - intros na a b hpa hpb iha ihb hr. destruct hr as [hra hrb]. destruct (iha hra) as (a1 & a2 & _).
    destruct (ihb hrb) as (b1 & b2 & _). cbn [contract_heads]. unfold contract_node.
    destruct (eta_head (tLambda na (contract_heads a) (contract_heads b))) as [h|] eqn:e.
    + apply eta_head_ok in e as (e1 & e2 & e3); [|cbn; now rewrite a1, b1|now split]. now repeat split.
    + cbn. rewrite a1, b1. repeat split; assumption.
  - intros na v a b hpv hpa hpb ihv iha ihb hr. destruct hr as (hrv & hra & hrb).
    destruct (ihv hrv) as (v1 & v2 & _). destruct (iha hra) as (a1 & a2 & _). destruct (ihb hrb) as (b1 & b2 & _).
    cbn [contract_heads]. unfold contract_node.
    destruct (eta_head (tLetIn na (contract_heads v) (contract_heads a) (contract_heads b))) as [h|] eqn:e.
    + apply eta_head_ok in e as (e1 & e2 & e3); [|cbn; now rewrite v1, a1, b1|now repeat split]. now repeat split.
    + cbn. rewrite v1, a1, b1. repeat split; assumption.
  - intros p c _ ihc hr. destruct (ihc hr) as (c1 & c2 & _). cbn [contract_heads qplainb refs_ok isApp].
    now repeat split.
  - intros ci p c bctx r _ ihc hr. destruct (ihc hr) as (c1 & c2 & _).
    cbn [contract_heads qplainb refs_ok isApp map bbody rel_body]. rewrite c1. now repeat split.
Qed.

(** The normal form commutes with the reading. *)
Theorem read_contract t x : qplainb t = true -> refs_ok t -> lean_of_term G be t = Some x ->
  lean_of_term G be (contract_heads t) = Some (contract_x H x).
Proof.
  intros hp. revert t hp x.
  apply (qplain_ind (fun t => forall x, refs_ok t -> lean_of_term G be t = Some x ->
    lean_of_term G be (contract_heads t) = Some (contract_x H x))).
  - intros n x _ h. cbn in h |- *. injection h as <-. reflexivity.
  - intros srt x _ h. cbn in h |- *. unfold option_map in h |- *. destruct lean_of_sort; [|discriminate].
    injection h as <-. reflexivity.
  - intros k u x _ h. cbn [contract_heads]. rewrite h. f_equal.
    cbn [lean_of_term] in h. repeat match type of h with context [match ?m with _ => _ end] => destruct m;
      try discriminate h end.
    injection h as <-. reflexivity.
  - intros i u x _ h. cbn [contract_heads]. rewrite h. f_equal.
    destruct i as [k [|]]; cbn [lean_of_term] in h; [|discriminate].
    repeat match type of h with context [match ?m with _ => _ end] => destruct m; try discriminate h end.
    injection h as <-. reflexivity.
  - intros i j u x _ h. cbn [contract_heads]. rewrite h. f_equal.
    destruct i as [k [|]]; cbn [lean_of_term] in h; [|discriminate].
    repeat match type of h with context [match ?m with _ => _ end] => destruct m; try discriminate h end.
    injection h as <-. reflexivity.
  - intros f xs hf hxs hpf hpxs ihf ihxs x hr h. apply refs_ok_app in hr as [hrf hrxs].
    cbn [lean_of_term] in h. destruct (lean_of_term G be f) as [f'|] eqn:hf'; [|discriminate].
    destruct (omap (lean_of_term G be) xs) as [xs'|] eqn:hxs'; [|discriminate]. injection h as <-.
    cbn [contract_heads]. rewrite read_mkApps, (ihf f' hrf eq_refl).
    replace (omap (lean_of_term G be) (map contract_heads xs)) with (Some (map (contract_x H) xs')).
    + now rewrite contract_x_fold.
    + symmetry. apply omap_Forall2 in hxs'. clear -ihxs hrxs hxs'.
      induction hxs' as [|x x' l l' e _ ih]; [reflexivity|].
      inversion ihxs as [|? ? ihx ihl]; inversion hrxs as [|? ? hrx hrl]; subst.
      cbn. rewrite (ihx x' hrx e), ih; [reflexivity|assumption|assumption].
  - intros na a b _ _ iha ihb x [hra hrb] h. cbn [lean_of_term] in h.
    destruct (lean_of_term G be a) as [a'|] eqn:ha; [|discriminate].
    destruct (lean_of_term G be b) as [b'|] eqn:hb; [|discriminate]. injection h as <-.
    cbn [contract_heads lean_of_term option_map]. rewrite (iha a' hra eq_refl), (ihb b' hrb eq_refl). reflexivity.
  - intros na a b hpa hpb iha ihb x [hra hrb] h. cbn [lean_of_term] in h.
    destruct (lean_of_term G be a) as [a'|] eqn:ha; [|discriminate].
    destruct (lean_of_term G be b) as [b'|] eqn:hb; [|discriminate]. injection h as <-.
    cbn [contract_heads contract_x]. destruct (contract_ok a hpa hra) as (a1 & a2 & _).
    destruct (contract_ok b hpb hrb) as (b1 & b2 & _).
    apply eta_read; [cbn; now rewrite a1, b1|now split| |left; now do 3 eexists].
    cbn [lean_of_term option_map]. rewrite (iha a' hra eq_refl), (ihb b' hrb eq_refl). reflexivity.
  - intros na v a b hpv hpa hpb ihv iha ihb x (hrv & hra & hrb) h. cbn [lean_of_term] in h.
    destruct (lean_of_term G be v) as [v'|] eqn:hv; [|discriminate].
    destruct (lean_of_term G be a) as [a'|] eqn:ha; [|discriminate].
    destruct (lean_of_term G be b) as [b'|] eqn:hb; [|discriminate]. injection h as <-.
    cbn [contract_heads contract_x]. destruct (contract_ok v hpv hrv) as (v1 & v2 & _).
    destruct (contract_ok a hpa hra) as (a1 & a2 & _). destruct (contract_ok b hpb hrb) as (b1 & b2 & _).
    apply eta_read; [cbn; now rewrite v1, a1, b1|now repeat split| |right; now do 4 eexists].
    cbn [lean_of_term option_map]. rewrite (ihv v' hrv eq_refl), (iha a' hra eq_refl), (ihb b' hrb eq_refl). reflexivity.
  - intros [[k [|ii]] np j] c _ ihc x hr h; cbn [lean_of_term] in h; [|discriminate h].
    destruct (is_quot_kn k) eqn:hq; [discriminate h|].
    destruct (decl_name_of k) as [n|] eqn:hn; [|discriminate h].
    destruct (lean_of_term G be c) as [c'|] eqn:hc; [|discriminate h]. injection h as <-.
    cbn [contract_heads lean_of_term contract_x]. rewrite hq, hn, (ihc c' hr eq_refl). reflexivity.
  - intros [[k [|ii]] np rl] p c bctx r _ ihc x hr h; cbn [lean_of_term] in h; [|discriminate h].
    destruct (negb (is_quot_kn k) && Nat.ltb r (List.length bctx)) eqn:hq; [|discriminate h].
    destruct (decl_name_of k) as [n|] eqn:hn; [|discriminate h].
    destruct (lean_of_term G be c) as [c'|] eqn:hc; [|discriminate h]. injection h as <-.
    cbn [contract_heads map bbody bcontext lean_of_term contract_x]. rewrite hq, hn, (ihc c' hr eq_refl).
    reflexivity.
Qed.

Lemma refs_erase t : plainb t = true -> refs_ok (erase_relevance t) <-> refs_ok t.
Proof.
  revert t. apply (plain_ind (fun t => refs_ok (erase_relevance t) <-> refs_ok t)); try (intros; reflexivity).
  - intros f xs hf hxs _ _ ihf ihxs. cbn [erase_relevance]. rewrite !refs_ok_app, ihf.
    split; intros [h1 h2]; split; try exact h1.
    + clear -ihxs h2. induction ihxs as [|x l hx _ ih]; [constructor|]. inversion h2; subst.
      constructor; [now apply hx|now apply ih].
    + clear -ihxs h2. induction ihxs as [|x l hx _ ih]; [constructor|]. inversion h2; subst.
      cbn [map]. constructor; [now apply hx|now apply ih].
  - intros na a b _ _ iha ihb. cbn [erase_relevance refs_ok]. now rewrite iha, ihb.
  - intros na a b _ _ iha ihb. cbn [erase_relevance refs_ok]. now rewrite iha, ihb.
  - intros na v a b _ _ _ ihv iha ihb. cbn [erase_relevance refs_ok]. now rewrite ihv, iha, ihb.
Qed.

Lemma refs_app f x : refs_ok f -> refs_ok x -> refs_ok (app f [x]).
Proof.
  intros hf hx. unfold app. destruct f; cbn [mkApps]; try (apply refs_ok_app; split; [exact hf|now constructor]).
  apply refs_ok_app in hf as [h1 h2]. apply refs_ok_app. split; [exact h1|]. apply Forall_forall. intros y hy.
  apply in_app_iff in hy as [hy|[<-|[]]]; [exact (proj1 (Forall_forall _ _) h2 y hy)|exact hx].
Qed.

Lemma tr_refs env e t : core_e e -> tr (symbol_table ds) env e = IOk t -> Forall Pres (term_refs t) -> refs_ok t.
Proof.
  assert (href : forall n ss t, tref (symbol_table ds) n ss = IOk t -> Forall Pres (term_refs t) -> refs_ok t).
  { intros n ss t'. unfold tref. destruct (symbol_of _ n) as [s| |] eqn:hs; cbn [ibind]; try discriminate.
    pose proof (symbol_kinds ds n s hs) as hk. destruct Nat.ltb; [discriminate|].
    destruct negb eqn:har; [discriminate|]. destruct instance_of; cbn [ibind]; try discriminate.
    intros [= <-] hp.
    destruct s as [c|i|i j|i r|q]; cbn [ref_term refs_ok ref_atom].
    - destruct hk as [hin <-]. left. now exists c, (sort_mask ss).
    - destruct hk as [hin <-]. now exists i, (sort_mask ss).
    - destruct hk as (hin & c & hc & _). inversion hp; subst. now exists i, (sort_mask ss), c.
    - destruct hk as [hr <-]. right; left. now exists i, r, (sort_mask ss).
    - destruct hk as [hin <-]. right; right. now exists q, (sort_mask ss). }
  induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s] in t |- *;
    cbn [tr core_e]; intros hc.
  - now intros [= <-].
  - destruct level; cbn; try discriminate. now intros [= <-].
  - destruct imap as [ss| |] eqn:hss; cbn [ibind]; try discriminate. apply href.
  - destruct hc as [hcf hca]. destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ f) as [tf| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    apply Forall_refs_app1 in hp as [hpf hpa]. apply refs_app; [now apply ihf|now apply iha].
  - destruct hc as [hca hcb]. destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpa hpb]. split; [now apply iha|now apply ihb].
  - destruct hc as [hca hcb]. destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpa hpb]. split; [now apply iha|now apply ihb].
  - destruct hc as (hca & hcv & hcb). destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ v) as [tv| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpv hp]. apply Forall_app_inv in hp as [hpa hpb].
    split; [now apply ihv|split; [now apply iha|now apply ihb]].
  - destruct hc.
  - destruct parse_decimal; [|discriminate]. destruct (_ <? _)%N; [discriminate|].
    destruct (tref _ _ []) as [tz| |] eqn:hz; cbn [ibind]; try discriminate.
    destruct (tref _ (nat_name ++ [NStr "succ"])%list []) as [tsu| |] eqn:hsu; cbn [ibind]; try discriminate.
    intros [= <-] hp. destruct (N.to_nat _) as [|k'].
    + exact (href _ _ _ hz hp).
    + destruct (Forall_refs_nat_iter _ _ _ _ hp) as [hps hpz].
      apply href in hz; [|exact hpz]. apply href in hsu; [|exact hps]. clear -hz hsu.
      induction (S k'); cbn [Nat.iter]; [exact hz|]. now apply refs_app.
  - discriminate.
Qed.

Lemma sc_refs t : qplainb t = true -> refs_ok t -> refs_ok (strip_casts (erase_pinvert t)).
Proof.
  revert t. apply (qplain_ind (fun t => refs_ok t -> refs_ok (strip_casts (erase_pinvert t))));
    try (intros; cbn; assumption).
  - intros f xs hf hxs hpf _ ihf ihxs hr. apply refs_ok_app in hr as [hrf hrxs].
    destruct (sc_qplain _ hpf) as (_ & h2 & _). cbn [erase_pinvert strip_casts].
    rewrite map_map, app_not_app; [|now rewrite h2|now destruct xs]. apply refs_ok_app.
    split; [exact (ihf hrf)|].
    apply Forall_map. clear -ihxs hrxs. induction ihxs as [|x l hx _ ih]; [constructor|].
    inversion hrxs; subst.
    constructor; [exact (hx H1)|exact (ih H2)].
  - intros na a b _ _ iha ihb [hra hrb]. split; [exact (iha hra)|exact (ihb hrb)].
  - intros na a b _ _ iha ihb [hra hrb]. split; [exact (iha hra)|exact (ihb hrb)].
  - intros na v a b _ _ _ ihv iha ihb (hrv & hra & hrb).
    split; [exact (ihv hrv)|split; [exact (iha hra)|exact (ihb hrb)]].
  - intros p c _ ihc hr. exact (ihc hr).
  - intros ci p c bctx r _ ihc hr. exact (ihc hr).
Qed.

(** The references of an annotation of what [tr] writes. *)
Lemma ann_refs_ok env e t T : tr (symbol_table ds) env e = IOk t -> ann t T -> Forall Pres (term_refs T) ->
  refs_ok T.
Proof.
  assert (hcore : forall e t T, core_e e -> tr (symbol_table ds) env e = IOk t -> ann t T ->
    Forall Pres (term_refs T) ->
    refs_ok T).
  { intros e0 t0 T0 hc ht ha hp. pose proof (tr_plainb ds _ _ _ hc ht) as hpt.
    destruct (ann_plain_inv _ _ hpt ha) as [hpT he]. apply (refs_erase _ hpT). rewrite he.
    apply (refs_erase _ hpt). apply (tr_refs env e0 t0 hc ht). now rewrite <- (ann_refs _ _ ha). }
  induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s]
    in t, T |- *; intros ht ha hp; try (refine (hcore _ _ _ _ ht ha hp); exact I); cbn [tr] in ht.
  - destruct (tr _ _ a) as [ta| |] eqn:hta; cbn [ibind] in ht; try discriminate.
    destruct (tr _ _ f) as [tf| |] eqn:htf; cbn [ibind] in ht; try discriminate. injection ht as <-.
    destruct (ann_app1_inv _ _ _ (tr_pplain ds _ _ _ htf) ha) as (Tf & Ta & haf & haa & ->).
    apply Forall_refs_app1 in hp as [hpf hpa]. apply refs_app; [exact (ihf _ _ eq_refl haf hpf)|].
    exact (iha _ _ eq_refl haa hpa).
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind] in ht; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind] in ht; try discriminate. injection ht as <-.
    destruct (ann_lam_inv _ _ _ _ ha) as (na' & A & B & -> & e & haa & hab).
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpa hpb].
    split; [exact (iha _ _ eq_refl haa hpa)|exact (ihb _ _ eq_refl hab hpb)].
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind] in ht; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind] in ht; try discriminate. injection ht as <-.
    destruct (ann_prod_inv _ _ _ _ ha) as (na' & A & B & -> & e & haa & hab).
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpa hpb].
    split; [exact (iha _ _ eq_refl haa hpa)|exact (ihb _ _ eq_refl hab hpb)].
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind] in ht; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind] in ht; try discriminate.
    destruct (tr _ _ v) as [tv| |]; cbn [ibind] in ht; try discriminate. injection ht as <-.
    destruct (ann_let_inv _ _ _ _ _ ha) as (na' & V & A & B & -> & e & hav & haa & hab).
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpv hp]. apply Forall_app_inv in hp as [hpa hpb].
    split; [exact (ihv _ _ eq_refl hav hpv)|split;
      [exact (iha _ _ eq_refl haa hpa)|exact (ihb _ _ eq_refl hab hpb)]].
  - destruct (tr _ _ c) as [tc| |]; cbn [ibind] in ht; try discriminate. injection ht as <-.
    destruct (ann_proj_inv _ _ _ ha) as (n & k & c' & _ & hc & hP).
    rewrite (proj_form_refs _ _ _ _ hP) in hp. pose proof (ihc _ _ eq_refl hc hp) as h.
    destruct hP; exact h.
Qed.

End Contract.

(** ** Constructor types: closed terms *)

Fixpoint pclosed (d : nat) (t : term) : bool :=
  match t with
  | tRel i => Nat.ltb i d
  | tProd _ a b | tLambda _ a b => pclosed d a && pclosed (S d) b
  | tLetIn _ v a b => pclosed d v && pclosed d a && pclosed (S d) b
  | tApp f xs => pclosed d f && forallb (pclosed d) xs
  | _ => true
  end.

Fixpoint xclosed (d : N) (e : xexpr) : bool :=
  match e with
  | XBVar n => (n <? d)%N
  | XApp f a => xclosed d f && xclosed d a
  | XLam _ a b | XPi _ a b => xclosed d a && xclosed (N.succ d) b
  | XLet _ a v b => xclosed d a && xclosed d v && xclosed (N.succ d) b
  | XProj _ _ s => xclosed d s
  | _ => true
  end.

Lemma pclosed_app d f x : pclosed d f = true -> pclosed d x = true -> pclosed d (app f [x]) = true.
Proof.
  intros hf hx. unfold app. destruct f; cbn [mkApps pclosed forallb] in hf |- *; rewrite ?hf, ?hx; try reflexivity.
  all: apply andb_prop in hf as [h1 h2]; rewrite h1, forallb_app, h2; cbn; now rewrite hx.
Qed.

Lemma tr_shape syms env e t d :
  tr syms env e = IOk t -> xclosed (N.of_nat d) e = true -> pclosed d t = true.
Proof.
  assert (href : forall n ss t, tref syms n ss = IOk t -> forall d, pclosed d t = true).
  { intros n ss t'. unfold tref. destruct (symbol_of syms n) as [s| |]; cbn [ibind]; try discriminate.
    destruct Nat.ltb; [discriminate|]. destruct negb; [discriminate|].
    destruct instance_of; cbn [ibind]; try discriminate. intros [= <-] d0.
    destruct s; reflexivity. }
  induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s] in t, d |- *;
    cbn [tr xclosed].
  - intros [= <-] h. cbn. apply N.ltb_lt in h. apply Nat.ltb_lt. lia.
  - destruct level; cbn; try discriminate. now intros [= <-].
  - destruct imap; cbn [ibind]; try discriminate. intros h _. exact (href _ _ _ h d).
  - destruct (tr _ _ a) as [ta| |] eqn:ha; cbn [ibind]; try discriminate.
    destruct (tr _ _ f) as [tf| |] eqn:hf; cbn [ibind]; try discriminate. intros [= <-] h.
    apply andb_prop in h as [h1 h2].
    apply pclosed_app; [exact (ihf tf d eq_refl h1)|exact (iha ta d eq_refl h2)].
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-] h.
    apply andb_prop in h as [h1 h2]. cbn [pclosed].
    rewrite (iha ta d eq_refl h1), (ihb tb (S d) eq_refl); [reflexivity|]. now rewrite Nat2N.inj_succ.
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-] h.
    apply andb_prop in h as [h1 h2]. cbn [pclosed].
    rewrite (iha ta d eq_refl h1), (ihb tb (S d) eq_refl); [reflexivity|]. now rewrite Nat2N.inj_succ.
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ v) as [tv| |]; cbn [ibind]; try discriminate. intros [= <-] h.
    rewrite !andb_true_iff in h. destruct h as [[h1 h2] h3]. cbn [pclosed].
    rewrite (iha ta d eq_refl h1), (ihv tv d eq_refl h2), (ihb tb (S d) eq_refl); [reflexivity|].
    now rewrite Nat2N.inj_succ.
  - destruct (tr _ _ c) as [tc| |]; cbn [ibind]; try discriminate. intros [= <-] h. cbn.
    now rewrite (ihc tc d eq_refl h).
  - destruct parse_decimal; [|discriminate]. destruct (_ <? _)%N; [discriminate|].
    destruct (tref _ _ []) as [tz| |] eqn:hz; cbn [ibind]; try discriminate.
    destruct (tref _ (nat_name ++ [NStr "succ"])%list []) as [tsu| |] eqn:hsu; cbn [ibind]; try discriminate.
    intros [= <-] _. pose proof (href _ _ _ hz d) as hz1. pose proof (href _ _ _ hsu d) as hs1.
    induction (N.to_nat _); cbn [Nat.iter]; [exact hz1|]. now apply pclosed_app.
  - discriminate.
Qed.

Lemma shape_erase t d : plainb t = true -> pclosed d (erase_relevance t) = pclosed d t.
Proof.
  intros hp. revert t hp d.
  apply (plain_ind (fun t => forall d, pclosed d (erase_relevance t) = pclosed d t));
    try (intros; reflexivity).
  - intros f xs _ _ _ _ ihf ihxs d. cbn [erase_relevance pclosed]. rewrite (ihf d). f_equal.
    clear -ihxs. induction ihxs as [|x l hx _ ih]; cbn; [reflexivity|]. now rewrite (hx d), ih.
  - intros na a b _ _ iha ihb d. cbn. now rewrite (iha d), (ihb (S d)).
  - intros na a b _ _ iha ihb d. cbn. now rewrite (iha d), (ihb (S d)).
  - intros na v a b _ _ _ ihv iha ihb d. cbn. now rewrite (ihv d), (iha d), (ihb (S d)).
Qed.

(** ** The names of the normal form *)

Lemma canon_names_perm H m d y : canon_decl_at H m d = Some y ->
  Permutation (LeanNormProps.names_of y) (map canon_name (LeanNormProps.names_of d)).
Proof.
  destruct d as [c|i|q]; cbn [canon_decl_at].
  - destruct cenv_at; [|discriminate]. destruct canon_term; [|discriminate].
    destruct (match xc_body c with Some b => _ | None => _ end); [|discriminate]. intros [= <-]. reflexivity.
  - destruct cenv_at as [ce|]; [|discriminate]. destruct canon_term as [ty|]; [|discriminate].
    destruct pi_names as [ps|]; [|discriminate].
    destruct (omap (canon_ctor H ce ps) (xi_ctors i)) as [cs|] eqn:hc; [|discriminate].
    destruct (omap (canon_rec_at H _ m) (xi_recs i)) as [rs|] eqn:hr; [|discriminate]. intros [= <-].
    cbn [LeanNormProps.names_of xi_name xi_ctors xi_recs map]. constructor. rewrite map_app.
    apply Permutation_app.
    + apply omap_Forall2 in hc. clear -hc. induction hc as [|c c' l l' e _ ih]; [reflexivity|]. cbn.
      unfold canon_ctor in e. destruct canon_term; [|discriminate]. destruct rename_pis; [|discriminate].
      injection e as <-. cbn. now constructor.
    + rewrite (Permutation_map _ (sort_by_perm _ rs)). apply omap_Forall2 in hr. clear -hr.
      induction hr as [|r r' l l' e _ ih]; [reflexivity|]. cbn. unfold canon_rec_at in e.
      destruct cenv_at; [|discriminate]. destruct canon_term; [|discriminate]. destruct omap; [|discriminate].
      destruct order_rules; [|discriminate]. injection e as <-. cbn. now constructor.
  - destruct cenv_at; [|discriminate]. destruct canon_term; [|discriminate]. intros [= <-]. reflexivity.
Qed.

Lemma canon_x_cnames ds xs : canon_x ds = Some xs ->
  NoDup (map (fun n => name_key (canon_name n)) (all_names ds)).
Proof.
  intros h. destruct (canon_x_parts _ _ h) as (xs0 & ho & hu & _). apply names_unique_spec in hu.
  rewrite <- map_map. eapply Permutation_NoDup; [|exact hu]. apply Permutation_map.
  rewrite (LeanNormProps.all_names_flat xs0), (LeanNormProps.all_names_flat ds).
  apply omap_Forall2 in ho. clear -ho. induction ho as [|d y l l' e _ ih]; [reflexivity|].
  cbn [flat_map]. rewrite map_app. apply Permutation_app; [|exact ih].
  exact (canon_names_perm _ _ _ _ e).
Qed.
Lemma uctx_at ns m env uctx : universe_context ns m = IOk (env, uctx) ->
  exists cs, uctx = Polymorphic_ctx (map (fun n => nNamed (show_name n)) (unmasked_at ns m), cs) /\
    (forall c, UnivConstraintSet.In c cs <-> exists i, i < List.length (unmasked_at ns m) /\ c = type1_le i) /\
    env = fst (fst (ugen ns m 0 0)).
Proof.
  intros hu. pose proof (universe_context_spec _ _ _ _ hu) as h. pose proof (ugen_names ns m 0 0) as hn.
  destruct (ugen ns m 0 0) as [[e nm] k]. destruct hn as [-> ->]. destruct h as [-> (cs & -> & hcs)].
  exists cs. rewrite unmasked_at_from. split; [reflexivity|]. split; [|reflexivity].
  intros c. rewrite hcs. now rewrite Nat.add_0_l, length_map.
Qed.

Lemma uctx0 ns env uctx : universe_context ns 0 = IOk (env, uctx) ->
  exists cs, uctx = Polymorphic_ctx (map (fun n => nNamed (show_name n)) ns, cs) /\
    (forall c, UnivConstraintSet.In c cs <-> exists i, i < List.length ns /\ c = type1_le i) /\
    env = fst (fst (ugen ns 0 0 0)).
Proof. intros hu. destruct (uctx_at _ _ _ _ hu) as (cs & h1 & h2 & h3). rewrite unmasked_at_0 in h1, h2. now exists cs. Qed.

Lemma univs_ok_mask ns m cs : N.shiftr m (N.of_nat (List.length ns)) = 0%N ->
  (forall c, UnivConstraintSet.In c cs <-> exists i, i < List.length (unmasked_at ns m) /\ c = type1_le i) ->
  univs_ok (bea ns m) (canon_univdecl (Polymorphic_ctx (map (fun n => nNamed (show_name n)) (unmasked_at ns m), cs))) = true.
Proof.
  intros hm hcs. unfold univs_ok, univs_ok_at, canon_univdecl. cbn [be_mask be_names bea].
  rewrite length_map, hm. cbn [N.eqb andb]. rewrite unmasked_bea, !length_map, Nat.eqb_refl. cbn [andb].
  rewrite andb_true_iff. split.
  - clear. induction (unmasked_at ns m) as [|n l ih]; [reflexivity|]. cbn [map forallb2]. rewrite ih, andb_true_r.
    unfold canon_name. rewrite show_name_of_string. cbn. apply string_eqb_refl.
  - apply UnivConstraintSet.equal_spec. intros c. rewrite <- canon_cstrs_equal, hcs, expected_constraints_spec.
    reflexivity.
Qed.

Lemma univs_ok0 ns cs :
  (forall c, UnivConstraintSet.In c cs <-> exists i, i < List.length ns /\ c = type1_le i) ->
  univs_ok (bea ns 0) (canon_univdecl (Polymorphic_ctx (map (fun n => nNamed (show_name n)) ns, cs))) = true.
Proof.
  intros hcs. pose proof (univs_ok_mask ns 0 cs (N.shiftr_0_l _)) as h. rewrite unmasked_at_0 in h. now apply h.
Qed.

Lemma contract_node_not_prod T : (exists na A B, T = tLambda na A B) \/ (exists na v A B, T = tLetIn na v A B) ->
  fst (products (contract_node T)) = [].
Proof.
  intros hT. unfold contract_node, eta_head. destruct (peel_binders T) as [D body].
  destruct D; [destruct hT as [(? & ? & ? & ->)|(? & ? & ? & ? & ->)]; reflexivity|].
  destruct body; try (destruct hT as [(? & ? & ? & ->)|(? & ? & ? & ? & ->)]; reflexivity);
    try (destruct (is_head _ && _) eqn:e; [|destruct hT as [(? & ? & ? & ->)|(? & ? & ? & ? & ->)]; reflexivity];
         apply andb_prop in e as [e _]; destruct body; try discriminate e; reflexivity).
  all: destruct (is_head _ && _) eqn:e; [|destruct hT as [(? & ? & ? & ->)|(? & ? & ? & ? & ->)]; reflexivity];
    apply andb_prop in e as [e _]; try discriminate e; reflexivity.
Qed.

Lemma norm_products t : plainb t = true -> List.length (fst (products (norm_term t))) = List.length (fst (products t)).
Proof.
  unfold norm_term. intros hp. rewrite erase_pinvert_plain, strip_casts_plain by exact hp.
  revert t hp. apply (plain_ind (fun t => List.length (fst (products (contract_heads t))) = List.length (fst (products t))));
    try (intros; reflexivity).
  - intros f xs hf hxs _ _ _ _. cbn [contract_heads]. destruct xs as [|x xs]; [congruence|].
    destruct (contract_heads f); reflexivity.
  - intros na a b _ _ _ ihb. cbn [contract_heads products]. destruct (products (contract_heads b)), (products b).
    cbn in ihb |- *. now rewrite ihb.
  - intros na a b _ _ _ _. cbn [contract_heads]. rewrite contract_node_not_prod; [reflexivity|left; now do 3 eexists].
  - intros na v a b _ _ _ _ _ _. cbn [contract_heads]. rewrite contract_node_not_prod; [reflexivity|right; now do 4 eexists].
Qed.

Lemma quot_kn_false n m : is_quot_primitive_name n = false -> is_quot_kn (kn n m) = false.
Proof.
  intros h. unfold is_quot_kn. destruct (Kername.eqb (kn n m) (kn quot_name 0)) eqn:e1.
  - apply kername_eqb_eq, kn_inj in e1 as [-> _]. discriminate h.
  - destruct (Kername.eqb (kn n m) (kn quot_name 1)) eqn:e2; [|reflexivity].
    apply kername_eqb_eq, kn_inj in e2 as [-> _]. discriminate h.
Qed.

Lemma skipn_nth_cons {A} (l : list A) i c : nth_error l i = Some c -> skipn i l = c :: skipn (S i) l.
Proof.
  induction l as [|x l ih] in i |- *; [now destruct i|]. destruct i as [|i]; cbn; [now intros [= ->]|]. apply ih.
Qed.

Lemma lean_of_instance_from_own be i n :
  i + n <= List.length (unmasked be) ->
  lean_of_instance_from be 0 i n (map (fun j => Universe.of_level (Level.lvar j)) (seq i n)) =
  Some (map LvParam (firstn n (skipn i (unmasked be)))).
Proof.
  induction n as [|n ih] in i |- *; intros hl; [reflexivity|].
  cbn [seq map lean_of_instance_from]. rewrite N.bits_0.
  destruct (nth_error (unmasked be) i) as [c|] eqn:hc; [|apply nth_error_None in hc; lia].
  unfold lean_of_universe. change (LevelExprSet.elements (Universe.of_level (Level.lvar i))) with [(Level.lvar i, 0)].
  cbn [lean_of_exprs lean_of_expr]. rewrite hc. cbn [option_map succs].
  rewrite ih by lia. cbn. f_equal. rewrite (skipn_nth_cons _ _ _ hc). reflexivity.
Qed.

Lemma lean_of_instance_own ns :
  lean_of_instance (bea ns 0) 0 (List.length ns) (map (fun i => Universe.of_level (Level.lvar i)) (seq 0 (List.length ns))) =
  Some (map LvParam (map canon_name ns)).
Proof.
  unfold lean_of_instance. rewrite lean_of_instance_from_own; [|rewrite unmasked_bea, unmasked_at_0, length_map; lia].
  rewrite unmasked_bea, unmasked_at_0. cbn [skipn]. rewrite <- (length_map canon_name ns), firstn_all. reflexivity.
Qed.

Lemma Forall2_nth_l {A B} (R : A -> B -> Prop) l l' i x :
  Forall2 R l l' -> nth_error l i = Some x -> exists y, nth_error l' i = Some y /\ R x y.
Proof.
  intros h. induction h as [|a b l l' r _ ih] in i |- *; [now destruct i|].
  destruct i as [|i]; cbn; [intros [= <-]; now exists b|apply ih].
Qed.

(** ** Erasure and contraction of plain terms *)

Abbreviation er := erase_relevance.

Definition er_decl (d : Env.context_decl) : Env.context_decl :=
  {| decl_name := erase_aname (decl_name d); decl_body := option_map er (decl_body d); decl_type := er (decl_type d) |}.

Lemma peel_binders_erase t :
  peel_binders (er t) = (map er_decl (fst (peel_binders t)), er (snd (peel_binders t))).
Proof.
  induction t; cbn [erase_relevance peel_binders]; try reflexivity.
  - rewrite IHt2. destruct (peel_binders t2) as [D b]. cbn. now rewrite map_app.
  - rewrite IHt3. destruct (peel_binders t3) as [D b]. cbn. now rewrite map_app.
Qed.

Lemma ext_list_rec_erase acc p D : ext_list_rec acc p (map er_decl D) = ext_list_rec acc p D.
Proof.
  induction D as [|d D ih] in acc, p |- *; [reflexivity|]. cbn [map ext_list_rec er_decl decl_body].
  destruct (decl_body d); cbn [option_map]; apply ih.
Qed.

Lemma ext_list_erase D : ext_list (map er_decl D) = ext_list D.
Proof. apply ext_list_rec_erase. Qed.

Lemma rels_eqb_erase l l' : rels_eqb (map er l) l' = rels_eqb l l'.
Proof.
  induction l as [|x l ih] in l' |- *; destruct l' as [|y l']; try reflexivity; [now destruct x|].
  destruct x; cbn [map erase_relevance rels_eqb]; try (destruct y; reflexivity). destruct y; try reflexivity.
  now rewrite ih.
Qed.

Lemma is_head_erase t : is_head (er t) = is_head t.
Proof. now destruct t. Qed.

Lemma eta_head_erase t : eta_head (er t) = option_map er (eta_head t).
Proof.
  unfold eta_head. rewrite peel_binders_erase. destruct (peel_binders t) as [D body]. cbn [fst snd].
  destruct D as [|d D]; [reflexivity|]. cbn [map]. rewrite <- (ext_list_erase (d :: D)). cbn [map].
  destruct body; cbn [erase_relevance]; try (rewrite ?is_head_erase; destruct (is_head _ && _); reflexivity).
  rewrite is_head_erase, rels_eqb_erase. destruct (is_head body && _); reflexivity.
Qed.

Lemma contract_node_erase t : contract_node (er t) = er (contract_node t).
Proof. unfold contract_node. rewrite eta_head_erase. now destruct (eta_head t). Qed.

Lemma erase_mkApps f l : er (mkApps f l) = mkApps (er f) (map er l).
Proof.
  destruct l as [|x l]; [reflexivity|]. destruct f; try reflexivity. cbn [mkApps erase_relevance]. now rewrite map_app.
Qed.

(** On plain terms, the contraction of heads commutes with the erasure. *)
Lemma contract_erase t : plainb t = true -> er (contract_heads t) = contract_heads (er t).
Proof.
  revert t. apply plain_ind; try reflexivity.
  - intros f xs _ _ _ _ ihf ihxs. cbn [contract_heads erase_relevance]. rewrite erase_mkApps, ihf, !map_map. f_equal.
    apply map_ext_in. intros x hx. exact (proj1 (Forall_forall _ _) ihxs x hx).
  - intros na a b _ _ iha ihb. cbn [contract_heads erase_relevance]. now rewrite iha, ihb.
  - intros na a b _ _ iha ihb. cbn [contract_heads erase_relevance]. rewrite <- contract_node_erase.
    cbn [erase_relevance]. now rewrite iha, ihb.
  - intros na v a b _ _ _ ihv iha ihb. cbn [contract_heads erase_relevance]. rewrite <- contract_node_erase.
    cbn [erase_relevance]. now rewrite ihv, iha, ihb.
Qed.

Lemma plainb_erase t : plainb t = true -> plainb (er t) = true.
Proof.
  revert t. apply plain_ind; try reflexivity.
  - intros f xs hf hxs hpf hpxs ihf ihxs. cbn [erase_relevance].
    rewrite plainb_tApp; [|now rewrite isApp_erase|now destruct xs].
    rewrite ihf. cbn. rewrite forallb_map. apply forallb_forall. intros x hx. exact (proj1 (Forall_forall _ _) ihxs x hx).
  - intros na a b _ _ iha ihb. cbn. now rewrite iha, ihb.
  - intros na a b _ _ iha ihb. cbn. now rewrite iha, ihb.
  - intros na v a b _ _ _ ihv iha ihb. cbn. now rewrite ihv, iha, ihb.
Qed.

(** The normal form of plain terms equal up to relevance. *)
Lemma norm_erase_eq x z : plainb x = true -> plainb z = true -> er x = er z -> er (norm_term x) = er (norm_term z).
Proof.
  intros hx hz e. unfold norm_term. rewrite !erase_pinvert_plain, !strip_casts_plain by assumption.
  now rewrite !contract_erase, e by assumption.
Qed.

Lemma plainb_contract t : plainb t = true -> plainb (contract_heads t) = true /\ isApp (contract_heads t) = isApp t.
Proof.
  revert t. apply (plain_ind (fun t => plainb (contract_heads t) = true /\ isApp (contract_heads t) = isApp t));
    try (intros; split; reflexivity).
  - intros f xs hf hxs _ hpxs [f1 f2] ihxs. cbn [contract_heads].
    rewrite app_not_app; [|now rewrite f2|now destruct xs]. split; [|reflexivity].
    rewrite plainb_tApp; [|now rewrite f2|now destruct xs]. rewrite f1. cbn. rewrite forallb_map.
    apply forallb_forall. intros x hx. exact (proj1 (proj1 (Forall_forall _ _) ihxs x hx)).
  - intros na a b _ _ [a1 _] [b1 _]. cbn. now rewrite a1, b1.
  - intros na a b _ _ [a1 _] [b1 _]. cbn [contract_heads].
    destruct (contract_node_cases (tLambda na (contract_heads a) (contract_heads b))) as [e|e].
    + rewrite e. cbn. now rewrite a1, b1.
    + destruct (contract_node _); try discriminate e; split; reflexivity.
  - intros na v a b _ _ _ [v1 _] [a1 _] [b1 _]. cbn [contract_heads].
    destruct (contract_node_cases (tLetIn na (contract_heads v) (contract_heads a) (contract_heads b))) as [e|e].
    + rewrite e. cbn. now rewrite v1, a1, b1.
    + destruct (contract_node _); try discriminate e; split; reflexivity.
Qed.

(** ** Plain and exportable terms *)

Lemma plain_exportable t : plainb t = true -> exportable t = true.
Proof.
  revert t. apply plain_ind; try reflexivity.
  - intros f xs hf hxs _ _ ihf ihxs. rewrite exportable_tApp, hf, ihf. cbn. destruct xs; [congruence|].
    cbn [is_nil negb andb].
    exact (proj2 (forallb_Forall_iff exportable (_ :: xs)) ihxs).
  - intros na a b _ _ iha ihb. cbn. now rewrite iha, ihb.
  - intros na a b _ _ iha ihb. cbn. now rewrite iha, ihb.
  - intros na v a b _ _ _ ihv iha ihb. cbn. now rewrite ihv, iha, ihb.
Qed.

Lemma forallb_map_imp {A} (f : A -> A) (p : A -> bool) l :
  Forall (fun x => p x = true -> p (f x) = true) l -> forallb p l = true -> forallb p (map f l) = true.
Proof.
  intros h hl. rewrite forallb_map. apply forallb_Forall_iff. apply forallb_Forall_iff in hl.
  eapply Forall_impl; [exact (Forall_and h hl)|]. now intros x [h1 h2]; apply h1.
Qed.

Lemma exportable_erase t : exportable t = true -> exportable (er t) = true.
Proof.
  induction t using term_export_ind; cbn [exportable erase_relevance]; intros h; try discriminate; try reflexivity.
  - apply andb_prop in h as [h1 h2]. now rewrite IHt1, IHt2.
  - apply andb_prop in h as [h1 h2]. now rewrite IHt1, IHt2.
  - apply andb_prop in h as [h1 h2]. now rewrite IHt1, IHt2.
  - rewrite !andb_true_iff in h. destruct h as [[h1 h2] h3]. now rewrite IHt1, IHt2, IHt3.
  - rewrite !andb_true_iff in h. destruct h as [[[h1 h2] h3] h4]. rewrite isApp_erase, is_nil_map, h1, h2, IHt by exact h3.
    cbn. now apply forallb_map_imp.
  - rewrite !andb_true_iff in h. destruct h as [[[[h1 h2] h3] h4] h5]. cbn [pparams preturn pinvert].
    rewrite (forallb_map_imp _ _ _ H h1), IHt, IHt0 by assumption. cbn.
    destruct (pinvert p) as [l|]; cbn in H0, h3 |- *; [rewrite (forallb_map_imp _ _ _ H0 h3)|]; cbn;
      rewrite forallb_map; apply forallb_Forall_iff; apply forallb_Forall_iff in h5;
      eapply Forall_impl; (try exact (Forall_and H1 h5)); now intros x [hx hx']; apply hx.
  - exact (IHt h).
  - rewrite forallb_map. apply forallb_Forall_iff. apply forallb_Forall_iff in h.
    eapply Forall_impl; [exact (Forall_and H h)|]. intros x [[hx1 hx2] hx]. apply andb_prop in hx as [h1 h2]. cbn.
    now rewrite hx1, hx2.
  - rewrite forallb_map. apply forallb_Forall_iff. apply forallb_Forall_iff in h.
    eapply Forall_impl; [exact (Forall_and H h)|]. intros x [[hx1 hx2] hx]. apply andb_prop in hx as [h1 h2]. cbn.
    now rewrite hx1, hx2.
Qed.

Lemma same_term_refl x : exportable x = true -> same_term x x = true.
Proof. intros h. unfold same_term, print_term_file_checked. rewrite h. apply string_eqb_refl. Qed.

(** *** Products *)

Definition vass_map (f : term -> term) (d : Env.context_decl) : Env.context_decl := vass (decl_name d) (f (decl_type d)).

Lemma plain_products t : plainb t = true ->
  Forall (fun d => plainb (decl_type d) = true) (fst (products t)) /\ plainb (snd (products t)) = true.
Proof.
  induction t; cbn [products plainb fst snd]; try (intros h; split; [constructor|exact h]).
  intros h. apply andb_prop in h as [h1 h2]. destruct (IHt2 h2) as [ih1 ih2]. destruct (products t2) as [ds c].
  cbn in *. split; [constructor; [exact h1|exact ih1]|exact ih2].
Qed.

Lemma contract_not_prod t : plainb t = true -> (forall na a b, t <> tProd na a b) ->
  forall na a b, contract_heads t <> tProd na a b.
Proof.
  intros hp ht na a b. destruct t; cbn [plainb] in hp; try discriminate hp; cbn [contract_heads]; try discriminate.
  - exfalso. exact (ht _ _ _ eq_refl).
  - destruct (contract_node_cases (tLambda na0 (contract_heads t1) (contract_heads t2))) as [e|e].
    + rewrite e. discriminate.
    + intros e'. rewrite e' in e. discriminate e.
  - destruct (contract_node_cases (tLetIn na0 (contract_heads t1) (contract_heads t2) (contract_heads t3))) as [e|e].
    + rewrite e. discriminate.
    + intros e'. rewrite e' in e. discriminate e.
  - rewrite !andb_true_iff in hp. destruct hp as [[[h1 h2] h3] _].
    rewrite mkApps_tApp; [discriminate| |rewrite is_nil_map; now apply negb_true_iff].
    rewrite (proj2 (plainb_contract t h3)). now apply negb_true_iff.
Qed.

Lemma products_not_prod u : (forall na a b, u <> tProd na a b) -> products u = ([], u).
Proof. intros h. destruct u; try reflexivity. exfalso. exact (h _ _ _ eq_refl). Qed.

Lemma products_contract t : plainb t = true ->
  products (contract_heads t) = (map (vass_map contract_heads) (fst (products t)), contract_heads (snd (products t))).
Proof.
  induction t; intros hp.
  6: { cbn [plainb] in hp. apply andb_prop in hp as [h1 h2]. cbn [contract_heads products]. rewrite (IHt2 h2).
       destruct (products t2) as [ds c]. reflexivity. }
  all: match goal with |- products (contract_heads ?u) = _ => rewrite (products_not_prod u) by discriminate end.
  all: cbn [fst snd map]; apply products_not_prod, contract_not_prod; [exact hp|discriminate].
Qed.

Lemma products_norm t : plainb t = true ->
  products (norm_term t) = (map (vass_map norm_term) (fst (products t)), norm_term (snd (products t))).
Proof.
  intros hp. destruct (plain_products t hp) as [h1 h2]. unfold norm_term at 1.
  rewrite erase_pinvert_plain, strip_casts_plain, products_contract by exact hp. f_equal.
  - apply map_ext_in. intros d hd. unfold vass_map, norm_term. f_equal.
    pose proof (proj1 (Forall_forall _ _) h1 d hd) as hpd. now rewrite erase_pinvert_plain, strip_casts_plain.
  - unfold norm_term. now rewrite erase_pinvert_plain, strip_casts_plain.
Qed.

Lemma split_args_mkApps n y args : plainb y = true -> List.length args = n -> args <> [] ->
  split_args n (mkApps y args) = Some (y, args).
Proof.
  intros hp hl hne. destruct (isApp y) eqn:ha.
  - destruct y as [| | | | | | | |h ys| | | | | | | | | | |]; try discriminate ha.
    cbn [plainb] in hp. rewrite !andb_true_iff in hp. destruct hp as [[[_ hp2] _] _].
    destruct args as [|a args]; [congruence|]. cbn [mkApps split_args].
    rewrite List.length_app, (proj2 (Nat.ltb_ge (List.length ys + List.length (a :: args)) n) ltac:(lia)).
    replace (List.length ys + List.length (a :: args) - n) with (List.length ys) by lia.
    rewrite firstn_app, firstn_all, Nat.sub_diag, skipn_app, skipn_all, Nat.sub_diag. cbn.
    rewrite app_nil_r. destruct ys; [discriminate hp2|reflexivity].
  - rewrite mkApps_tApp; [|exact ha|now destruct args]. cbn [split_args].
    rewrite (proj2 (Nat.ltb_ge (List.length args) n) ltac:(lia)). replace (List.length args - n) with 0 by lia. reflexivity.
Qed.

Lemma terms_eqb_refl l : forallb exportable l = true -> terms_eqb l l = true.
Proof.
  intros h. unfold terms_eqb. rewrite Nat.eqb_refl. cbn. induction l as [|x l ih]; [reflexivity|]. cbn in h |- *.
  apply andb_prop in h as [h1 h2]. now rewrite same_term_refl, ih.
Qed.

(** ** The normal form up to relevances and predicates ([erd]) *)

Definition erd_decl (d : Env.context_decl) : Env.context_decl :=
  {| decl_name := erase_aname (decl_name d); decl_body := option_map erd (decl_body d);
    decl_type := erd (decl_type d) |}.

Lemma peel_binders_erd t :
  peel_binders (erd t) = (map erd_decl (fst (peel_binders t)), erd (snd (peel_binders t))).
Proof.
  induction t; cbn [erd peel_binders]; try reflexivity.
  - rewrite IHt2. destruct (peel_binders t2) as [D b]. cbn. now rewrite map_app.
  - rewrite IHt3. destruct (peel_binders t3) as [D b]. cbn. now rewrite map_app.
Qed.

Lemma ext_list_rec_erd acc p D : ext_list_rec acc p (map erd_decl D) = ext_list_rec acc p D.
Proof.
  induction D as [|d D ih] in acc, p |- *; [reflexivity|]. cbn [map ext_list_rec erd_decl decl_body].
  destruct (decl_body d); cbn [option_map]; apply ih.
Qed.

Lemma rels_eqb_erd l l' : rels_eqb (map erd l) l' = rels_eqb l l'.
Proof.
  induction l as [|x l ih] in l' |- *; destruct l' as [|y l']; try reflexivity; [now destruct x|].
  destruct x; cbn [map erd rels_eqb]; try (destruct y; reflexivity). destruct y; try reflexivity.
  now rewrite ih.
Qed.

Lemma eta_head_erd t : eta_head (erd t) = option_map erd (eta_head t).
Proof.
  unfold eta_head. rewrite peel_binders_erd. destruct (peel_binders t) as [D body]. cbn [fst snd].
  destruct D as [|d D]; [reflexivity|]. cbn [map]. unfold ext_list.
  rewrite <- (ext_list_rec_erd [] 0 (d :: D)). cbn [map].
  destruct body; cbn [erd]; try (destruct (is_head _ && _); reflexivity).
  replace (is_head (erd body)) with (is_head body) by now destruct body.
  rewrite rels_eqb_erd. destruct (is_head body && _); reflexivity.
Qed.

Lemma contract_node_erd t : contract_node (erd t) = erd (contract_node t).
Proof. unfold contract_node. rewrite eta_head_erd. now destruct (eta_head t). Qed.

Lemma isApp_pinvert t : isApp (erase_pinvert t) = isApp t.
Proof. now destruct t. Qed.

Lemma forallb_map_impl {A} (p : A -> bool) (f : A -> A) l :
  Forall (fun x => p x = true -> p (f x) = true) l -> forallb p l = true -> forallb p (map f l) = true.
Proof.
  intros h hl. rewrite forallb_map. apply forallb_forall. intros x hx.
  exact (proj1 (Forall_forall _ _) h x hx (proj1 (forallb_forall _ _) hl x hx)).
Qed.

Lemma isApp_mkApps_cons f x l : isApp (mkApps f (x :: l)) = true.
Proof. destruct f; reflexivity. Qed.

Lemma isApp_strip t : rshb t = true -> isApp (strip_casts t) = isApp t.
Proof. destruct t; cbn [strip_casts rshb]; try reflexivity; intros h; try discriminate h.
  destruct args as [|x l]; [rewrite !andb_false_r in h; discriminate h|]. cbn [map].
  apply isApp_mkApps_cons. Qed.

Lemma eta_head_head t x : eta_head t = Some x -> is_head x = true.
Proof.
  unfold eta_head. destruct (peel_binders t) as [D body]. destruct D; [discriminate|].
  destruct body; intros e;
    match type of e with context [if ?b then _ else _] => destruct b eqn:hb; [|discriminate] end;
    injection e as <-; now apply andb_prop in hb as [hb _].
Qed.

Lemma rshb_contract_node t : rshb t = true -> isApp t = false ->
  rshb (contract_node t) = true /\ isApp (contract_node t) = false.
Proof.
  intros h ha. unfold contract_node. destruct (eta_head t) as [x|] eqn:e; [|now split].
  apply eta_head_head in e. destruct x; try discriminate e; split; reflexivity.
Qed.
