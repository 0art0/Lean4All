(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICCases
     PCUICSigmaCalculus.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
Import FixShape.

(** * [abstract] commutes with renaming and instantiation

    Replacing recursive calls only looks at the variables bound by the
    definition being checked, so substituting for the variables of the outer
    context commutes with it. *)

Set Default Goal Selector "!".

Lemma obind_Some {A B} (o : option A) (f : A -> option B) b :
  obind o f = Some b -> exists a, o = Some a /\ f a = Some b.
Proof. destruct o; cbn; [eauto|discriminate]. Qed.

Lemma map_option_out_map_Some {A B} (f : A -> option B) l l' :
  map_option_out (map f l) = Some l' -> All2 (fun a b => f a = Some b) l l'.
Proof.
  induction l in l' |- *; cbn.
  - intros [= <-]. constructor.
  - destruct (f a) eqn:e; [|discriminate].
    destruct map_option_out eqn:e'; [|discriminate].
    intros [= <-]. constructor; auto.
Qed.

Lemma All2_map_option_out {A B} (f : A -> option B) l l' :
  All2 (fun a b => f a = Some b) l l' -> map_option_out (map f l) = Some l'.
Proof. induction 1; cbn; auto. rw r IHX //. Qed.

Lemma map_option_out_map_eq {A B} (f : A -> option B) (g : A -> B) l :
  All (fun x => f x = Some (g x)) l -> map_option_out (map f l) = Some (map g l).
Proof. induction 1; cbn; auto. rw p IHX //. Qed.

Lemma map_option_out_map_All2 {A B C} (f : A -> option C) (g : B -> C) l l' :
  All2 (fun x y => f x = Some (g y)) l l' -> map_option_out (map f l) = Some (map g l').
Proof. induction 1; cbn; auto. rw r IHX //. Qed.

Lemma rename_shiftn_shiftn n m f t :
  rename (shiftn n (shiftn m f)) t = rename (shiftn (n + m) f) t.
Proof. apply rename_ext, shiftn_add. Qed.

Section Abstract.
  Context (nloc nfix nih : nat).

  (** The renaming [abstract] applies to the variables of a term that has no
      recursive call, at depth [0]. *)
  Definition abs_ren (i : nat) : nat :=
    if i <? nloc then i + nih else i - nfix + nih.

  Lemma abstract_var_ren k i :
    ~~ ((k + nloc <=? i) && (i <? k + nloc + nfix)) ->
    abstract_var nloc nfix nih k i = tRel (shiftn k abs_ren i).
  Proof.
    intros h. rw /abstract_var /shiftn /abs_ren.
    destruct (Nat.ltb_spec i k); [reflexivity|].
    destruct (Nat.ltb_spec i (k + nloc)) as [h'|h'];
      destruct (Nat.ltb_spec (i - k) nloc); try lia; f_equal; [lia|].
    move: h; destruct (Nat.leb_spec (k + nloc) i); destruct (Nat.ltb_spec i (k + nloc + nfix));
      cbn; intros; try lia; discriminate.
  Qed.

  Section NoCall.
    Context (call : nat -> nat -> list app_annot -> option term).

    (** [f] renames into the variables [abstract] keeps at depth [k], and [g]
        is what [abstract] makes of them. *)
    Definition rel_ok k (f g : nat -> nat) :=
      forall i, ~~ ((k + nloc <=? f i) && (f i <? k + nloc + nfix)) /\
                g i = shiftn k abs_ren (f i).

    Lemma rel_ok_shift j k f g : rel_ok k f g -> rel_ok (j + k) (shiftn j f) (shiftn j g).
    Proof.
      intros h i. rw /shiftn. destruct (Nat.ltb_spec i j).
      - split.
        + apply/negP. move/andP => [h1 h2]. move/Nat.leb_le: h1. lia.
        + rw /shiftn. destruct (Nat.ltb_spec i (j + k)); lia.
      - destruct (h (i - j)) as [h1 h2]. split.
        + move: h1. destruct (Nat.leb_spec (k + nloc) (f (i - j)));
            destruct (Nat.ltb_spec (f (i - j)) (k + nloc + nfix));
            destruct (Nat.leb_spec (j + k + nloc) (j + f (i - j)));
            destruct (Nat.ltb_spec (j + f (i - j)) (j + k + nloc + nfix)); cbn; auto; lia.
        + rw h2 /shiftn. destruct (Nat.ltb_spec (f (i - j)) k);
            destruct (Nat.ltb_spec (j + f (i - j)) (j + k)); try lia.
          replace (j + f (i - j) - (j + k)) with (f (i - j) - k) by lia. lia.
    Qed.

    Ltac ihren := match goal with
      h : forall (k : nat) (f g : nat -> nat) (stk : list app_annot), _ ,
      hf : rel_ok _ _ _ |- _ => exact (h _ _ _ [] hf) end.

    (** On a renamed term, [abstract] renames. *)
    Lemma abstract_rename t : forall k f g stk, rel_ok k f g ->
      abstract nloc nfix nih call k stk (rename f t) = Some (mkApps (rename g t) stk).
    Proof.
      induction t using term_forall_list_ind; intros k f g stk hf; cbn [abstract rename].
      all: try reflexivity.
      all: have hf1 := rel_ok_shift 1 k f g hf.
      - (* tRel *)
        destruct (hf n) as [h1 h2].
        move/negbTE: h1 => h1. rw h1 /= abstract_var_ren ?h1 // h2 //.
      - (* tEvar *)
        rw map_map_compose (map_option_out_map_eq _ (rename g)) //. solve_all; ihren.
      - (* tProd *)
        rw (IHt1 k f g [] hf) /= (IHt2 (S k) _ _ [] hf1) //.
      - (* tLambda *)
        rw (IHt1 k f g [] hf) /= (IHt2 (S k) _ _ [] hf1) /= (IHt3 (S k) _ _ [] hf1) //.
      - (* tLetIn *)
        rw (IHt1 k f g [] hf) /= (IHt2 k f g [] hf) /= (IHt3 (S k) _ _ [] hf1) /=
          (IHt4 (S k) _ _ [] hf1) //.
      - (* tApp *)
        rw (IHt1 k f g [] hf) /= (IHt2 (S k) _ _ [] hf1) /= (IHt4 k f g [] hf) /= (IHt3 k f g _ hf) //.
      - (* tInd *)
        rw map_map_compose (map_option_out_map_eq _ (rename g)) //. solve_all; ihren.
      - (* tConstruct *)
        rw map_map_compose (map_option_out_map_eq _ (rename g)) //. solve_all; ihren.
      - (* tCase *)
        destruct X as [hpars [hinds [_ hret]]].
        rw !map_map_compose.
        rw (map_option_out_map_eq _ (rename g) p.(pparams)) /=; [solve_all; ihren|].
        rw (map_option_out_map_eq _ (rename g) p.(pindices)) /=; [solve_all; ihren|].
        rw (hret (#|pcontext p| + k) _ _ [] (rel_ok_shift _ _ _ _ hf)) /= (IHt k f g [] hf) /=.
        rw (map_option_out_map_eq _ (map_branch_shift rename shiftn g)) //.
        solve_all. rw /map_branch_shift /= (b (#|bcontext x| + k) _ _ [] (rel_ok_shift _ _ _ _ hf)) //.
      - (* tProj *)
        rw map_map_compose (map_option_out_map_eq _ (rename g)) /=; [solve_all; ihren|].
        rw (IHt k f g [] hf) //.
      - (* tFix *)
        rw map_map_compose (map_option_out_map_eq _ (map_def (rename g) (rename (shiftn #|m| g)))) //.
        solve_all. rw /map_def /= (a k f g [] hf) /=
          (b (#|m| + k) _ _ [] (rel_ok_shift _ _ _ _ hf)) //.
      - (* tCoFix *)
        rw map_map_compose (map_option_out_map_eq _ (map_def (rename g) (rename (shiftn #|m| g)))) //.
        solve_all. rw /map_def /= (a k f g [] hf) /=
          (b (#|m| + k) _ _ [] (rel_ok_shift _ _ _ _ hf)) //.
      - (* tPrim *)
        destruct p as [? []]; cbn in *; try reflexivity.
        destruct X as [hty [hdef hval]].
        rw (hty k f g [] hf) /= (hdef k f g [] hf) /= map_map_compose.
        rw (map_option_out_map_eq _ (rename g)) //. solve_all; ihren.
      - (* tUp *)
        rw (IHt k f g [] hf) //.
      - (* tUpA *)
        rw (IHt1 k f g [] hf) /= (IHt2 k f g [] hf) //.
      - (* tStr *)
        rw (IHt k f g [] hf) //.
    Qed.
  End NoCall.
End Abstract.

Lemma inst_up_up n m s t : inst (up n (up m s)) t = inst (up (n + m) s) t.
Proof. apply inst_ext, up_up. Qed.

Lemma up_lt n s i : i < n -> up n s i = tRel i.
Proof. intros h. rw /up. destruct (Nat.leb_spec n i); [lia|reflexivity]. Qed.

Lemma up_ge n s i : n <= i -> up n s i = rename (Nat.add n) (s (i - n)).
Proof. intros h. rw /up. destruct (Nat.leb_spec n i); [reflexivity|lia]. Qed.

Ltac obind_inv :=
  repeat match goal with
  | h : obind _ _ = Some _ |- _ =>
    let a := fresh "a" in let ha := fresh "ha" in
    apply obind_Some in h as [a [ha h]]
  | h : Some _ = Some _ |- _ => injection h as h; subst
  end.

Section Inst.
  Context (nloc nfix nih : nat) (call call' : nat -> nat -> list app_annot -> option term)
    (σ : nat -> term).

  Hypothesis Hcall : forall k k' stk t, call k k' stk = Some t ->
    call' k k' (map (map_annot_shift inst up (up (k + nloc + nih) σ)) stk) =
    Some (inst (up (k + nloc + nih) σ) t).

  Lemma abstract_inst_var k stk n t' :
    abstract nloc nfix nih call k stk (tRel n) = Some t' ->
    abstract nloc nfix nih call' k (map (map_annot_shift inst up (up (k + nloc + nih) σ)) stk)
      (inst (up (k + nloc + nfix) σ) (tRel n)) = Some (inst (up (k + nloc + nih) σ) t').
  Proof.
    cbn [abstract inst].
    destruct ((k + nloc <=? n) && (n <? k + nloc + nfix)) eqn:e.
    - intros h. pose proof (andb_prop _ _ e) as [e1 e2].
      have e3 : n < k + nloc + nfix by apply Nat.ltb_lt.
      rw up_lt //. cbn [abstract]. rw e1 e2. now apply Hcall.
    - intros [= <-]. rw inst_mkApps.
      destruct (Nat.lt_ge_cases n (k + nloc + nfix)) as [hlt|hge].
      + have hloc : n < k + nloc.
        { destruct (Nat.lt_ge_cases n (k + nloc)) as [hl|hle]; [exact hl|].
          exfalso. move: e. rw (proj2 (Nat.leb_le _ _) hle) (proj2 (Nat.ltb_lt _ _) hlt).
          discriminate. }
        rw up_lt //. cbn [abstract]. rw e. f_equal. f_equal.
        rw /abstract_var. destruct (Nat.ltb_spec n k).
        * cbn [inst]. rw up_lt //. lia.
        * destruct (Nat.ltb_spec n (k + nloc)); [|lia].
          cbn [inst]. rw up_lt //. lia.
      + rw up_ge //.
        rw (abstract_rename nloc nfix nih call' _ k _ (Nat.add (k + nloc + nih))).
        * intros i. split.
          -- apply/negP. move/andP => [_ h]. move/Nat.ltb_lt: h. lia.
          -- rw /shiftn /abs_ren. destruct (Nat.ltb_spec (k + nloc + nfix + i) k); [lia|].
             destruct (Nat.ltb_spec (k + nloc + nfix + i - k) nloc); lia.
        * f_equal. f_equal. rw /abstract_var.
          destruct (Nat.ltb_spec n k); [lia|]. destruct (Nat.ltb_spec n (k + nloc)); [lia|].
          cbn. rw up_ge; [lia|]. f_equal. f_equal. lia.
  Qed.

  Ltac norm := rw ?inst_up_up -?Nat.add_assoc; cbn [Nat.add].
  Ltac norm_in h := cbn [map] in h; rw /map_annot_shift in h; cbn [aa_dom aa_cod aa_arg aa_name aa_sdom aa_scod] in h;
    rw ?inst_up_up -?Nat.add_assoc in h; cbn [Nat.add map] in h.

  (** The terms of a list each abstract and instantiate. *)
  Ltac list_case IH ha :=
    apply map_option_out_map_Some in ha;
    rw map_map_compose; apply map_option_out_map_All2;
    eapply All2_impl; [eapply All2_All_mix_left; [exact IH|exact ha]|];
    cbn; intros ?? [ihx hx]; specialize (ihx _ [] _ hx); norm_in ihx; norm; exact ihx.

  Lemma abstract_inst t : forall k stk t',
    abstract nloc nfix nih call k stk t = Some t' ->
    abstract nloc nfix nih call' k (map (map_annot_shift inst up (up (k + nloc + nih) σ)) stk)
      (inst (up (k + nloc + nfix) σ) t) = Some (inst (up (k + nloc + nih) σ) t').
  Proof.
    induction t using term_forall_list_ind; intros k stk t' h.
    1: now apply abstract_inst_var.
    all: cbn [abstract] in h; obind_inv; cbn [abstract inst]; rw ?inst_mkApps; cbn [inst].
    all: try reflexivity.
    - (* tEvar *)
      rw (_ : map_option_out _ = Some (map (inst (up (k + nloc + nih) σ)) a)) //.
      list_case X ha.
    - (* tProd *)
      have ih1 := IHt1 _ [] _ ha. have ih2 := IHt2 (S k) [] _ ha0.
      norm_in ih1. norm_in ih2. norm. rw ih1 /= ih2 //.
    - (* tLambda *)
      have ih1 := IHt1 _ [] _ ha. have ih2 := IHt2 (S k) [] _ ha0. have ih3 := IHt3 (S k) [] _ ha1.
      norm_in ih1. norm_in ih2. norm_in ih3. norm. rw ih1 /= ih2 /= ih3 //.
    - (* tLetIn *)
      have ih1 := IHt1 _ [] _ ha. have ih2 := IHt2 _ [] _ ha0.
      have ih3 := IHt3 (S k) [] _ ha1. have ih4 := IHt4 (S k) [] _ ha2.
      norm_in ih1. norm_in ih2. norm_in ih3. norm_in ih4. norm. rw ih1 /= ih2 /= ih3 /= ih4 //.
    - (* tApp *)
      have ih1 := IHt1 _ [] _ ha. have ih2 := IHt2 (S k) [] _ ha0. have ih4 := IHt4 _ [] _ ha1.
      have ih3 := IHt3 _ _ _ h.
      norm_in ih1. norm_in ih2. norm_in ih4. norm_in ih3. norm. rw ih1 /= ih2 /= ih4 /=.
      exact ih3.
    - (* tInd *)
      rw (_ : map_option_out _ = Some (map (inst (up (k + nloc + nih) σ)) a)) //.
      list_case X ha.
    - (* tConstruct *)
      rw (_ : map_option_out _ = Some (map (inst (up (k + nloc + nih) σ)) a)) //.
      list_case X ha.
    - (* tCase *)
      destruct X as [hpars [hinds [_ hret]]].
      cbn [map_predicate_shift pparams pindices preturn pcontext psort puinst].
      have hp : map_option_out (map (abstract nloc nfix nih call' k [])
                  (map (inst (up (k + nloc + nfix) σ)) (pparams p))) =
                Some (map (inst (up (k + nloc + nih) σ)) a) by list_case hpars ha.
      have hi : map_option_out (map (abstract nloc nfix nih call' k [])
                  (map (inst (up (k + nloc + nfix) σ)) (pindices p))) =
                Some (map (inst (up (k + nloc + nih) σ)) a0) by list_case hinds ha0.
      rw hp /= hi /=.
      have ihr := hret _ [] _ ha1. have ihc := IHt _ [] _ ha2.
      norm_in ihr. norm_in ihc. norm. rw ihr /= ihc /= map_map_compose.
      apply map_option_out_map_Some in ha3.
      rw (map_option_out_map_All2 _ (map_branch_shift inst up (up (k + (nloc + nih)) σ)) l a3).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X0|exact ha3]|].
        cbn. intros br br' [[_ ihb] hb]. obind_inv.
        have ih := ihb _ [] _ ha4. norm_in ih. cbn [map_branch_shift bcontext bbody]. norm.
        rw ih. unfold map_branch_shift. cbn [obind bcontext bbody]. norm. reflexivity. }
      unfold map_predicate_shift. cbn [obind pparams pindices preturn pcontext psort puinst]. norm.
      reflexivity.
    - (* tProj *)
      have hp : map_option_out (map (abstract nloc nfix nih call' k [])
                  (map (inst (up (k + nloc + nfix) σ)) pars)) =
                Some (map (inst (up (k + nloc + nih) σ)) a) by list_case X ha.
      have ihc := IHt _ [] _ ha0. norm_in ihc.
      rw hp /=. norm. rw ihc //.
    - (* tFix *)
      apply map_option_out_map_Some in ha.
      have hlen := All2_length ha.
      rw map_map_compose length_map.
      rw (map_option_out_map_All2 _ (map_def (inst (up (k + nloc + nih) σ))
                                    (inst (up #|a| (up (k + nloc + nih) σ)))) m a) //.
      eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
      cbn. intros d d' [[iht ihb] hd]. obind_inv.
      have ih1 := iht _ [] _ ha0. have ih2 := ihb _ [] _ ha1.
      norm_in ih1. norm_in ih2. cbn [map_def dtype dbody]. rw -hlen. norm. rw ih1 /= ih2 /=.
      unfold map_def. cbn. norm. reflexivity.
    - (* tCoFix *)
      apply map_option_out_map_Some in ha.
      have hlen := All2_length ha.
      rw map_map_compose length_map.
      rw (map_option_out_map_All2 _ (map_def (inst (up (k + nloc + nih) σ))
                                    (inst (up #|a| (up (k + nloc + nih) σ)))) m a) //.
      eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
      cbn. intros d d' [[iht ihb] hd]. obind_inv.
      have ih1 := iht _ [] _ ha0. have ih2 := ihb _ [] _ ha1.
      norm_in ih1. norm_in ih2. cbn [map_def dtype dbody]. rw -hlen. norm. rw ih1 /= ih2 /=.
      unfold map_def. cbn. norm. reflexivity.
    - (* tPrim *)
      destruct p as [? []]; cbn in ha |- *; obind_inv; try reflexivity.
      destruct X as [hty [hdef hval]].
      have ih1 := hty _ [] _ ha0. have ih2 := hdef _ [] _ ha1. norm_in ih1. norm_in ih2.
      have hv : map_option_out (map (abstract nloc nfix nih call' k [])
                  (map (inst (up (k + nloc + nfix) σ)) (array_value a0))) =
                Some (map (inst (up (k + nloc + nih) σ)) a3) by list_case hval ha2.
      norm. rw ih1 /= ih2 /=. norm_in hv. rw hv //.
    - (* tUp *)
      have ih := IHt _ [] _ ha. norm_in ih. norm. rw ih //.
    - (* tUpA *)
      have ih1 := IHt1 _ [] _ ha. have ih2 := IHt2 _ [] _ ha0.
      norm_in ih1. norm_in ih2. norm. rw ih1 /= ih2 //.
    - (* tStr *)
      have ih := IHt _ [] _ ha. norm_in ih. norm. rw ih //.
  Qed.
End Inst.
