(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelCase ModelAbsSyntax.

(** * Replacing recursive calls, semantically

    The semantics of [FixShape.abstract], which replaces the recursive calls
    of a block's bodies by induction hypotheses: the untyped replacement
    lemma [abstract_sem], and the facts on application spines, blocks of
    fixpoints and matches that its typed version (the typed replacement
    property of [ModelSound]) needs.  They depend only on the
    interpretation, so they come before the soundness proof. *)

Module ModelAbsSem (Import Z : IZFU).
Include ModelCase.ModelCase Z.
Import L.

Set Default Goal Selector "!".

(** ** Replacing recursive calls, semantically

    [FixShape.abstract] maps a term in the context of a block's functions
    and a branch's [nloc] variables to one in the context of the branch and
    [nih] induction hypotheses.  It preserves the value of the term when the
    two contexts agree on the variables they share and every call it
    replaces denotes what its replacement denotes ([hcall]). *)

Lemma obind_inv {A B} (o : option A) (f : A -> option B) r :
  FixShape.obind o f = Some r -> ∑ a, (o = Some a) × (f a = Some r).
Proof. destruct o as [a|]; cbn; [intros h; exact (a; (eq_refl, h))|discriminate]. Qed.

Lemma map_option_out_map_inv {A B} (f : A -> option B) l l' :
  map_option_out (map f l) = Some l' -> All2 (fun a b => f a = Some b) l l'.
Proof.
  induction l as [|a l IH] in l' |- *; cbn.
  - intros h. injection h as <-. constructor.
  - destruct (f a) as [b|] eqn:ha; [|discriminate].
    destruct (map_option_out (map f l)) as [l''|]; [|discriminate].
    intros h. injection h as <-. constructor; [exact ha|exact (IH _ eq_refl)].
Qed.

Section AbsSem.
  Context (g : genv) (v : valuation) (nloc nfix nih : nat)
    (call : nat -> nat -> list app_annot -> option term)
    (BaseRel : (nat -> ZFSet) -> (nat -> ZFSet) -> SProp).
  Context (hbase_ext : forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
    BaseRel Bo Ba -> BaseRel Bo' Ba').
  Context (hbase_loc : forall Bo Ba, BaseRel Bo Ba -> forall i, i < nloc -> Ba (nih + i) ≡ Bo i).
  Context (hbase_out : forall Bo Ba, BaseRel Bo Ba -> forall i, nloc + nfix <= i ->
    Ba (i - nfix + nih) ≡ Bo i).

  (** The original environment [Eo] and the abstracted one [Ea], under [k]
      binders. *)
  Definition AgreeE (k : nat) (Eo Ea : nat -> ZFSet) : SProp :=
    (forall i, i < k -> Ea i ≡ Eo i) ∧ BaseRel (fun i => Eo (k + i)) (fun i => Ea (k + i)).

  Definition StkRel (Eo Ea : nat -> ZFSet) (so sa : list app_annot) : Type :=
    All2 (fun ao aa => (ao.(aa_scod) = aa.(aa_scod)) × Box (interp g v Ea aa.(aa_arg) ≡ interp g v Eo ao.(aa_arg)))
      so sa.

  Context (hcall : forall k k' stk r Eo Ea so, call k k' stk = Some r -> AgreeE k Eo Ea ->
    StkRel Eo Ea so stk -> interp g v Ea r ≡ interp g v Eo (mkApps (tRel (k + nloc + nfix - 1 - k')) so)).

  Lemma agree_var k Eo Ea i :
    AgreeE k Eo Ea -> ((k + nloc <=? i) && (i <? k + nloc + nfix)) = false ->
    interp g v Ea (FixShape.abstract_var nloc nfix nih k i) ≡ Eo i.
  Proof.
    intros [h1 h2] hi. unfold FixShape.abstract_var.
    destruct (Nat.ltb_spec i k) as [hk|hk]; [exact (h1 i hk)|].
    destruct (Nat.ltb_spec i (k + nloc)) as [hl|hl]; cbn.
    - have e := hbase_loc _ _ h2 (i - k) ltac:(lia). cbn in e.
      replace (k + (nih + (i - k))) with (i + nih) in e by lia.
      replace (k + (i - k)) with i in e by lia. exact e.
    - destruct (Nat.leb_spec (k + nloc) i); [|lia].
      destruct (Nat.ltb_spec i (k + nloc + nfix)); [discriminate|].
      have e := hbase_out _ _ h2 (i - k) ltac:(lia). cbn in e.
      replace (k + (i - k - nfix + nih)) with (i - nfix + nih) in e by lia.
      replace (k + (i - k)) with i in e by lia. exact e.
  Qed.

  Lemma agree_up k Eo Ea a a' : a' ≡ a -> AgreeE k Eo Ea -> AgreeE (S k) (scons a Eo) (scons a' Ea).
  Proof.
    intros ea [h1 h2]. split; [|exact h2].
    intros [|i] hi; [exact ea|]. apply h1. lia.
  Qed.

  Lemma agree_ctx k Eo Ea m vals vals' :
    vals' ≡ vals -> AgreeE k Eo Ea -> AgreeE (m + k) (ctx_env m vals Eo) (ctx_env m vals' Ea).
  Proof.
    intros ev [h1 h2]. destruct (sym ev). split.
    - intros i hi. unfold ctx_env. destruct (Nat.ltb_spec i m); [reflexivity|]. apply h1. lia.
    - refine (hbase_ext _ _ _ _ _ _ h2); intros i; unfold ctx_env;
        (destruct (Nat.ltb_spec (m + k + i) m); [lia|]); now replace (m + k + i - m) with (k + i) by lia.
  Qed.

  Lemma mkApps_rel Eo Ea fo fa so sa :
    interp g v Ea fa ≡ interp g v Eo fo -> StkRel Eo Ea so sa ->
    interp g v Ea (mkApps fa sa) ≡ interp g v Eo (mkApps fo so).
  Proof.
    intros e h. induction h as [|ao aa so sa [hs [ha]] _ IH] in fo, fa, e |- *; [exact e|].
    cbn. apply IH. cbn. rw -hs. destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app e ha).
  Qed.

  Lemma map_interp_All2 Eo Ea l l' :
    All2 (fun a b => Box (interp g v Ea b ≡ interp g v Eo a)) l l' ->
    map (interp g v Ea) l' ≡ map (interp g v Eo) l.
  Proof.
    induction 1 as [|a b l l' [h] _ IH]; [reflexivity|]. cbn.
    exact (fequal2 (fun x y => x :: y) h IH).
  Qed.

  Abbreviation abs := (FixShape.abstract nloc nfix nih call).

  Definition AbsP (t : term) : Prop :=
    Box (forall k stk r Eo Ea so, abs k stk t = Some r -> AgreeE k Eo Ea -> StkRel Eo Ea so stk ->
           interp g v Ea r ≡ interp g v Eo (mkApps t so)).

  Lemma abs_nil {t k r Eo Ea} : AbsP t -> abs k [] t = Some r -> AgreeE k Eo Ea ->
    interp g v Ea r ≡ interp g v Eo t.
  Proof. intros [h] e ha. exact (h k [] r Eo Ea [] e ha (All2_nil)). Qed.

  Lemma abs_list_sem k Eo Ea l l' :
    All AbsP l -> map_option_out (map (abs k []) l) = Some l' -> AgreeE k Eo Ea ->
    map (interp g v Ea) l' ≡ map (interp g v Eo) l.
  Proof.
    intros hl e ha. apply map_interp_All2.
    have h2 := map_option_out_map_inv _ _ _ e. clear e.
    induction h2 as [|a b l l' hab _ IH]; [constructor|].
    inversion hl as [|? ? ha' hl']; subst. constructor; [|exact (IH hl')].
    constructor. exact (abs_nil ha' hab ha).
  Qed.

  Lemma map_All2S {A B} (F : B -> ZFSet) (F' : A -> ZFSet) l l' :
    All2 (fun a b => Box (F b ≡ F' a)) l l' -> map F l' ≡ map F' l.
  Proof.
    induction 1 as [|a b l l' [h] _ IH]; [reflexivity|]. cbn.
    exact (fequal2 (fun x y => x :: y) h IH).
  Qed.

  Lemma mapi_rec_All2 {A B} (f : nat -> B -> ZFSet) (f' : nat -> A -> ZFSet) l l' n :
    All2 (fun a b => Box (forall k, f k b ≡ f' k a)) l l' -> mapi_rec f l' n ≡ mapi_rec f' l n.
  Proof.
    induction 1 as [|a b l l' [h] _ IH] in n |- *; [reflexivity|]. cbn.
    exact (fequal2 (fun x y => x :: y) (h n) (IH (S n))).
  Qed.

  Lemma nth_map_All2 {A B} (F : B -> list ZFSet -> ZFSet) (F' : A -> list ZFSet -> ZFSet) l l' :
    All2 (fun a b => Box (forall vals, F b vals ≡ F' a vals)) l l' ->
    forall k vals, nth k (map F l') (fun _ => ∅) vals ≡ nth k (map F' l) (fun _ => ∅) vals.
  Proof.
    induction 1 as [|a b l l' [h] _ IH]; intros [|k] vals; cbn; [reflexivity|reflexivity|apply h|apply IH].
  Qed.

  Lemma abstract_sem t : AbsP t.
  Proof.
    induction t using term_forall_list_ind; constructor; intros k stk r Eo Ea so e ha hs; cbn in e.
    - (* tRel *)
      destruct ((k + nloc <=? n) && (n <? k + nloc + nfix)) eqn:hr.
      + refine (trans (hcall _ _ _ _ _ _ _ e ha hs) _).
        apply andb_prop in hr as [h1 h2]. apply Nat.leb_le in h1. apply Nat.ltb_lt in h2.
        replace (k + nloc + nfix - 1 - (k + nloc + nfix - 1 - n)) with n by lia. reflexivity.
      + injection e as <-. apply mkApps_rel; [|exact hs]. exact (agree_var _ _ _ _ ha hr).
    - (* tVar *) injection e as <-. apply mkApps_rel; [reflexivity|exact hs].
    - (* tEvar *)
      destruct (obind_inv _ _ _ e) as [l' [_ e1]]. injection e1 as <-.
      apply mkApps_rel; [reflexivity|exact hs].
    - (* tSort *) injection e as <-. apply mkApps_rel; [reflexivity|exact hs].
    - (* tProd *)
      destruct (obind_inv _ _ _ e) as [A' [eA e1]]. destruct (obind_inv _ _ _ e1) as [B' [eB e2]].
      injection e2 as <-. apply mkApps_rel; [|exact hs]. cbn.
      have hA := abs_nil IHt1 eA ha.
      assert (hB : forall a, interp g v (scons a Ea) B' ≡ interp g v (scons a Eo) t2).
      { intros a. exact (abs_nil IHt2 eB (agree_up _ _ _ a a (eqS_refl a) ha)). }
      destruct Sort.is_propositional.
      + apply propPi_ext; [exact hA|intros a _; exact (hB a)].
      + apply setPi_ext; [exact hA|intros a _; exact (hB a)].
    - (* tLambda *)
      destruct (obind_inv _ _ _ e) as [A' [eA e1]]. destruct (obind_inv _ _ _ e1) as [B' [_ e2]].
      destruct (obind_inv _ _ _ e2) as [b' [eb e3]].
      injection e3 as <-. apply mkApps_rel; [|exact hs]. cbn.
      destruct Sort.is_propositional; [reflexivity|].
      apply lam_ext; [exact (abs_nil IHt1 eA ha)|].
      intros a _. exact (abs_nil IHt3 eb (agree_up _ _ _ a a (eqS_refl a) ha)).
    - (* tLetIn *)
      destruct (obind_inv _ _ _ e) as [b' [eb e1]]. destruct (obind_inv _ _ _ e1) as [B' [_ e2]].
      destruct (obind_inv _ _ _ e2) as [t' [et e3]]. destruct (obind_inv _ _ _ e3) as [T' [_ e4]].
      injection e4 as <-. apply mkApps_rel; [|exact hs]. cbn.
      exact (abs_nil IHt3 et (agree_up _ _ _ _ _ (abs_nil IHt1 eb ha) ha)).
    - (* tApp *)
      destruct (obind_inv _ _ _ e) as [A' [_ e1]]. destruct (obind_inv _ _ _ e1) as [B' [_ e2]].
      destruct (obind_inv _ _ _ e2) as [v' [ev e3]].
      destruct IHt3 as [IHu].
      match goal with |- _ ≡ interp _ _ _ (mkApps (tApp ?na ?sA ?sB _ _ _ _) _) =>
        refine (IHu k _ r Eo Ea (mk_app_annot na sA sB t1 t2 t4 :: so) e3 ha _) end.
      constructor; [|exact hs]. split; [reflexivity|]. constructor. exact (abs_nil IHt4 ev ha).
    - (* tConst *) injection e as <-. apply mkApps_rel; [reflexivity|exact hs].
    - (* tInd *)
      destruct (obind_inv _ _ _ e) as [l' [el e1]]. injection e1 as <-.
      apply mkApps_rel; [|exact hs]. cbn. apply fequal. exact (abs_list_sem _ _ _ _ _ X el ha).
    - (* tConstruct *)
      destruct (obind_inv _ _ _ e) as [l' [el e1]]. injection e1 as <-.
      apply mkApps_rel; [|exact hs]. cbn. apply fequal. exact (abs_list_sem _ _ _ _ _ X el ha).
    - (* tCase *)
      destruct (obind_inv _ _ _ e) as [pars' [epars e1]]. destruct (obind_inv _ _ _ e1) as [inds' [_ e2]].
      destruct (obind_inv _ _ _ e2) as [ret' [_ e3]]. destruct (obind_inv _ _ _ e3) as [c' [ec e4]].
      destruct (obind_inv _ _ _ e4) as [brs' [ebrs e5]].
      injection e5 as <-. apply mkApps_rel; [|exact hs].
      rw !interp_tCase. cbn [psort]. destruct Sort.is_propositional; [reflexivity|].
      destruct X as [hpars _].
      have hpv := abs_list_sem _ _ _ _ _ hpars epars ha.
      have hc := abs_nil IHt ec ha.
      refine (trans (case_val_args g v Ea _ _ brs' _ _ _ _ hpv hc) _).
      unfold case_val. apply fequal. apply mapi_rec_All2.
      have h2 := map_option_out_map_inv _ _ _ ebrs.
      eapply All2_impl; [exact (All2_All_mix_left X0 h2)|].
      intros br br'' [[_ hb] hbr]. destruct (obind_inv _ _ _ hbr) as [b' [eb e6]].
      injection e6 as <-. constructor. intros j. cbn.
      exact (abs_nil hb eb (agree_ctx _ _ _ _ _ _ (eqS_refl _) ha)).
    - (* tProj *)
      destruct (obind_inv _ _ _ e) as [pars' [_ e1]]. destruct (obind_inv _ _ _ e1) as [c' [ec e2]].
      injection e2 as <-. apply mkApps_rel; [|exact hs]. cbn.
      destruct Sort.is_propositional; [reflexivity|].
      exact (fequal (fun x => dnth _ (psnd x)) (abs_nil IHt ec ha)).
    - (* tFix *)
      destruct (obind_inv _ _ _ e) as [m' [em e1]]. injection e1 as <-.
      apply mkApps_rel; [|exact hs]. rw !interp_tFix.
      have h2 := map_option_out_map_inv _ _ _ em.
      have hlen := All2_length h2. rw -hlen.
      have h3 := All2_All_mix_left X h2.
      apply fix_val_ext.
      + unfold fix_tys. apply map_All2S. eapply All2_impl; [exact h3|].
        intros d d' [[hty _] hd]. destruct (obind_inv _ _ _ hd) as [ty [ety e2]].
        destruct (obind_inv _ _ _ e2) as [bo [_ e3]]. injection e3 as <-. constructor. cbn.
        exact (abs_nil hty ety ha).
      + unfold fix_bods. rw -hlen. apply nth_map_All2. eapply All2_impl; [exact h3|].
        intros d d' [[_ hbo] hd]. destruct (obind_inv _ _ _ hd) as [ty [_ e2]].
        destruct (obind_inv _ _ _ e2) as [bo [ebo e3]]. injection e3 as <-. constructor.
        intros vals. cbn. exact (abs_nil hbo ebo (agree_ctx _ _ _ _ _ _ (eqS_refl _) ha)).
    - (* tCoFix *)
      destruct (obind_inv _ _ _ e) as [m' [_ e1]]. injection e1 as <-.
      apply mkApps_rel; [reflexivity|exact hs].
    - (* tPrim *)
      destruct (obind_inv _ _ _ e) as [p' [_ e1]]. injection e1 as <-.
      apply mkApps_rel; [reflexivity|exact hs].
    - (* tUp *)
      destruct (obind_inv _ _ _ e) as [A' [eA e1]]. injection e1 as <-.
      apply mkApps_rel; [|exact hs]. cbn. exact (abs_nil IHt eA ha).
    - (* tUpA *)
      destruct (obind_inv _ _ _ e) as [T' [_ e1]]. destruct (obind_inv _ _ _ e1) as [f' [ef e2]].
      injection e2 as <-. apply mkApps_rel; [|exact hs]. cbn. exact (abs_nil IHt2 ef ha).
    - injection e as <-. apply mkApps_rel; [reflexivity|exact hs].
    - (* tStr: a literal denotes its expansion *)
      destruct (obind_inv _ _ _ e) as [x' [ex e1]]. injection e1 as <-.
      apply mkApps_rel; [|exact hs]. cbn. exact (abs_nil IHt ex ha).
  Qed.
End AbsSem.

(** ** The model ignores the annotations [erase] forgets *)

Lemma interp_erase_box g v t : Box (forall γ, interp g v γ (erase t) ≡ interp g v γ t).
Proof.
  induction t using term_forall_list_ind; constructor; intros γ; cbn [erase]; try reflexivity.
  - (* tProd *)
    destruct IHt1 as [IHt1], IHt2 as [IHt2]. cbn [interp].
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact (IHt1 γ)|intros a _; apply IHt2].
    + apply setPi_ext; [exact (IHt1 γ)|intros a _; apply IHt2].
  - (* tLambda *)
    destruct IHt1 as [IHt1], IHt3 as [IHt3]. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (IHt1 γ)|intros a _; apply IHt3].
  - (* tLetIn *)
    destruct IHt1 as [IHt1], IHt3 as [IHt3]. cbn [interp].
    refine (trans (IHt3 _) _). apply interp_ext. intros [|i]; [exact (IHt1 γ)|reflexivity].
  - (* tApp *)
    destruct IHt3 as [IHt3], IHt4 as [IHt4]. cbn [interp]. rw erase_sort_propositional.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - (* tInd *)
    cbn [interp]. apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h γ).
  - (* tConstruct *)
    cbn [interp]. apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h γ).
  - (* tCase *)
    destruct X as [hpars _]. destruct IHt as [IHt].
    rw !interp_tCase. cbn [map_predicate psort]. destruct Sort.is_propositional; [reflexivity|].
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + rw map_map. apply map_eqS. eapply All_impl; [exact hpars|]. intros a [h]. constructor. exact (h γ).
    + exact (IHt γ).
    + unfold case_val. apply fequal. rw /map_branches mapi_map. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros k. apply h.
  - (* tProj *)
    destruct IHt as [IHt]. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - (* tFix *)
    rw !interp_tFix /fix_tys /fix_bods !length_map !map_map. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. exact (h γ).
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor.
      intros vals. apply h.
  - (* tUp *) destruct IHt as [IHt]. cbn [interp]. exact (IHt γ).
  - (* tUpA *) destruct IHt2 as [IHt2]. cbn [interp]. exact (IHt2 γ).
  - (* tStr *) destruct IHt as [IHt]. cbn [interp]. exact (IHt γ).
Qed.

Lemma interp_erase g v γ t : interp g v γ (erase t) ≡ interp g v γ t.
Proof. destruct (interp_erase_box g v t) as [h]. apply h. Qed.

(** ** Replacing no call is sound everywhere *)

Lemma abstract_nocall_sem g v nloc nfix nih BaseRel
  (hbase_ext : forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
    BaseRel Bo Ba -> BaseRel Bo' Ba')
  (hbase_loc : forall Bo Ba, BaseRel Bo Ba -> forall i, i < nloc -> Ba (nih + i) ≡ Bo i)
  (hbase_out : forall Bo Ba, BaseRel Bo Ba -> forall i, nloc + nfix <= i -> Ba (i - nfix + nih) ≡ Bo i)
  k stk t r Eo Ea so :
  FixShape.abstract nloc nfix nih FixShape.no_call k stk t = Some r -> AgreeE BaseRel k Eo Ea ->
  StkRel g v Eo Ea so stk -> interp g v Ea r ≡ interp g v Eo (mkApps t so).
Proof.
  destruct (abstract_sem g v nloc nfix nih FixShape.no_call BaseRel hbase_ext hbase_loc hbase_out
              (fun _ _ _ _ _ _ _ e => ltac:(discriminate e)) t) as [h].
  exact (h k stk r Eo Ea so).
Qed.

(** ** Application spines and the domains of their arguments *)

Fixpoint spine_annots (t : term) : list app_annot :=
  match t with
  | tApp na sA sB A B f a => spine_annots f ++ [mk_app_annot na sA sB A B a]
  | _ => []
  end.

Lemma spine_annots_mkApps h l : spine_annots (mkApps h l) = spine_annots h ++ l.
Proof.
  induction l as [|a l IH] in h |- *; cbn; [rw app_nil_r //|]. rw IH /= -app_assoc //.
Qed.

Lemma spine_annots_noapp h : isApp h = false -> spine_annots h = [].
Proof. destruct h; intros hh; cbn in *; try reflexivity. discriminate hh. Qed.

(** Every argument is in the domain its node is annotated . *)
Fixpoint ArgsIn g v (E : nat -> ZFSet) (l : list app_annot) : SProp :=
  match l with
  | [] => TrueS
  | a :: l => (interp g v E a.(aa_arg) ∈ interp g v E a.(aa_dom)) ∧ ArgsIn g v E l
  end.

Lemma ArgsIn_app g v E l l' : ArgsIn g v E (l ++ l') ↔ ArgsIn g v E l ∧ ArgsIn g v E l'.
Proof.
  induction l as [|a l IH]; cbn.
  - split; [intros h; split; [exact ttS|exact h]|intros [_ h]; exact h].
  - split.
    + intros [h1 h2]. destruct (fstS IH h2) as [h3 h4]. split; [split; assumption|exact h4].
    + intros [[h1 h2] h3]. split; [exact h1|exact (sndS IH (mkAndS h2 h3))].
Qed.

(** ** Blocks of fixpoints whose bodies agree on the solutions' types *)

Lemma fix_sol_ext_typed n tys tys' bods bods' l :
  tys ≡ tys' ->
  (forall l, #|l| ≡ n -> (forall k, k < n -> nth k l ∅ ∈ nth k tys ∅) ->
     forall k, k < n -> nth k bods (fun _ => ∅) (List.rev l) ≡ nth k bods' (fun _ => ∅) (List.rev l)) ->
  fix_sol n tys bods l -> fix_sol n tys' bods' l.
Proof.
  intros et eb [hl h]. split; [exact hl|].
  assert (hin : forall k, k < n -> nth k l ∅ ∈ nth k tys ∅) by (intros k hk; exact (fstS (h k hk))).
  intros k hk. destruct (h k hk) as [h1 h2]. split.
  - exact (transpS (fun t => nth k l ∅ ∈ nth k t ∅) et h1).
  - exact (trans h2 (eb l hl hin k hk)).
Qed.

Lemma fix_val_ext_typed n tys tys' bods bods' idx :
  tys ≡ tys' ->
  (forall l, #|l| ≡ n -> (forall k, k < n -> nth k l ∅ ∈ nth k tys ∅) ->
     forall k, k < n -> nth k bods (fun _ => ∅) (List.rev l) ≡ nth k bods' (fun _ => ∅) (List.rev l)) ->
  fix_val n tys bods idx ≡ fix_val n tys' bods' idx.
Proof.
  intros et eb.
  assert (eb' : forall l, #|l| ≡ n -> (forall k, k < n -> nth k l ∅ ∈ nth k tys' ∅) ->
     forall k, k < n -> nth k bods' (fun _ => ∅) (List.rev l) ≡ nth k bods (fun _ => ∅) (List.rev l)).
  { intros l hl hin k hk. apply sym. apply (eb l hl); [|exact hk].
    intros j hj. exact (transpS (fun t => nth j l ∅ ∈ nth j t ∅) (sym et) (hin j hj)). }
  assert (hu : forall l, uniqueS (fix_sol n tys bods) l -> uniqueS (fix_sol n tys' bods') l).
  { intros l [h1 h2]. split; [exact (fix_sol_ext_typed _ _ _ _ _ _ et eb h1)|].
    intros l' h'. apply h2. exact (fix_sol_ext_typed _ _ _ _ _ _ (sym et) eb' h'). }
  assert (hu' : forall l, uniqueS (fix_sol n tys' bods') l -> uniqueS (fix_sol n tys bods) l).
  { intros l [h1 h2]. split; [exact (fix_sol_ext_typed _ _ _ _ _ _ (sym et) eb' h1)|].
    intros l' h'. apply h2. exact (fix_sol_ext_typed _ _ _ _ _ _ et eb h'). }
  destruct et. unfold fix_val. apply fequal. apply ZFext.
  - intros y hy. apply ZFincomp in hy. destruct hy as [hy [l [h e]]].
    apply ZFincomp. split; [exact hy|]. exists l. split; [exact (hu l h)|exact e].
  - intros y hy. apply ZFincomp in hy. destruct hy as [hy [l [h e]]].
    apply ZFincomp. split; [exact hy|]. exists l. split; [exact (hu' l h)|exact e].
Qed.

(** ** A match only reads the branch its scrutinee selects *)

Lemma select_ext (cs cs' : list (SProp * ZFSet)) :
  All2 (fun c c' => (c.1 = c'.1) × Box (c.1 -> c.2 ≡ c'.2)) cs cs' -> select cs ≡ select cs'.
Proof.
  induction 1 as [|[P x] [P' x'] cs cs' [e [h]] _ IH]; [reflexivity|]. cbn in e, h |- *. subst P'.
  apply ZFext.
  - intros y hy. apply inSetUnion in hy. apply inSetUnion. destruct hy as [hy|hy].
    + left. apply ZFincomp in hy. destruct hy as [hy hP]. apply ZFincomp. split; [|exact hP].
      apply inSetSingl. apply inSetSingl in hy. exact (trans hy (h hP)).
    + right. exact (transpS (fun X => y ∈ X) IH hy).
  - intros y hy. apply inSetUnion in hy. apply inSetUnion. destruct hy as [hy|hy].
    + left. apply ZFincomp in hy. destruct hy as [hy hP]. apply ZFincomp. split; [|exact hP].
      apply inSetSingl. apply inSetSingl in hy. exact (trans hy (sym (h hP))).
    + right. exact (transpS (fun X => y ∈ X) (sym IH) hy).
Qed.

Lemma mapi_rec_guards_All2 cv vals vals' n :
  #|vals| = #|vals'| -> (forall k, ctor_guard (n + k) cv -> nth k vals ∅ ≡ nth k vals' ∅) ->
  All2 (fun c c' => (c.1 = c'.1) × Box (c.1 -> c.2 ≡ c'.2))
    (mapi_rec (fun k x => (ctor_guard k cv, x)) vals n) (mapi_rec (fun k x => (ctor_guard k cv, x)) vals' n).
Proof.
  induction vals as [|a vals IH] in vals', n |- *; destruct vals' as [|b vals']; cbn; intros hl h;
    try discriminate; constructor.
  - cbn. split; [reflexivity|]. constructor. intros hg. apply (h 0). rw Nat.add_0_r. exact hg.
  - apply IH; [lia|]. intros k hk. apply (h (S k)). rw Nat.add_succ_r. exact hk.
Qed.

Lemma case_sel_sel cv vals vals' :
  #|vals| = #|vals'| -> (forall k, ctor_guard k cv -> nth k vals ∅ ≡ nth k vals' ∅) ->
  case_sel cv vals ≡ case_sel cv vals'.
Proof.
  intros hl h. unfold case_sel, choose, mapi. apply fequal. apply select_ext.
  apply mapi_rec_guards_All2; [exact hl|exact h].
Qed.

(** ** Peeling the outermost binder of an abstraction *)

Lemma it_mkLambda_or_LetIn_snoc_inv Δ d T s t :
  let Ts := it_type_of_lambda_or_LetIn Δ (T, s) in
  ((d.(decl_body) = None) ×
   (it_mkLambda_or_LetIn (Δ ++ [d]) T s t =
    tLambda d.(decl_name) d.(decl_sort) Ts.2 d.(decl_type) Ts.1 (it_mkLambda_or_LetIn Δ T s t))) +
  (∑ b, (d.(decl_body) = Some b) ×
   (it_mkLambda_or_LetIn (Δ ++ [d]) T s t =
    tLetIn d.(decl_name) d.(decl_sort) b d.(decl_type) (it_mkLambda_or_LetIn Δ T s t) Ts.1)).
Proof.
  cbn zeta. rw it_mkLambda_or_LetIn_app.
  destruct (decl_body d) as [b|] eqn:hb; [right; exists b|left]; (split; [reflexivity|]);
    rw /it_mkLambda_or_LetIn /= /mkLambda_or_LetIn hb //.
Qed.

(** ** Arguments related one by one *)

Lemma stkrel_of g v nloc nfix nih call k Eo Ea so sa :
  All2 (annot_abs nloc nfix nih call k) so sa ->
  (forall p ao aa, nth_error so p = Some ao -> nth_error sa p = Some aa ->
     interp g v Ea aa.(aa_arg) ≡ interp g v Eo ao.(aa_arg)) ->
  StkRel g v Eo Ea so sa.
Proof.
  intros hl. unfold StkRel. induction hl as [|ao aa so sa hab _ IH]; intros h; constructor.
  - split; [exact (eq_sym (proj1 (proj2 (proj2 hab))))|constructor; exact (h 0 ao aa eq_refl eq_refl)].
  - apply IH. intros p ao' aa' h1 h2. exact (h (S p) ao' aa' h1 h2).
Qed.

End ModelAbsSem.
