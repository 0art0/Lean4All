(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContAuto ModelConstSmall ModelPCUICLemmas ModelSatClos ModelNestedAuto.

(** * Field kinds of family containers, and registering blocks as containers

    Run 267 (T0): split off [ModelNestedAuto] so that the field-kind
    combinators of run 266 ([bkb], [okb], [lkb], [regkb], [rk_ok]) and the
    registration chain that uses them ([reg_okb] .. [cs_env]) do not slow
    the block development.  New field kinds go here or in later files.

    Not in the hot [Include] chain. *)

Module ModelContKind (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedAuto.ModelNestedAuto Z C.
Import L.
Set Default Goal Selector "!".

(** ** Registering a block as a container, and the environment's containers

    Run 263: a field may also pass the environment check [fsmall2b] with
    the earlier blocks [bf_of rest], the constants [cst_find] and the
    constraints [clos_cs φ s0].  The check is switched by [xo]: [xo = None]
    is the run-262 registration, sound at every valuation; [xo = Some φ] is
    sound on a guard set satisfying [φ] on which the earlier blocks are
    small and the constants typed ([orc_ok], from the models of the
    tails). *)

(** ** Container fields of a family container (run 266)

    A field of a family container may itself be a registered container
    applied to the family parameter: [list[#k]], or [list[context_decl[t, #k]]].
    Such fields form an [fkind_ok] kind of [GenF]: the base kind is the family
    parameter itself ([fview], under [Up]), [lkK] lifts a kind through one
    registered container (by [ccomp_comp]) and [okK] joins two kinds. *)
Section CKind.
Context (g0 : genv) (hg0 : genv_ok g0) (kn : kername) (mdecl : mutual_inductive_body) (m : nat)
  (pc : list ZFSet -> ZFSet) (upc : ZFSet -> list ZFSet) (hpc : forall vs, #|vs| = m -> upc (pc vs) ≡ vs).
Let gb := block_base g0 kn mdecl.
Let hgb : genv_ok gb := block_base_ok g0 kn mdecl hg0.
Let ai := abstract_ind_instance mdecl.

Definition bkb (k : nat) (t : term) : bool :=
  match fview kn mdecl k (strip_up t) with Some l => #|l| =? m | None => false end.
Definition bkF (w : valuation) (Z : ZFSet -> ZFSet) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet :=
  match fview kn mdecl k (strip_up t) with Some l => Z (cX (pc (map (interp gb w γ) l))) | None => ∅ end.
Definition bkA (w : valuation) (k : nat) (t : term) : ZFSet := oneS.
Definition bkB (w : valuation) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet -> ZFSet := fun _ => oneS.
Definition bkg (w : valuation) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet -> ZFSet -> ZFSet :=
  match fview kn mdecl k (strip_up t) with
  | Some l => fun x _ => ⟨ cX (pc (map (interp gb w γ) l)) ; x ⟩ | None => fun _ _ => ∅ end.

Lemma bk_ok H nw : fkind_ok gb kn mdecl upc H nw bkb bkF bkA bkB bkg.
Proof.
  split; unfold bkb, bkF, bkA, bkB, bkg.
  - intros w _ γ k t hb. destruct (fview kn mdecl k (strip_up t)); [exact (AC.acc_hole _ _)|discriminate].
  - intros w Z γ k t _ hZ hb. destruct (fview kn mdecl k (strip_up t)); [apply hZ|discriminate].
  - intros. apply oneS_in_univ.
  - intros R w Pv Z hX k t γ γ' hb hd hP. destruct (fview kn mdecl k (strip_up t)) as [l|] eqn:hf; [|discriminate].
    apply Nat.eqb_eq in hb. have hl := fview_free kn mdecl k _ l hf.
    rw -(interp_strip_up0 (gV gb kn mdecl R) w γ' t).
    refine (trans _ (sym (fview_interp kn mdecl k _ l _ w γ' hf))).
    have e1 := map_IR kn mdecl _ _ _ _ k l γ γ' (IR_gV gb kn mdecl R w) hl hd.
    refine (trans (hX _) _). unfold Fof.
    refine (trans (fequal (appN Pv) (hpc _ (eq_trans (length_map _ _) hb))) _).
    exact (fequal2 appN (sym hP) e1).
  - intros w w' hv Z γ k t hb. destruct (fview kn mdecl k (strip_up t)) as [l|] eqn:hf; [|discriminate].
    exact (fequal (fun l => Z (cX (pc l)))
      (map_IR kn mdecl _ _ _ _ k l γ γ (IR_vagree gb kn mdecl hgb w w' hv) (fview_free kn mdecl k _ l hf) (fun _ _ => eqS_refl _))).
  - intros w Z γ k t hb. destruct (fview kn mdecl k (strip_up t)) as [l|] eqn:hf; [|discriminate].
    exact (fequal (fun l => Z (cX (pc l)))
      (map_IR kn mdecl _ _ _ _ k l γ γ (IR_wa gb kn mdecl hgb w) (fview_free kn mdecl k _ l hf) (fun _ _ => eqS_refl _))).
Qed.

Section Or.
Context (b1 b2 : nat -> term -> bool)
  (F1 F2 : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet)
  (A1 A2 : valuation -> nat -> term -> ZFSet) (B1 B2 : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet)
  (g1 g2 : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet).
Definition okb k t := if b1 k t then true else b2 k t.
Definition okF w Z γ k t := if b1 k t then F1 w Z γ k t else F2 w Z γ k t.
Definition okA w k t := if b1 k t then A1 w k t else A2 w k t.
Definition okB w γ k t := if b1 k t then B1 w γ k t else B2 w γ k t.
Definition okg w γ k t := if b1 k t then g1 w γ k t else g2 w γ k t.

Lemma ok_ok H nw : fkind_ok gb kn mdecl upc H nw b1 F1 A1 B1 g1 -> fkind_ok gb kn mdecl upc H nw b2 F2 A2 B2 g2 ->
  fkind_ok gb kn mdecl upc H nw okb okF okA okB okg.
Proof.
  intros h1 h2. split; unfold okb, okF, okA, okB, okg.
  - intros w hw γ k t hb. destruct (b1 k t) eqn:e; [exact (ko_acc h1 w hw γ k t e)|exact (ko_acc h2 w hw γ k t hb)].
  - intros w Z γ k t hw hZ hb. destruct (b1 k t) eqn:e; [exact (ko_small h1 w Z γ k t hw hZ e)|exact (ko_small h2 w Z γ k t hw hZ hb)].
  - intros w k t hw hb. destruct (b1 k t) eqn:e; [exact (ko_A h1 w k t hw e)|exact (ko_A h2 w k t hw hb)].
  - intros R w Pv Z hX k t γ γ' hb. destruct (b1 k t) eqn:e; [exact (ko_ag h1 R w Pv Z hX k t γ γ' e)|exact (ko_ag h2 R w Pv Z hX k t γ γ' hb)].
  - intros w w' hv Z γ k t hb. destruct (b1 k t) eqn:e; [exact (ko_v h1 w w' hv Z γ k t e)|exact (ko_v h2 w w' hv Z γ k t hb)].
  - intros w Z γ k t hb. destruct (b1 k t) eqn:e; [exact (ko_wa h1 w Z γ k t e)|exact (ko_wa h2 w Z γ k t hb)].
Qed.
End Or.

(** The binders of the abstraction passed to a container, interpreted. *)
Fixpoint lamsI (w : valuation) (γ : nat -> ZFSet) (bs : list lbind) (f : (nat -> ZFSet) -> ZFSet) : ZFSet :=
  match bs with
  | [] => f γ
  | (_, _, _, D, _) :: bs => lam (interp gb w γ D) (fun a => lamsI w (scons a γ) bs f)
  end.

Fixpoint lams_ft (k : nat) (bs : list lbind) : bool :=
  match bs with [] => true | (_, _, _, D, _) :: bs => free_t kn mdecl k D && lams_ft (S k) bs end.

Lemma lamsI_IR w w' (hIR : IR kn mdecl gb w gb w') γ bs k f f' : lams_ft k bs ->
  (forall γ1, f γ1 ≡ f' γ1) -> lamsI w γ bs f ≡ lamsI w' γ bs f'.
Proof.
  induction bs as [|[[[[na sA] sB] D] Bt] bs IH] in γ, k |- *; cbn; intros hb hf; [exact (hf γ)|].
  apply andb_prop in hb as [hD hb].
  apply lam_ext; [exact (hIR k D γ γ hD (fun _ _ => eqS_refl _))|]. intros a _. exact (IH _ _ hb hf).
Qed.

Lemma lamsI_gV R w γ γ' bs b k K (F : (nat -> ZFSet) -> ZFSet) : k + #|bs| = K ->
  lams_ft k bs -> Forall (lbind_ok kn) bs -> (forall i, (i =? k) = false -> γ i ≡ γ' i) ->
  (forall γ1 γ1', (forall i, (i =? K) = false -> γ1 i ≡ γ1' i) -> γ1' K ≡ γ' k ->
     F γ1 ≡ interp (gV gb kn mdecl R) w γ1' b) ->
  lamsI w γ bs F ≡ interp (gV gb kn mdecl R) w γ' (lams bs b).
Proof.
  revert k γ γ'; induction bs as [|[[[[na sA] sB] D] Bt] bs IH]; intros k γ γ'; cbn; intros eK hb hok hd hF.
  - rw Nat.add_0_r in eK. subst K. exact (hF γ γ' hd (eqS_refl _)).
  - apply andb_prop in hb as [hD hb]. destruct (Forall_inv hok) as [hs _]. rewrite hs.
    apply lam_ext; [exact (IR_gV gb kn mdecl R w k D γ γ' hD hd)|]. intros a _.
    refine (IH (S k) (scons a γ) (scons a γ') ltac:(cbn in eK; lia) hb (Forall_inv_tail hok) _ _).
    + intros [|i] hi; cbn; [reflexivity|exact (hd i hi)].
    + intros γ1 γ1' h1 h2. exact (hF γ1 γ1' h1 h2).
Qed.

Lemma lamsI_lamN w γ bs Es f : Forall (lbind_ok kn) bs -> doms_eq g0 w γ bs Es ->
  lamsI w γ bs f ≡ lamN Es (fun l => f (pushs l γ)).
Proof.
  induction bs as [|[[[[na sA] sB] D] Bt] bs IH] in γ, Es |- *; destruct Es as [|E Es]; cbn;
    intros hok h; [reflexivity|destruct h|destruct h|].
  destruct h as [eD h]. destruct (Forall_inv hok) as [_ hD].
  apply lam_ext; [|intros a _; exact (IH (scons a γ) Es (Forall_inv_tail hok) (h a))].
  refine (trans _ eD).
  exact (interp_genv_noocc gb g0 w D γ kn (fun _ _ _ => eqS_refl _) (genv_agree_sym _ _ _ (base_agree_ne g0 kn mdecl)) hD).
Qed.

(** *** Lifting a kind through a registered container *)
Section Lift.
Context (cs : list centry) (G : valuation -> Prop) (hGc : gclosed G) (hcs : cont_env G g0 cs)
  (s0 : sort) (φ : UnivConstraintSet.t) (hGφ : forall w, G w -> satisfies w φ).
Context (ib : nat -> term -> bool) (iF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet)
  (iA : valuation -> nat -> term -> ZFSet) (iB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet)
  (ig : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet).

Definition lpred (k : nat) (ic : inductive) (uc : Instance.t) (args : list term) (c : centry) : bool :=
  if contb_atP kn s0 φ (fun b => ib (k + #|ce_doms c|) b) c ic uc args then
  if forallb (free_t kn mdecl k) (firstn c.(ce_p1) args) then
  if forallb (free_t kn mdecl k) (skipn (S c.(ce_p1)) args) then
  if subst_instance ai uc == uc then
  match strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) with
  | Some (bs, _) => lams_ft k bs | None => false end
  else false else false else false else false.

Definition lkb (k : nat) (t : term) : bool :=
  match strip_up t with
  | tInd ic uc args => match ce_lookupP (lpred k ic uc args) cs ic with Some _ => true | None => false end
  | _ => false end.

Definition lkF (w : valuation) (Z : ZFSet -> ZFSet) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet :=
  match strip_up t with
  | tInd ic uc args =>
    match ce_lookupP (lpred k ic uc args) cs ic with
    | Some c =>
      match strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) with
      | Some (bs, b) => gb.(g_ind) ic uc w (map (interp gb w γ) (firstn c.(ce_p1) args) ++
          lamsI w γ bs (fun γ1 => iF w Z γ1 (k + #|ce_doms c|) b) :: map (interp gb w γ) (skipn (S c.(ce_p1)) args))
      | None => ∅ end
    | None => ∅ end
  | _ => ∅ end.

Definition lkA (w : valuation) (k : nat) (t : term) : ZFSet :=
  match strip_up t with
  | tInd ic uc args =>
    match ce_getP (lpred k ic uc args) G g0 cs hcs ic with
    | Some (existT c co) =>
      match strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) with
      | Some (bs, b) => cg_A (co_cc co ic.(inductive_ind) uc w) ⨯ iA w (k + #|ce_doms c|) b
      | None => ∅ end
    | None => ∅ end
  | _ => ∅ end.

Definition lkB (w : valuation) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet -> ZFSet :=
  match strip_up t with
  | tInd ic uc args =>
    match ce_getP (lpred k ic uc args) G g0 cs hcs ic with
    | Some (existT c co) =>
      match strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) with
      | Some (bs, b) => cg_compB (co_cc co ic.(inductive_ind) uc w)
          (map (interp g0 w γ) (firstn c.(ce_p1) args ++ skipn (S c.(ce_p1)) args))
          (fun c' => iB w (pushs (dec #|ce_doms c| c') γ) (k + #|ce_doms c|) b)
          (fun c' => ig w (pushs (dec #|ce_doms c| c') γ) (k + #|ce_doms c|) b)
      | None => fun _ => ∅ end
    | None => fun _ => ∅ end
  | _ => fun _ => ∅ end.

Definition lkg (w : valuation) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet -> ZFSet -> ZFSet :=
  match strip_up t with
  | tInd ic uc args =>
    match ce_getP (lpred k ic uc args) G g0 cs hcs ic with
    | Some (existT c co) =>
      match strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) with
      | Some (bs, b) => cg_compG (co_cc co ic.(inductive_ind) uc w)
          (map (interp g0 w γ) (firstn c.(ce_p1) args ++ skipn (S c.(ce_p1)) args))
          (fun c' => iB w (pushs (dec #|ce_doms c| c') γ) (k + #|ce_doms c|) b)
          (fun c' => ig w (pushs (dec #|ce_doms c| c') γ) (k + #|ce_doms c|) b)
      | None => fun _ _ => ∅ end
    | None => fun _ _ => ∅ end
  | _ => fun _ _ => ∅ end.

Lemma strip_lams_len n t bs b : strip_lams n t = Some (bs, b) -> #|bs| = n.
Proof.
  induction n as [|n IH] in t, bs, b |- *; cbn; [now intros [= <- <-]|].
  destruct t; try discriminate. destruct (strip_lams n t3) as [[bs' b']|] eqn:e; [|discriminate].
  intros [= <- <-]. cbn. now rw (IH _ _ _ e).
Qed.

Lemma app_cons_eq (a a' b b' : list ZFSet) x x' : a ≡ a' -> x ≡ x' -> b ≡ b' -> a ++ x :: b ≡ a' ++ x' :: b'.
Proof.
  intros ha hx hb. exact (trans (fequal (fun a => a ++ x :: b) ha)
    (trans (fequal (fun x => a' ++ x :: b) hx) (fequal (fun b => a' ++ x' :: b) hb))).
Qed.

Lemma map_split (f : term -> ZFSet) args p b' : p < #|args| -> nth p args (tRel 0) = b' ->
  map f args = map f (firstn p args) ++ f b' :: map f (skipn (S p) args).
Proof.
  intros hp e. rw -e.
  transitivity (map f (firstn p args ++ nth p args (tRel 0) :: skipn (S p) args));
    [now rewrite (split_nth p args (tRel 0) hp)|now rewrite map_app].
Qed.

Lemma map_noocc w γ l : forallb (no_ind_occ kn) l -> map (interp g0 w γ) l ≡ map (interp gb w γ) l.
Proof.
  induction l as [|t l IH]; cbn; [reflexivity|]. intros h. apply andb_prop in h as [h1 h2].
  exact (fequal2 (fun x y => x :: y)
    (interp_genv_noocc g0 gb w t γ kn (fun _ _ _ => eqS_refl _) (base_agree_ne g0 kn mdecl) h1) (IH h2)).
Qed.

Lemma kn_ne_neg (k' : kername) : (k' == kn) = false -> negb (kn == k') = true.
Proof. intros h. destruct (eqb_spec kn k') as [->|]; [now rw eqb_refl in h|reflexivity]. Qed.

Lemma lpred_parts k ic uc args c : lpred k ic uc args c ->
  contb_atP kn s0 φ (fun b => ib (k + #|ce_doms c|) b) c ic uc args *
  forallb (free_t kn mdecl k) (firstn c.(ce_p1) args) * forallb (free_t kn mdecl k) (skipn (S c.(ce_p1)) args) *
  (subst_instance ai uc = uc) *
  (forall bs b, strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b) -> lams_ft k bs).
Proof.
  unfold lpred. intros h.
  destruct (contb_atP _ _ _ _ _ _ _ _); [|discriminate].
  destruct (forallb _ (firstn _ _)) eqn:e1; [|discriminate].
  destruct (forallb _ (skipn _ _)) eqn:e2; [|discriminate].
  destruct (eqb_spec (subst_instance ai uc) uc) as [e3|]; [|discriminate].
  repeat split; try reflexivity; try assumption.
  intros bs b hst. rw hst in h. exact h.
Qed.

Context (hi : fkind_ok gb kn mdecl upc G (fun w => lvl w s0) ib iF iA iB ig).

Lemma lkb_inv k t : lkb k t = true -> exists j0 uc args c bs b,
  strip_up t = tInd (mkInd c.(ce_kn) j0) uc args /\
  ce_lookupP (lpred k (mkInd c.(ce_kn) j0) uc args) cs (mkInd c.(ce_kn) j0) = Some c /\
  strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b) /\ lpred k (mkInd c.(ce_kn) j0) uc args c.
Proof.
  unfold lkb. destruct (strip_up t) as [| | | | | | | | | | [ick j0] uc args | | | | | | | | |] eqn:hs; try discriminate.
  destruct (ce_lookupP _ cs _) as [c|] eqn:hl; [|discriminate]. intros _.
  destruct (ce_lookupP_kn _ _ _ _ hl) as [hkn hp]. cbn in hkn. subst ick.
  have hc := fst (fst (fst (fst (lpred_parts _ _ _ _ _ hp)))).
  destruct (strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0))) as [[bs b]|] eqn:hst.
  - exists j0, uc, args, c, bs, b. now repeat split.
  - exfalso. unfold contb_atP in hc. rw hst in hc.
    repeat match type of hc with context [if ?x then _ else _] => destruct x end; discriminate.
Qed.

Section Pt.
Context (w : valuation) (γ : nat -> ZFSet) (k : nat) (j0 : nat) (uc : Instance.t) (args : list term)
  (c : centry) (co : cont_ok G g0 c) (bs : list lbind) (b : term)
  (hst : strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b))
  (hp : lpred k (mkInd c.(ce_kn) j0) uc args c).

Let K := k + #|ce_doms c|.
Let hc := fst (fst (fst (fst (lpred_parts _ _ _ _ _ hp)))).
Let l1 := firstn c.(ce_p1) args.
Let l2 := skipn (S c.(ce_p1)) args.
Let idx := map (interp g0 w γ) (l1 ++ l2).
Let Ds := famDs (co_g co) c.(ce_md) c.(ce_p1) c.(ce_s0) (subst_instance_valuation uc w).

Lemma lk_ib : ib K b = true.
Proof. destruct (cfb_parts kn s0 φ j0 uc args c bs b _ hst hc) as [? ? ? ? ? hb ?]. exact hb. Qed.

Lemma lk_eq Z : g0.(g_ind) (mkInd c.(ce_kn) j0) uc w
    (mkfamN c.(ce_p1) Ds enc (fun c' => iF w Z (pushs (dec #|ce_doms c| c') γ) K b) idx) ≡
  gb.(g_ind) (mkInd c.(ce_kn) j0) uc w (map (interp gb w γ) l1 ++
    lamsI w γ bs (fun γ1 => iF w Z γ1 K b) :: map (interp gb w γ) l2).
Proof.
  destruct (cfb_parts kn s0 φ j0 uc args c bs b _ hst hc) as [hlt hic hl1 hl2 ? hb hd].
  apply fequal. unfold mkfamN.
  have hlen := cfb_len g0 kn G s0 φ w γ j0 uc args c co bs b _ hst hc.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) c.(ce_p1)) as [h1 h2];
    [rw length_map; exact (eq_sym hlen)|].
  have e : idx = map (interp g0 w γ) l1 ++ map (interp g0 w γ) l2 by (apply map_app).
  apply app_cons_eq.
  - rw e h1. exact (map_noocc w γ l1 hl1).
  - refine (sym (trans (lamsI_lamN w γ bs (Ds idx) _ (domsb_ok kn 0 _ bs _ hd)
      (cfb_eD g0 kn G s0 φ hg0 w γ j0 uc args c co bs b _ hst hc)) _)).
    apply lamN_ext. intros l hl.
    exact (fequal (fun l => iF w Z (pushs l γ) K b) (sym (cfb_hpk g0 G w γ uc args c co l hl))).
  - rw e h2. exact (map_noocc w γ l2 hl2).
Qed.
End Pt.

Lemma gok_ind g : genv_ok g -> forall ind u1 u2 v1 v2 args, inst_agree u1 u2 v1 v2 ->
  g.(g_ind) ind u1 v1 args ≡ g.(g_ind) ind u2 v2 args.
Proof. intros [_ [h _]]. exact h. Qed.

Lemma lk_ok : fkind_ok gb kn mdecl upc G (fun w => lvl w s0) lkb lkF lkA lkB lkg.
Proof.
  split.
  - intros w hw γ k t hb. destruct (lkb_inv k t hb) as [j0 [uc [args [c [bs [b [hs [hl [hst hp]]]]]]]]].
    destruct (ce_getP_lookupP _ G g0 cs hcs _ c hl) as [co hco].
    unfold lkF, lkA, lkB, lkg. rw hs hl hco. cbn [inductive_ind]. rw hst.
    have hc := fst (fst (fst (fst (lpred_parts _ _ _ _ _ hp)))).
    have hlv := cfb_lvl kn G s0 φ hGφ w j0 uc args c bs b _ hw hst hc.
    have hq := cfb_q kn G hGc s0 φ hGφ w j0 uc args c bs b _ hw hst hc.
    have hib := lk_ib k j0 uc args c bs b hst hp.
    apply (AccR_cast _ _ _ _ _ _ hlv).
    refine (AccR_ext_T _ _ _ _ _ _ _ (ccomp_comp (ccomp_at (co_cc co j0 uc w) hq) _
      (fun Z c' => iF w Z (pushs (dec #|ce_doms c| c') γ) (k + #|ce_doms c|) b) _ _ _
      (fun Z hZ c' => small_cast _ _ _ (eq_sym hlv)
         (ko_small hi w Z _ _ b hw (TSp_cast _ _ _ (eq_sym hlv) hZ) hib))
      (fun c' => AccR_cast _ _ _ _ _ _ (eq_sym hlv) (ko_acc hi w hw _ _ b hib)))).
    intros Z _. exact (lk_eq w γ k j0 uc args c co bs b hst hp Z).
  - intros w Z γ k t hw hZ hb. destruct (lkb_inv k t hb) as [j0 [uc [args [c [bs [b [hs [hl [hst hp]]]]]]]]].
    destruct (ce_getP_lookupP _ G g0 cs hcs _ c hl) as [co hco].
    unfold lkF. rw hs hl hst.
    have hc := fst (fst (fst (fst (lpred_parts _ _ _ _ _ hp)))).
    have hlv := cfb_lvl kn G s0 φ hGφ w j0 uc args c bs b _ hw hst hc.
    have hq := cfb_q kn G hGc s0 φ hGφ w j0 uc args c bs b _ hw hst hc.
    have hib := lk_ib k j0 uc args c bs b hst hp.
    apply (small_cast _ _ _ hlv).
    refine (transpS (fun A => A ∈ 𝕍 _) (lk_eq w γ k j0 uc args c co bs b hst hp Z) _).
    exact (cc_small (ccomp_at (co_cc co j0 uc w) hq) _ _
      (fun c' => small_cast _ _ _ (eq_sym hlv) (ko_small hi w Z _ _ b hw hZ hib))).
  - intros w k t hw hb. destruct (lkb_inv k t hb) as [j0 [uc [args [c [bs [b [hs [hl [hst hp]]]]]]]]].
    destruct (ce_getP_lookupP _ G g0 cs hcs _ c hl) as [co hco].
    unfold lkA. rw hs hco. cbn [inductive_ind]. rw hst.
    have hc := fst (fst (fst (fst (lpred_parts _ _ _ _ _ hp)))).
    have hlv := cfb_lvl kn G s0 φ hGφ w j0 uc args c bs b _ hw hst hc.
    have hq := cfb_q kn G hGc s0 φ hGφ w j0 uc args c bs b _ hw hst hc.
    have hib := lk_ib k j0 uc args c bs b hst hp.
    apply setProd_typing; [exact (small_cast _ _ _ hlv (cg_hA _ hq))|exact (ko_A hi w _ b hw hib)].
  - intros R w Pv Z hX k t γ γ' hb hd hP. destruct (lkb_inv k t hb) as [j0 [uc [args [c [bs [b [hs [hl [hst hp]]]]]]]]].
    destruct (lpred_parts _ _ _ _ _ hp) as [[[[hc hf1] hf2] _] hft].
    destruct (cfb_parts kn s0 φ j0 uc args c bs b _ hst hc) as [hlt hic hl1 hl2 ? hib hdm].
    unfold lkF. rw hs hl hst.
    rw -(interp_strip_up0 (gV gb kn mdecl R) w γ' t). rw hs. cbn [interp].
    destruct (gV_gb_agree gb kn mdecl R) as [_ [hgi _]].
    refine (trans _ (sym (hgi (mkInd c.(ce_kn) j0) uc w _ (kn_ne_neg _ hic)))). apply fequal.
    rw (map_split (interp (gV gb kn mdecl R) w γ') args c.(ce_p1) (lams bs b) hlt (strip_lams_spec _ _ _ _ hst)).
    apply app_cons_eq.
    + exact (map_IR kn mdecl _ _ _ _ k _ γ γ' (IR_gV gb kn mdecl R w) hf1 hd).
    + refine (lamsI_gV R w γ γ' bs b k (k + #|ce_doms c|) _ _ (hft bs b hst) (domsb_ok kn 0 _ bs _ hdm) hd _).
      * rw (strip_lams_len _ _ _ _ hst). reflexivity.
      * intros γ1 γ1' h1 h2. exact (ko_ag hi R w Pv Z hX _ b γ1 γ1' hib h1 (trans h2 hP)).
    + exact (map_IR kn mdecl _ _ _ _ k _ γ γ' (IR_gV gb kn mdecl R w) hf2 hd).
  - intros w w' hv Z γ k t hb. destruct (lkb_inv k t hb) as [j0 [uc [args [c [bs [b [hs [hl [hst hp]]]]]]]]].
    destruct (lpred_parts _ _ _ _ _ hp) as [[[[hc hf1] hf2] _] hft].
    destruct (cfb_parts kn s0 φ j0 uc args c bs b _ hst hc) as [? ? ? ? ? hib ?].
    unfold lkF. rw hs hl hst.
    have hgi := gok_ind gb hgb.
    refine (trans (hgi _ uc uc w w' _ (inst_agree_vagree w w' uc hv)) _). apply fequal.
    have hIR := IR_vagree gb kn mdecl hgb w w' hv.
    apply app_cons_eq.
    + exact (map_IR kn mdecl _ _ _ _ k _ γ γ (IR_vagree gb kn mdecl hgb w w' hv) hf1 (fun _ _ => eqS_refl _)).
    + exact (lamsI_IR w w' (IR_vagree gb kn mdecl hgb w w' hv) γ bs k _ _ (hft bs b hst)
        (fun γ1 => ko_v hi w w' hv Z γ1 _ b hib)).
    + exact (map_IR kn mdecl _ _ _ _ k _ γ γ (IR_vagree gb kn mdecl hgb w w' hv) hf2 (fun _ _ => eqS_refl _)).
  - intros w Z γ k t hb. destruct (lkb_inv k t hb) as [j0 [uc [args [c [bs [b [hs [hl [hst hp]]]]]]]]].
    destruct (lpred_parts _ _ _ _ _ hp) as [[[[hc hf1] hf2] hu] hft].
    destruct (cfb_parts kn s0 φ j0 uc args c bs b _ hst hc) as [? ? ? ? ? hib ?].
    unfold lkF. rw hs hl hst.
    have ha := inst_agree_subst_instance ai uc w. rw hu in ha.
    have hgi := gok_ind gb hgb.
    refine (trans (sym (hgi _ uc uc w (subst_instance_valuation ai w) _ ha)) _). apply fequal.
    apply app_cons_eq.
    + exact (map_IR kn mdecl _ _ _ _ k _ γ γ (IR_wa gb kn mdecl hgb w) hf1 (fun _ _ => eqS_refl _)).
    + exact (lamsI_IR _ _ (IR_wa gb kn mdecl hgb w) γ bs k _ _ (hft bs b hst) (fun γ1 => ko_wa hi w Z γ1 _ b hib)).
    + exact (map_IR kn mdecl _ _ _ _ k _ γ γ (IR_wa gb kn mdecl hgb w) hf2 (fun _ _ => eqS_refl _)).
Qed.

End Lift.
End CKind.


Definition regfs (xo : option UnivConstraintSet.t) rest cs kn s0 : term -> bool :=
  match xo with
  | None => fun t => fsmallb (ce_okb cs s0) t
  (* Run 264: [φ] itself is tried before its closure [clos_cs φ s0] (a
     superset; the closure is only computed for the fields [φ] does not
     decide), lazily under [vm_compute]. *)
  | Some φ => fun t =>
      if fsmallb (ce_okb cs s0) t then true else
      if fsmall2b kn cs s0 φ (bf_of rest) (fun c => cst_find c rest) t then true else
      fsmall2b kn cs s0 (clos_cs φ s0) (bf_of rest) (fun c => cst_find c rest) t
  end.

(** The leaf check of the telescope-typed parameters (run 264): [s <= s0]
    syntactically, then under [φ], then under its closure. *)
Definition regleb (xo : option UnivConstraintSet.t) s0 (s : sort) : bool :=
  if lvl_leb s s0 then true else
  match xo with
  | None => false
  | Some φ => if lvl_leqcb φ s s0 then true else lvl_leqcb (clos_cs φ s0) s s0
  end.

(** Run 266: the container-field kind of the registration: a container
    applied to the family (directly, or through one more container),
    decided under [φ] only. *)
Definition regkb xo cs kn mdecl p1 s0 : nat -> term -> bool :=
  match xo with
  | None => fun _ _ => false
  | Some φ => let m := famm mdecl p1 s0 in
      lkb kn mdecl cs s0 φ (okb (bkb kn mdecl m) (lkb kn mdecl cs s0 φ (bkb kn mdecl m)))
  end.

Section RegKind.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (cs : list centry) (G : valuation -> Prop)
  (hGc : gclosed G) (hcs : cont_env G g0 cs) (s0 : sort) (φ : UnivConstraintSet.t)
  (hGφ : forall w, G w -> satisfies w φ) (m : nat).

Let b0 := bkb kn mdecl m.
Let F0 := bkF g0 kn mdecl enc.
Let g0' := bkg g0 kn mdecl enc.
Let b1 := lkb kn mdecl cs s0 φ b0.
Definition rkF := lkF g0 kn mdecl cs s0 φ (okb b0 b1) (okF b0 F0 (lkF g0 kn mdecl cs s0 φ b0 F0)).
Definition rkA := lkA g0 kn mdecl cs G hcs s0 φ (okb b0 b1) (okA b0 bkA (lkA g0 kn mdecl cs G hcs s0 φ b0 bkA)).
Definition rkB := lkB g0 kn mdecl cs G hcs s0 φ (okb b0 b1) (okB b0 bkB (lkB g0 kn mdecl cs G hcs s0 φ b0 bkB g0'))
  (okg b0 g0' (lkg g0 kn mdecl cs G hcs s0 φ b0 bkB g0')).
Definition rkg := lkg g0 kn mdecl cs G hcs s0 φ (okb b0 b1) (okB b0 bkB (lkB g0 kn mdecl cs G hcs s0 φ b0 bkB g0'))
  (okg b0 g0' (lkg g0 kn mdecl cs G hcs s0 φ b0 bkB g0')).

Lemma rk_hpc : forall vs, #|vs| = m -> dec m (enc vs) ≡ vs.
Proof. intros vs <-. exact (dec_enc vs). Qed.

Lemma rk_ok (hg0 : genv_ok g0) : fkind_ok (block_base g0 kn mdecl) kn mdecl (dec m) G (fun w => lvl w s0)
  (lkb kn mdecl cs s0 φ (okb b0 b1)) rkF rkA rkB rkg.
Proof.
  have h0 := bk_ok g0 hg0 kn mdecl m enc (dec m) rk_hpc G (fun w => lvl w s0).
  exact (lk_ok g0 hg0 kn mdecl (dec m) cs G hGc hcs s0 φ hGφ _ _ _ _ _
    (ok_ok g0 kn mdecl (dec m) _ _ _ _ _ _ _ _ _ _ G _ h0
      (lk_ok g0 hg0 kn mdecl (dec m) cs G hGc hcs s0 φ hGφ _ _ _ _ _ h0))).
Qed.
End RegKind.

Definition reg_okb xo rest cs kn mdecl p1 nq s0 : bool :=
  if famc_okgb kn mdecl p1 nq (regfs xo rest cs kn s0) s0 (regleb xo s0) (regkb xo cs kn mdecl p1 s0)
  then forallb (wfm (fun c => negb (kn == c)) p1) (ce_doms (mkCE kn mdecl p1 nq s0)) else false.

Fixpoint reg_find xo rest cs kn mdecl s0 (n p1 : nat) : option centry :=
  match n with
  | 0 => None
  | S n => if reg_okb xo rest cs kn mdecl p1 (mdecl.(ind_npars) - S p1) s0
           then Some (mkCE kn mdecl p1 (mdecl.(ind_npars) - S p1) s0)
           else reg_find xo rest cs kn mdecl s0 n (S p1)
  end.

(** Run 266: every family position at which the block registers, in
    increasing order (the first one is [reg_find]'s). *)
Fixpoint reg_all xo rest cs kn mdecl s0 (n p1 : nat) : list centry :=
  match n with
  | 0 => []
  | S n => if reg_okb xo rest cs kn mdecl p1 (mdecl.(ind_npars) - S p1) s0
           then mkCE kn mdecl p1 (mdecl.(ind_npars) - S p1) s0 :: reg_all xo rest cs kn mdecl s0 n (S p1)
           else reg_all xo rest cs kn mdecl s0 n (S p1)
  end.

Lemma reg_all_spec xo rest cs kn mdecl s0 n p1 c : In c (reg_all xo rest cs kn mdecl s0 n p1) ->
  c = mkCE kn mdecl c.(ce_p1) c.(ce_nq) c.(ce_s0) /\ reg_okb xo rest cs kn mdecl c.(ce_p1) c.(ce_nq) c.(ce_s0).
Proof.
  induction n as [|n IH] in p1 |- *; cbn; [intros []|].
  case: ifP => h.
  - intros [e|hin]; [subst c; split; [reflexivity|exact h]|exact (IH _ hin)].
  - apply IH.
Qed.

Definition blk_sort (mdecl : mutual_inductive_body) : Sort.t :=
  match mdecl.(ind_bodies) with idecl :: _ => idecl.(ind_sort) | [] => Sort.type0 end.

Definition reg_ofx xo rest cs kn mdecl : option centry :=
  reg_find xo rest cs kn mdecl (blk_sort mdecl) mdecl.(ind_npars) 0.

Definition reg_allx xo rest cs kn mdecl : list centry :=
  reg_all xo rest cs kn mdecl (blk_sort mdecl) mdecl.(ind_npars) 0.

Lemma reg_find_spec xo rest cs kn mdecl s0 n p1 c : reg_find xo rest cs kn mdecl s0 n p1 = Some c ->
  c = mkCE kn mdecl c.(ce_p1) c.(ce_nq) c.(ce_s0) /\ reg_okb xo rest cs kn mdecl c.(ce_p1) c.(ce_nq) c.(ce_s0).
Proof.
  induction n as [|n IH] in p1 |- *; cbn; [discriminate|].
  case: ifP => h.
  - intros e. injection e. intros ec. subst c. split; [reflexivity|exact h].
  - apply IH.
Qed.

Fixpoint cs_ofx (xo : option UnivConstraintSet.t) (decls : global_declarations) : list centry :=
  match decls with
  | [] => []
  | (kn, InductiveDecl mdecl) :: rest =>
      let cs := cs_ofx xo rest in reg_allx xo rest cs kn mdecl ++ cs
  | (_, ConstantDecl _) :: rest => cs_ofx xo rest
  end.

Fixpoint cont_okbx (xo : option UnivConstraintSet.t) (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (kn, _) :: rest => forallb (ce_freshb kn) (cs_ofx xo rest) && cont_okbx xo rest
  end.

(** The run-262 registration. *)
Definition reg_of cs kn mdecl : option centry := reg_ofx None [] cs kn mdecl.
Definition cs_of (decls : global_declarations) : list centry := cs_ofx None decls.
Definition cont_okb (decls : global_declarations) : bool := cont_okbx None decls.

Lemma reg_doms_agree xo rest cs kn mdecl p1 nq s0 v γ d :
  reg_okb xo rest cs kn mdecl p1 nq s0 -> In d (ce_doms (mkCE kn mdecl p1 nq s0)) ->
  interp (genv_of ((kn, InductiveDecl mdecl) :: rest)) v γ d ≡ interp (block_base (genv_of rest) kn mdecl) v γ d.
Proof.
  intros hb hin. apply andb_prop in hb as [_ hw].
  have hd := proj1 (forallb_forall _ _) hw _ hin.
  exact (trans (sym (interp_genv _ _ v _ d γ _ hd (step_agree_ne (genv_of rest) kn (InductiveDecl mdecl))))
    (interp_genv _ _ v _ d γ _ hd (base_agree_ne (genv_of rest) kn mdecl))).
Qed.

Lemma reg_parts xo rest cs kn mdecl p1 nq s0 : reg_okb xo rest cs kn mdecl p1 nq s0 ->
  famc_okgb kn mdecl p1 nq (regfs xo rest cs kn s0) s0 (regleb xo s0) (regkb xo cs kn mdecl p1 s0).
Proof. intros hb. apply andb_prop in hb as [hb _]. exact hb. Qed.

(** What the environment check needs of the earlier declarations, on a
    guard set [G]. *)
Definition orc_ok (G : valuation -> Prop) (rest : global_declarations) : SProp :=
  (forall kn' md j idecl u w args, bf_of rest kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl -> bsmallb md idecl -> G w ->
     (genv_of rest).(g_ind) (mkInd kn' j) u w args ∈ 𝕍 (lvl (subst_instance_valuation u w) idecl.(ind_sort))) ∧
  (forall c cb u w γ, cst_find c rest = Some cb -> cokb cb u -> G w ->
     (genv_of rest).(g_const) c u w ∈ interp (genv_of rest) w γ (subst_instance u cb.(cst_type))).

Definition tails_ok (xo : option UnivConstraintSet.t) (G : valuation -> Prop) (decls : global_declarations) : SProp :=
  forall k, xo <> None -> orc_ok G (skipn (S k) decls).

(** The constraints of the check hold on the guard set. *)
Definition cons_ok (xo : option UnivConstraintSet.t) (G : valuation -> Prop) : Prop :=
  forall φ, xo = Some φ -> forall w, G w -> satisfies w φ.

Lemma regleb_sound xo G (hφ : cons_ok xo G) s0 : forall w s, G w -> regleb xo s0 s -> lvl w s <= lvl w s0.
Proof.
  intros w s hw. unfold regleb. destruct (lvl_leb s s0) eqn:e; [intros _; exact (lvl_leb_le w s s0 e)|].
  destruct xo as [φ|]; [|discriminate].
  destruct (lvl_leqcb φ s s0) eqn:e1; intros h.
  - exact (lvl_leqcb_spec φ s s0 e1 w (hφ φ eq_refl w hw)).
  - exact (lvl_leqcb_spec _ s s0 h w (clos_cs_sat w φ s0 (hφ φ eq_refl w hw))).
Qed.

Lemma regfs_sound xo G (hGc : gclosed G) rest (hcs : cont_env G (genv_of rest) (cs_ofx xo rest)) kn mdecl s0
  (hf : forallb (ce_freshb kn) (cs_ofx xo rest)) (hφ : cons_ok xo G) (ho : xo <> None -> orc_ok G rest) :
  fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) G (regfs xo rest (cs_ofx xo rest) kn s0).
Proof.
  assert (h1 : fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) G (fsmallb (ce_okb (cs_ofx xo rest) s0))).
  { apply fsmallb_fs_soundG. intros w hw ind u args h _.
    exact (ce_ok_small G (genv_of rest) (cs_ofx xo rest) hcs s0 ind u w args (proj2 hGc u w hw) h). }
  destruct xo as [φ|]; [|exact h1].
  assert (h2 : forall ph, (forall w, G w -> satisfies w ph) -> fs_sound (block_base (genv_of rest) kn mdecl)
      (fun w => lvl w s0) G (fsmall2b kn (cs_ofx (Some φ) rest) s0 ph (bf_of rest) (fun c => cst_find c rest))).
  { intros ph hph w γ t hw h hγ. destruct (ho ltac:(discriminate)) as [hbs hcd].
    pose proof (cont_env_transp G (genv_of rest) (block_base (genv_of rest) kn mdecl) kn
                  (base_agree_ne (genv_of rest) kn mdecl) _ hf hcs) as hcs0.
    have hg0 := block_base_ok _ kn mdecl (genv_of_ok rest).
    assert (hcf : forall c cb u w γ, cst_find c rest = Some cb -> cokb cb u -> no_ind_occ kn (subst_instance u cb.(cst_type)) ->
        G w -> (block_base (genv_of rest) kn mdecl).(g_const) c u w ∈
          interp (block_base (genv_of rest) kn mdecl) w γ (subst_instance u cb.(cst_type))).
    { intros c cb u w' γ' hc hk hn hw'.
      destruct (interp_genv_noocc_box (genv_of rest) (block_base (genv_of rest) kn mdecl) w'
                  (subst_instance u cb.(cst_type)) kn (fun _ _ _ => ltac:(reflexivity))
                  (base_agree_ne (genv_of rest) kn mdecl)) as [he].
      exact (transpS (fun X => _ ∈ X) (he γ' hn) (hcd c cb u w' γ' hc hk hw')). }
    exact (fsmall2b_sound _ kn _ G hGc hcs0 s0 ph (bf_of rest) (fun c => cst_find c rest) hph
      (fun kn' md j idecl u w args => bf_of_ok rest kn' md j idecl u w args) hbs hcf w hw t γ h hγ). }
  exact (fs_sound_orb _ _ _ _ _ h1 (fs_sound_orb _ _ _ _ _ (h2 φ (hφ φ eq_refl))
    (h2 (clos_cs φ s0) (fun w' hw' => clos_cs_sat w' φ s0 (hφ φ eq_refl w' hw'))))).
Qed.

Definition reg_cont xo G (hGc : gclosed G) rest (hcs : cont_env G (genv_of rest) (cs_ofx xo rest)) kn mdecl p1 nq s0
  (hf : forallb (ce_freshb kn) (cs_ofx xo rest)) (hφ : cons_ok xo G) (ho : xo <> None -> orc_ok G rest)
  (hb : reg_okb xo rest (cs_ofx xo rest) kn mdecl p1 nq s0) :
  cont_ok G (genv_of ((kn, InductiveDecl mdecl) :: rest)) (mkCE kn mdecl p1 nq s0).
Proof.
  have hfs0 := regfs_sound xo G hGc rest hcs kn mdecl s0 hf hφ ho.
  refine {| co_g := block_base (genv_of rest) kn mdecl |}.
  - intros j u v. destruct xo as [φ|] eqn:ex.
    + exact (fam_ccompG_envg rest kn mdecl p1 nq _ s0 G hGc hfs0 _ (regleb_sound _ G hφ s0) _ (reg_parts _ _ _ _ _ _ _ _ hb) _ _ _ _
        (rk_ok (genv_of rest) kn mdecl _ G hGc hcs s0 φ (hφ φ eq_refl) _ (genv_of_ok rest)) (mkInd kn j) u v eq_refl).
    + exact (fam_ccompG_envg rest kn mdecl p1 nq _ s0 G hGc hfs0 _ (regleb_sound _ G hφ s0) _ (reg_parts _ _ _ _ _ _ _ _ hb) _ _ _ _
        (fkind_none0 _ _ _ _ _ _) (mkInd kn j) u v eq_refl).
  - intros j u w Pv idx hw. destruct xo as [φ|] eqn:ex.
    + exact (fam_small_envg rest kn mdecl p1 nq _ s0 G hGc hfs0 _ (regleb_sound _ G hφ s0) _ (reg_parts _ _ _ _ _ _ _ _ hb) _ _ _ _
        (rk_ok (genv_of rest) kn mdecl _ G hGc hcs s0 φ (hφ φ eq_refl) _ (genv_of_ok rest)) (mkInd kn j) u w Pv idx eq_refl hw).
    + exact (fam_small_envg rest kn mdecl p1 nq _ s0 G hGc hfs0 _ (regleb_sound _ G hφ s0) _ (reg_parts _ _ _ _ _ _ _ _ hb) _ _ _ _
        (fkind_none0 _ _ _ _ _ _) (mkInd kn j) u w Pv idx eq_refl hw).
  - intros v γ d hin. exact (reg_doms_agree xo rest _ kn mdecl p1 nq s0 v γ d hb hin).
Defined.

Fixpoint cont_env_app G g (l cs : list centry) : cont_env G g l -> cont_env G g cs -> cont_env G g (l ++ cs) :=
  match l with
  | [] => fun _ h => h
  | c :: l => fun hl h => (fst hl, cont_env_app G g l cs (snd hl) h)
  end.

Fixpoint cont_env_of G g (l : list centry) : (forall c, In c l -> cont_ok G g c) -> cont_env G g l :=
  match l with
  | [] => fun _ => tt
  | c :: l => fun f => (f c (in_eq c l), cont_env_of G g l (fun c' h => f c' (in_cons c c' l h)))
  end.

(** The registered containers, on a guard set on which the environment
    check of every tail is sound. *)
Fixpoint cs_envx xo G (hGc : gclosed G) (hφ : cons_ok xo G) (decls : global_declarations) :
  cont_okbx xo decls -> tails_ok xo G decls -> cont_env G (genv_of decls) (cs_ofx xo decls).
Proof.
  destruct decls as [|[kn d] rest]; [intros _ _; exact tt|].
  intros h ht. cbn in h. apply andb_prop in h as [hf hr].
  pose proof (cs_envx xo G hGc hφ rest hr (fun k => ht (S k))) as hcs.
  pose proof (cont_env_transp G (genv_of rest) (genv_of ((kn, d) :: rest)) kn
    (step_agree_ne (genv_of rest) kn d) (cs_ofx xo rest) hf hcs) as htl.
  destruct d as [cb|mdecl]; [exact htl|].
  cbn [cs_ofx]. refine (cont_env_app _ _ _ _ _ htl).
  refine (cont_env_of _ _ _ (fun c hin => _)).
  destruct (reg_all_spec _ _ _ _ _ _ _ _ _ hin) as [ec hc].
  rw ec. exact (reg_cont xo G hGc rest hcs kn mdecl _ _ _ hf hφ (ht 0) hc).
Defined.

(** The run-262 containers hold at every valuation; [cont_env_weak]
    restricts them to a guard set. *)
Definition cs_env (decls : global_declarations) (h : cont_okb decls) :
  cont_env (fun _ => True) (genv_of decls) (cs_of decls) :=
  cs_envx None (fun _ => True) gclosed_true (fun _ e => match e with eq_refl => I end) decls h
    (fun k e => match e eq_refl with end).

End ModelContKind.
