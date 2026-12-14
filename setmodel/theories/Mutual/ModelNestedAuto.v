(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContAuto ModelConstSmall ModelPCUICLemmas ModelSatClos.

(** * Run 255, T3: the nested shape of a block from booleans

    A block whose fields are free of it, its own types at the abstract
    instance, or a family container of an earlier block (an entry of
    [cont_env]) applied to a lambda nest ending in the block, has the
    [ctor_mono] and least-tuple smallness the nested shape asks
    ([qnested_ctor_mono], [qnested_lfp_small]), from the boolean
    [nested_okb] and the containers' data [cont_env].

    Not in the hot [Include] chain. *)

Module ModelNestedAuto (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelConstSmall.ModelConstSmall Z C.
Import L.
Set Default Goal Selector "!".

(** ** Universe-closed sorts and terms *)

Lemma lvl_closedu u v s : closedu_sort 0 s -> lvl (subst_instance_valuation u v) s = lvl v s.
Proof.
  intros h. unfold lvl. rw -subst_instance_sort_val'. rw (closedu_subst_instance_univ u s h). reflexivity.
Qed.

Lemma interp_closedu g w γ t : genv_ok g -> closedu 0 t ->
  interp g w γ t ≡ interp g (subst_instance_valuation [] w) γ t.
Proof.
  intros hg h. refine (trans _ (interp_subst_instance g w [] t γ hg)).
  rw (closedu_subst_instance [] t h). reflexivity.
Qed.

Lemma pushl_len l γ k : pushl l γ (#|l| + k) = γ k.
Proof.
  induction l as [|a l IH] in γ, k |- *; [reflexivity|]. cbn [pushl length].
  rw (_ : S #|l| + k = #|l| + S k); [lia|]. rw IH. reflexivity.
Qed.

Lemma pushl_rev l γ i : i < #|l| -> pushl l γ i = nth i (List.rev l) ∅.
Proof.
  induction l as [|a l IH] in γ, i |- *; cbn [pushl length List.rev]; [lia|]. intros hi.
  destruct (Nat.lt_ge_cases i #|l|) as [h|h].
  - rw (IH _ _ h). rw app_nth1; [rw List.length_rev; exact h|]. reflexivity.
  - assert (e : i = #|l| + 0) by lia. rw e. rw pushl_len. rw app_nth2; rw List.length_rev; [lia|].
    rw (_ : #|l| + 0 - #|l| = 0); [lia|]. reflexivity.
Qed.

(** ** Container entries and their data *)

Record centry := mkCE { ce_kn : kername; ce_md : mutual_inductive_body; ce_p1 : nat; ce_nq : nat; ce_s0 : sort }.

Definition ce_dP (c : centry) : context_decl := famdP c.(ce_md) c.(ce_p1) c.(ce_s0).
Definition ce_doms (c : centry) : list term := pidoms 0 (ce_dP c).(decl_type).

Fixpoint ce_lookup (cs : list centry) (ind : inductive) : option centry :=
  match cs with
  | [] => None
  | c :: cs => if c.(ce_kn) == ind.(inductive_mind) then Some c else ce_lookup cs ind
  end.

Lemma ce_lookup_kn cs ind c : ce_lookup cs ind = Some c -> c.(ce_kn) = ind.(inductive_mind).
Proof.
  induction cs as [|c' cs IH]; cbn; [discriminate|].
  destruct (eqb_spec (ce_kn c') (inductive_mind ind)) as [e|]; [|exact IH]. now intros [= <-].
Qed.

(** What an earlier block declared as a family container provides in a
    later environment [g]: its [ccomp] (with the domains read in the
    environment [co_g] of its declaration), the smallness of its types, and
    the agreement of [g] and [co_g] on its domains. *)
(** Run 262: a [ccompG] from a [ccomp] built under a decidable [P] (the
    data are read in the decided branch). *)
(** Run 262: values of small functions, and small graphs, are small. *)
Lemma app_small n F a : F ∈ 𝕍 n -> app F a ∈ 𝕍 n.
Proof.
  intros hF.
  have h1 : ⋃ F ∈ 𝕍 n := union_in_univ n F hF (fun x hx => ZFuniv_trans _ _ _ hx hF).
  have h2 : ⋃ (⋃ F) ∈ 𝕍 n := union_in_univ n _ h1 (fun x hx => ZFuniv_trans _ _ _ hx h1).
  unfold app. apply union_in_univ; [exact (setComp_sorting n h2)|].
  intros b hb. apply ZFincomp in hb. exact (ZFuniv_trans _ _ _ (fstS hb) h2).
Qed.

Lemma lam_small n A f : A ∈ 𝕍 n -> (∀ a ∈ A, f a ∈ 𝕍 n) -> lam A f ∈ 𝕍 n.
Proof.
  intros hA hf. exact (repl_in_univ n A (fun x => ⟨ x ; f x ⟩) hA
    (fun a ha => setMkPair_sorting (ZFuniv_trans _ _ _ ha hA) (hf a ha))).
Qed.

Lemma interp_strip_up0 g v γ t : interp g v γ (strip_up t) = interp g v γ t.
Proof. induction t; try reflexivity. exact IHt. Qed.

Definition ccompG_dec {P Q : Prop} {n C mk} (d : sumbool P (~ P)) (hQ : Q -> P) (f : P -> ccomp n C mk) :
    ccompG Q n C mk :=
  match d with
  | left h => ccompG_of (f h)
  | right hn =>
    {| cg_A := ∅; cg_B := fun _ _ => ∅; cg_g := fun _ _ _ => ∅;
       cg_hA := fun q => match hn (hQ q) with end; cg_acc := fun q => match hn (hQ q) with end;
       cg_small := fun q => match hn (hQ q) with end |}
  end.

(** The composition data of [cc_compB]/[cc_compG], read from the data of a
    [ccompG]; [cc_compB (ccomp_at c q)] is [cg_compB c] by conversion. *)
Definition cg_compB {Q n C mk} (c : ccompG Q n C mk) (idx : list ZFSet) (B2 : ZFSet -> ZFSet -> ZFSet)
    (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet) (x : ZFSet) : ZFSet :=
  AC.dpairs (cg_B c idx x) (fun a => B2 (pfst (cg_g c idx x a)) (psnd (cg_g c idx x a))).

Definition cg_compG {Q n C mk} (c : ccompG Q n C mk) (idx : list ZFSet) (B2 : ZFSet -> ZFSet -> ZFSet)
    (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet) (x p : ZFSet) : ZFSet :=
  g2 (pfst (cg_g c idx x (pfst p))) (psnd (cg_g c idx x (pfst p))) (psnd p).

(** Run 262: the guard of a container's composition: its sort is below the
    leaf sort of its family parameter's type (the family built from small
    values must have that type). *)
Definition cleaf (c : centry) (v : valuation) : Prop :=
  lvl v c.(ce_s0) <= lvl v (famsL c.(ce_md) c.(ce_p1) c.(ce_s0)).

Record cont_ok (G : valuation -> Prop) (g : genv) (c : centry) : Type := {
  co_g : genv;
  co_cc : forall j u v,
    ccompG (G (subst_instance_valuation u v) /\ cleaf c (subst_instance_valuation u v)) (lvl (subst_instance_valuation u v) c.(ce_s0)) (g.(g_ind) (mkInd c.(ce_kn) j) u v)
      (mkfamN c.(ce_p1) (famDs co_g c.(ce_md) c.(ce_p1) c.(ce_s0) (subst_instance_valuation u v)) enc);
  co_small : forall j u w Pv idx, G (subst_instance_valuation u w) ->
    g.(g_ind) (mkInd c.(ce_kn) j) u w (insF c.(ce_p1) Pv idx) ∈ 𝕍 (lvl (subst_instance_valuation u w) c.(ce_s0));
  co_doms : forall v γ d, In d (ce_doms c) -> interp g v γ d ≡ interp co_g v γ d }.
Arguments co_g {G g c}.
Arguments co_cc {G g c}.
Arguments co_small {G g c}.
Arguments co_doms {G g c}.

Fixpoint cont_env (G : valuation -> Prop) (g : genv) (cs : list centry) : Type :=
  match cs with
  | [] => unit
  | c :: cs => cont_ok G g c * cont_env G g cs
  end.

(** Container data on a guard set hold on every smaller set. *)
Definition cont_ok_weak (G G' : valuation -> Prop) (h : forall v, G' v -> G v) g c (co : cont_ok G g c) :
    cont_ok G' g c :=
  {| co_g := co_g co;
     co_cc := fun j u v => ccompG_weak (fun q => conj (h _ (proj1 q)) (proj2 q)) (co_cc co j u v);
     co_small := fun j u w Pv idx q => co_small co j u w Pv idx (h _ q);
     co_doms := co_doms co |}.

Fixpoint cont_env_weak (G G' : valuation -> Prop) (h : forall v, G' v -> G v) g cs : cont_env G g cs -> cont_env G' g cs :=
  match cs with
  | [] => fun _ => tt
  | c :: cs => fun e => (cont_ok_weak G G' h g c (fst e), cont_env_weak G G' h g cs (snd e))
  end.

Fixpoint ce_get G g cs : cont_env G g cs -> inductive -> option (sigT (cont_ok G g)) :=
  match cs with
  | [] => fun _ _ => None
  | c :: cs => fun h ind => if c.(ce_kn) == ind.(inductive_mind) then Some (existT _ c (fst h)) else ce_get G g cs (snd h) ind
  end.

Lemma ce_get_lookup G g cs h ind c : ce_lookup cs ind = Some c ->
  exists co, ce_get G g cs h ind = Some (existT _ c co).
Proof.
  induction cs as [|c' cs IH]; cbn; [discriminate|].
  destruct (ce_kn c' == inductive_mind ind); [intros [= <-]; now eexists|exact (IH (snd h))].
Qed.

Definition ce_find G g cs (h : cont_env G g cs) ind c : ce_lookup cs ind = Some c -> cont_ok G g c.
Proof.
  induction cs as [|c' cs IH]; cbn; [discriminate|].
  destruct (ce_kn c' == inductive_mind ind); [|exact (IH (snd h))].
  intros e. injection e as e. destruct e. exact (fst h).
Defined.

(** Run 266: a container may be registered at several family positions;
    a use picks the first entry of its name satisfying a check [P]. *)
Fixpoint ce_lookupP (P : centry -> bool) (cs : list centry) (ind : inductive) : option centry :=
  match cs with
  | [] => None
  | c :: cs => if (if c.(ce_kn) == ind.(inductive_mind) then P c else false) then Some c else ce_lookupP P cs ind
  end.

Fixpoint ce_getP (P : centry -> bool) G g cs : cont_env G g cs -> inductive -> option (sigT (cont_ok G g)) :=
  match cs with
  | [] => fun _ _ => None
  | c :: cs => fun h ind =>
    if (if c.(ce_kn) == ind.(inductive_mind) then P c else false) then Some (existT _ c (fst h))
    else ce_getP P G g cs (snd h) ind
  end.

Lemma ce_lookupP_kn P cs ind c : ce_lookupP P cs ind = Some c -> c.(ce_kn) = ind.(inductive_mind) /\ P c.
Proof.
  induction cs as [|c' cs IH]; cbn; [discriminate|].
  destruct (eqb_spec (ce_kn c') (inductive_mind ind)) as [e|]; [|exact IH].
  destruct (P c') eqn:hp; [|exact IH]. intros [= <-]. now split.
Qed.

Lemma ce_getP_lookupP P G g cs h ind c : ce_lookupP P cs ind = Some c ->
  exists co, ce_getP P G g cs h ind = Some (existT _ c co).
Proof.
  induction cs as [|c' cs IH]; cbn; [discriminate|].
  destruct (if ce_kn c' == inductive_mind ind then P c' else false); [intros [= <-]; now eexists|exact (IH (snd h))].
Qed.

(** The smallness oracle given by the container entries, at a sort [s0]. *)
(** Run 262: at the use's instance [u], the container's sort is below [s0]
    under every valuation ([lvl_leb], cumulativity). *)
Definition ce_okb (cs : list centry) (s0 : sort) (ind : inductive) (u : Instance.t) (n : nat) : bool :=
  match ce_lookup cs ind with
  | Some c => if (c.(ce_p1) <? n) then lvl_leb (subst_instance_sort u c.(ce_s0)) s0 else false
  | None => false
  end.

Lemma ce_ok_small G g cs (h : cont_env G g cs) s0 ind u w args : G (subst_instance_valuation u w) ->
  ce_okb cs s0 ind u #|args| -> g.(g_ind) ind u w args ∈ 𝕍 (lvl w s0).
Proof.
  unfold ce_okb. destruct (ce_lookup cs ind) as [c|] eqn:hl; [|discriminate].
  intros hG hb. apply andb_prop in hb as [hp hs]. apply Nat.ltb_lt in hp.
  pose proof (ce_lookup_kn cs ind c hl) as e. pose proof (ce_find G g cs h ind c hl) as co.
  rw -(ins_rm c.(ce_p1) args hp).
  refine (univ_le_incl _ _ _); [exact (lvl_leb_le w _ _ hs)|]. rw lvl_subst_instance.
  destruct ind as [mi j]. cbn in e. subst mi. exact (co_small co j u w _ _ hG).
Qed.

(** The same oracle at a use [tInd ind u args]: the container's level at
    the instance [u] must equal the level of [s0] (for every valuation, by
    [lvl_eqb]); the block sort may contain universe variables. *)
Definition ce_okub (φ : UnivConstraintSet.t) (cs : list centry) (s0 : sort) (ind : inductive) (u : Instance.t) (n : nat) : bool :=
  match ce_lookup cs ind with
  | Some c => if (c.(ce_p1) <? n) then lvl_eqcb φ (subst_instance_sort u c.(ce_s0)) s0 else false
  | None => false
  end.

Lemma ce_oku_small G g cs (h : cont_env G g cs) φ s0 ind u w args : G (subst_instance_valuation u w) ->
  satisfies w φ -> ce_okub φ cs s0 ind u #|args| -> g.(g_ind) ind u w args ∈ 𝕍 (lvl w s0).
Proof.
  unfold ce_okub. destruct (ce_lookup cs ind) as [c|] eqn:hl; [|discriminate].
  intros hG hφ hb. apply andb_prop in hb as [hp hs]. apply Nat.ltb_lt in hp.
  pose proof (ce_lookup_kn cs ind c hl) as e. pose proof (ce_find G g cs h ind c hl) as co.
  rw -(ins_rm c.(ce_p1) args hp).
  rw -(proj1 (lvl_eqcb_spec _ _ _ hs) w hφ) lvl_subst_instance.
  destruct ind as [mi j]. cbn in e. subst mi. exact (co_small co j u w _ _ hG).
Qed.

(** Run 262: equal levels, with each direction checked in the closure of
    [φ] towards its larger side ([clos_cs]). *)
Definition lvl_eqccb (φ : UnivConstraintSet.t) (s t : sort) : bool :=
  if lvl_eqcb φ s t then true else
  if lvl_leqcb (clos_cs φ t) s t then lvl_leqcb (clos_cs φ s) t s else false.

Lemma lvl_eqccb_spec φ s t : lvl_eqccb φ s t -> forall v, satisfies v φ -> lvl v s = lvl v t.
Proof.
  unfold lvl_eqccb. intros h v hv. destruct (lvl_eqcb φ s t) eqn:he.
  - exact (proj1 (lvl_eqcb_spec _ _ _ he) v hv).
  - cbn in h. apply andb_prop in h as [h1 h2].
    have := lvl_leqcb_spec _ _ _ h1 v (clos_cs_sat v φ t hv).
    have := lvl_leqcb_spec _ _ _ h2 v (clos_cs_sat v φ s hv). lia.
Qed.

(** The use of a container [c] at the instance [uc] in a block of sort [s0]:
    its sort is [s0], below the leaf sort of its family type (run 264: [φ]
    itself is tried before its closure, which is costly under [vm_compute]). *)
Definition cuseb (φ : UnivConstraintSet.t) (c : centry) (uc : Instance.t) (s0 : sort) : bool :=
  let σ := subst_instance_sort uc c.(ce_s0) in
  let L := subst_instance_sort uc (famsL c.(ce_md) c.(ce_p1) c.(ce_s0)) in
  if lvl_eqccb φ σ s0 then (if lvl_leqcb φ σ L then true else lvl_leqcb (clos_cs φ L) σ L) else false.

Lemma cuseb_lvl φ c uc s0 v : cuseb φ c uc s0 -> satisfies v φ ->
  lvl v s0 = lvl (subst_instance_valuation uc v) c.(ce_s0).
Proof.
  intros h hv. apply andb_prop in h as [h _]. rw -(lvl_eqccb_spec _ _ _ h v hv). exact (lvl_subst_instance v uc _).
Qed.

Lemma cuseb_leaf φ c uc s0 v : cuseb φ c uc s0 -> satisfies v φ -> cleaf c (subst_instance_valuation uc v).
Proof.
  intros h hv. apply andb_prop in h as [_ h]. unfold cleaf. rw -!lvl_subst_instance.
  destruct (lvl_leqcb φ _ _) eqn:e0 in h.
  - exact (lvl_leqcb_spec _ _ _ e0 v hv).
  - exact (lvl_leqcb_spec _ _ _ h v (clos_cs_sat v φ _ hv)).
Qed.

(** ** Moving container data along environments that agree off a name *)

Definition ccomp_transp n C C' mk (e : forall l, C l ≡ C' l) (cc : ccomp n C mk) : ccomp n C' mk :=
  {| cc_A := cc_A cc; cc_hA := cc_hA cc; cc_B := cc_B cc; cc_g := cc_g cc;
     cc_acc := fun idx => AccR_ext_T n _ _ _ _ _ (fun F _ => e (mk F idx)) (cc_acc cc idx);
     cc_small := fun F idx hF => transpS (fun s => s ∈ 𝕍 n) (e (mk F idx)) (cc_small cc F idx hF) |}.

Definition ccompG_transp Q n C C' mk (e : forall l, C l ≡ C' l) (cc : ccompG Q n C mk) : ccompG Q n C' mk :=
  {| cg_A := cg_A cc; cg_hA := cg_hA cc; cg_B := cg_B cc; cg_g := cg_g cc;
     cg_acc := fun q idx => AccR_ext_T n _ _ _ _ _ (fun F _ => e (mk F idx)) (cg_acc cc q idx);
     cg_small := fun q F idx hF => transpS (fun s => s ∈ 𝕍 n) (e (mk F idx)) (cg_small cc q F idx hF) |}.

Definition ce_freshb (kn : kername) (c : centry) : bool :=
  negb (kn == c.(ce_kn)) && forallb (wfm (fun c => negb (kn == c)) c.(ce_p1)) (ce_doms c).

Lemma agree_ind_ne g g' kn c (hag : genv_agree (fun c => negb (kn == c)) g g') (hk : negb (kn == c.(ce_kn))) :
  forall ind u v args, ind.(inductive_mind) = c.(ce_kn) -> g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args.
Proof. intros ind u v args e. apply (fstS (sndS hag)). rw e. exact hk. Qed.

Definition cont_ok_transp G g g' kn c
    (hag : genv_agree (fun c => negb (kn == c)) g g') (hf : ce_freshb kn c) (co : cont_ok G g c) : cont_ok G g' c.
Proof.
  pose proof (proj1 (andb_prop _ _ hf)) as hk. pose proof (proj1 (forallb_forall _ _) (proj2 (andb_prop _ _ hf))) as hd.
  pose proof (agree_ind_ne g g' kn c hag hk) as eI.
  refine {| co_g := co_g co |}.
  - intros j u v. exact (ccompG_transp _ _ _ _ _ (fun l => eI (mkInd (ce_kn c) j) u v l eq_refl) (co_cc co j u v)).
  - intros j u w Pv idx hG. exact (transpS (fun s => s ∈ 𝕍 _) (eI (mkInd (ce_kn c) j) u w _ eq_refl) (co_small co j u w Pv idx hG)).
  - intros v γ d hin. refine (trans (sym (interp_genv g g' v _ d γ _ (hd d hin) hag)) (co_doms co v γ d hin)).
Defined.

Fixpoint cont_env_transp G g g' kn (hag : genv_agree (fun c => negb (kn == c)) g g') cs :
    forallb (ce_freshb kn) cs -> cont_env G g cs -> cont_env G g' cs :=
  match cs with
  | [] => fun _ _ => tt
  | c :: cs => fun hf h =>
    (cont_ok_transp G g g' kn c hag (proj1 (andb_prop _ _ hf)) (fst h),
     cont_env_transp G g g' kn hag cs (proj2 (andb_prop _ _ hf)) (snd h))
  end.

Lemma step_agree_ne g kn d : genv_agree (fun c => negb (kn == c)) g (step_of g kn d).
Proof.
  destruct d as [cb|mdecl]; (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros c u v hc. unfold const_of. now rw (kn_ne _ _ hc).
  - intros ind u v args hc. unfold ind_of. now rw (kn_ne _ _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (kn_ne _ _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (kn_ne _ _ hc).
Qed.

Lemma genv_of_step kn d rest : genv_of ((kn, d) :: rest) = step_of (genv_of rest) kn d.
Proof. destruct d; reflexivity. Qed.


(** ** A family container field, generically *)
Section ContField.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (w : valuation).
Context (ic : inductive) (uc : Instance.t) (hic : (inductive_mind ic == kn) = false)
  (l1 l2 : list term) (hl1 : forallb (no_ind_occ kn) l1 = true) (hl2 : forallb (no_ind_occ kn) l2 = true)
  (γ : nat -> ZFSet) (Ds : list ZFSet -> list ZFSet) (Es : list ZFSet)
  (hDs : Ds (map (interp g0 w γ) (l1 ++ l2)) = Es)
  (pk : list ZFSet -> ZFSet) (unpk : ZFSet -> list ZFSet) (hpk : forall l, #|l| = #|Es| -> unpk (pk l) ≡ l)
  (bs : list lbind) (b : term) (hok : Forall (lbind_ok kn) bs) (eD : doms_eq g0 w γ bs Es).

Definition ΨP (X : ZFSet -> ZFSet) (c : ZFSet) : ZFSet := Qop g0 kn mdecl w X (pushs (unpk c) γ) b.

Lemma Qop_famP X :
  Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs b :: l2)) ≡
  g0.(g_ind) ic uc w (mkfamN #|l1| Ds pk (ΨP X) (map (interp g0 w γ) (l1 ++ l2))).
Proof.
  refine (trans (Qop_cont g0 kn mdecl w ic uc hic l1 l2 hl1 hl2 γ X _ (fun _ => ∅)
    (fun _ _ => map (interp g0 w γ) l1 ++ Qop g0 kn mdecl w X γ (lams bs b) :: map (interp g0 w γ) l2)
    eq_refl) _).
  apply fequal. unfold mkfamN.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) #|l1|) as [h1 h2];
    [now rw length_map|].
  assert (e : map (interp g0 w γ) (l1 ++ l2) = map (interp g0 w γ) l1 ++ map (interp g0 w γ) l2) by (apply map_app).
  rw e h1 h2. rw -e. rw hDs.
  refine (fequal (fun z => _ ++ z :: _) _).
  refine (trans (Qop_lams g0 kn mdecl w X γ bs Es b hok eD) _).
  apply lamN_ext. intros l hl. unfold ΨP.
  exact (fequal (fun l => Qop g0 kn mdecl w X (pushs l γ) b) (sym (hpk l hl))).
Qed.

Context (n : nat) (C : list ZFSet -> ZFSet) (eC : forall l, C l ≡ g0.(g_ind) ic uc w l)
  (p : nat) (hp : #|l1| = p) (cc : ccomp n C (mkfamN p Ds pk)).

Lemma qacc_famP A2 B2 g2 :
  (forall c, AC.AccR n (fun X => ΨP X c) A2 (B2 c) (g2 c)) ->
  (forall c X, AC.TSp n X -> ΨP X c ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs b :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc (map (interp g0 w γ) (l1 ++ l2)) B2 g2)
    (cc_compG cc (map (interp g0 w γ) (l1 ++ l2)) B2 g2).
Proof.
  intros ha hm. subst p.
  refine (AccR_ext_T n _ _ _ _ _ _ (ccomp_comp cc _ ΨP A2 B2 g2 (fun X hX c => hm c X hX) ha)).
  intros X _. exact (trans (eC _) (sym (Qop_famP X))).
Qed.

Lemma qsmall_famP X : AC.TSp n X -> (forall c, ΨP X c ∈ 𝕍 n) ->
  Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs b :: l2)) ∈ 𝕍 n.
Proof.
  intros hX hm. subst p. refine (transpS (fun s => s ∈ 𝕍 n) (trans (eC _) (sym (Qop_famP X))) _).
  exact (cc_small cc (ΨP X) _ hm).
Qed.
End ContField.

(** ** Field classes *)

Fixpoint strip_lams (m : nat) (t : term) : option (list lbind * term) :=
  match m with
  | 0 => Some ([], t)
  | S m =>
    match t with
    | tLambda na sA sB D Bt b =>
      match strip_lams m b with Some (bs, b') => Some ((na, sA, sB, D, Bt) :: bs, b') | None => None end
    | _ => None
    end
  end.

Lemma strip_lams_spec m t bs b : strip_lams m t = Some (bs, b) -> t = lams bs b.
Proof.
  induction m as [|m IH] in t, bs, b |- *; cbn; [now intros [= <- <-]|].
  destruct t; try discriminate. destruct (strip_lams m t3) as [[bs' b']|] eqn:e; [|discriminate].
  intros [= <- <-]. cbn. now rw -(IH _ _ _ e).
Qed.

Lemma nth_map_rev {A} (f : A -> ZFSet) l d i : i < #|l| -> nth i (List.rev (map f l)) ∅ = f (nth i (List.rev l) d).
Proof.
  intros h. rw -map_rev. rw (nth_indep _ ∅ (f d)); [rw length_map List.length_rev; exact h|].
  exact (map_nth f (List.rev l) d i).
Qed.

Lemma padF_self p q : #|q| = p -> padF p q = q.
Proof. intros h. unfold padF. rw h Nat.sub_diag. cbn. rw app_nil_r. apply firstn_all2. lia. Qed.

Section Block.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (cs : list centry)
  (G : valuation -> Prop) (hGc : gclosed G) (hcs : cont_env G g0 cs) (s0 : sort)
  (φ : UnivConstraintSet.t) (bf : kername -> option mutual_inductive_body)
  (cdf : kername -> option constant_body).

(** Run 261: an earlier block whose types are in the universe of their sort
    in the model of the declarations before the block ([hbsm] below): a
    relevant informative body of a block without local universe
    constraints. *)
Definition bsmallb (md : mutual_inductive_body) (idecl : one_inductive_body) : bool :=
  (if (if negb (Sort.is_propositional idecl.(ind_sort)) then match idecl.(ind_ctors), idecl.(ind_kelim) with [], None => false | _, _ => true end else false) then UnivConstraintSet.is_empty (constraints_of_udecl md.(ind_universes)) else false).

(** Run 260: the level checks hold under the constraints [φ], which hold on
    the guard set ([hGφ] below); a free inductive field may also be an
    earlier recursive block [bf] whose sort is below [s0]: its type lies in
    the bound [bbnd] of that block. *)
Definition bndb (ind : inductive) (u : Instance.t) : bool :=
  match bf ind.(inductive_mind) with
  | Some md =>
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some idecl => (if (if Sort.is_propositional idecl.(ind_sort) then true else (if negb (block_noocc ind.(inductive_mind) md) then lvl_leqcb φ (Sort.super (subst_instance_sort u idecl.(ind_sort))) s0 else false)) then true else (if bsmallb md idecl then lvl_leqcb φ (subst_instance_sort u idecl.(ind_sort)) s0 else false))
    | None => false
    end
  | None => false
  end.

(** Run 262: a self occurrence may sit under cumulativity coercions
    [tUp], which the interpretation ignores ([interp_strip_up0]). *)
Definition selfb (t : term) : bool :=
  match strip_up t with
  | tInd ind u args => (if (if (inductive_mind ind == kn) then (u == abstract_ind_instance mdecl) else false) then forallb (no_ind_occ kn) args else false)
  | _ => false
  end.

(** Run 261: an earlier monomorphic constant applied to as many arguments
    as its type has products, ending in a sort below [s0]
    ([ModelConstSmall.ctyb]), with its value in its type ([hcf] below). *)
Definition cokb (cb : constant_body) (u : Instance.t) : bool :=
  match cb.(cst_universes) with Monomorphic_ctx => Nat.eqb #|u| 0 | _ => false end.

Definition constb (t : term) : bool :=
  match chead 0 t with
  | Some (c, u, k) =>
    match cdf c with
    | Some cb => (if (if cokb cb u then no_ind_occ kn (subst_instance u cb.(cst_type)) else false) then ctyb φ s0 k (subst_instance u cb.(cst_type)) else false)
    | None => false
    end
  | None => false
  end.

Fixpoint fsmall2b (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => (if negb (Sort.is_propositional s) then (if (Sort.super s == s0) then true else lvl_leqcb φ (Sort.super s) s0) else false)
  | tInd ind u args => (if (if ce_okub φ cs s0 ind u #|args| then forallb fsmall2b args else false) then true else bndb ind u)
  | tConst _ _ => constb t
  (* run 262: an application is small when its head is (the value of a
     small function at any argument is small), e.g. a bound-variable head;
     a λ is small when its domain and body are (no β-reduction). *)
  | tApp _ _ _ _ _ u _ => (if constb t then true else fsmall2b u)
  | tLambda _ _ _ A _ b => (if fsmall2b A then fsmall2b b else false)
  (* run 265: a product of small sets is small, at any level *)
  | tProd _ _ _ A B => (if fsmall2b A then fsmall2b B else false)
  | _ => false
  end.

Fixpoint domsb (k : nat) (sb : list term) (bs : list lbind) (ds : list term) : bool :=
  match bs, ds with
  | [], [] => true
  | (_, _, sB, D, _) :: bs, d :: ds =>
    (if (if (if (if (if negb (Sort.is_propositional sB) then no_ind_occ kn D else false) then (D == lift0 k (subst sb 0 d)) else false) then wfm (fun _ => true) #|sb| d else false) then closedu 0 d else false) then domsb (S k) sb bs ds else false)
  | _, _ => false
  end.

(** The container class, read from its entry [c], with the check [inner]
    on the family's body (run 258: [selfb] for a direct use, [contb] for a
    composition of two containers).  Run 264: the level check [cuseb], which
    may compute closures of [φ], comes last (lazy under [vm_compute]). *)
Definition contb_atP (inner : term -> bool) (c : centry) (ic : inductive) (uc : Instance.t) (args : list term) : bool :=
  let p1 := c.(ce_p1) in
  if p1 <? #|args| then
  if negb (inductive_mind ic == kn) then
  if forallb (no_ind_occ kn) (firstn p1 args) then
  if forallb (no_ind_occ kn) (skipn (S p1) args) then
    match strip_lams #|ce_doms c| (nth p1 args (tRel 0)) with
    | Some (bs, b) =>
      if inner b then
      if domsb 0 (List.rev (firstn p1 args)) bs (ce_doms c) then cuseb φ c uc s0 else false else false
    | None => false
    end
  else false else false else false else false.

Definition contb_at (c : centry) (ic : inductive) (uc : Instance.t) (args : list term) : bool :=
  contb_atP selfb c ic uc args.

Definition contPb (inner : term -> bool) (t : term) : bool :=
  match t with
  | tInd ic uc args => match ce_lookupP (fun c => contb_atP inner c ic uc args) cs ic with Some _ => true | None => false end
  | _ => false
  end.

Definition contb (t : term) : bool := contPb selfb t.

(** A field [C1 .. (fun .. => C2 .. (fun .. => self) ..) ..]: two registered
    containers composed (run 258, T2). *)
Definition cont2b (t : term) : bool := contPb contb t.

(** Run 265: a free field is small, or its head beta-reduct is
    ([ModelConstSmall.betar_sub0]: the redex denotes a subset of it). *)
Definition freeb (t : term) : bool := (if no_ind_occ kn t then (if fsmall2b t then true else fsmall2b (betar t [] [])) else false).

(** The field classes of run 264. *)
Definition blkb (t : term) : bool := (if (if selfb t then true else contb t) then true else cont2b t).
Definition field0b (t : term) : bool := (if blkb t then true else freeb t).

(** Run 265: one delta-beta step ([ModelConstSmall.dbody]) on a field
    headed by a monomorphic constant whose body is free of the block.  An
    argument is accepted at a sort domain if it is free of the block (its
    membership is read off any element of the field), or if it is a self
    or container occurrence and the block's level is below that sort. *)
Definition dargb (s : sort) (a : term) : bool :=
  if no_ind_occ kn a then true
  else if (if Sort.is_propositional s then false else lvl_leqcb φ s0 s) then blkb a else false.

Definition deltab (t : term) : option term :=
  match dspine t [] with
  | Some (c, u, args) =>
    match cdf c with
    | Some cb =>
      if cokb cb u then
        match cb.(cst_body) with
        | Some b => if no_ind_occ kn (subst_instance u b) then dbody dargb args (subst_instance u b) [] else None
        | None => None
        end
      else None
    | None => None
    end
  | None => None
  end.

Definition field_okb (t : term) : bool :=
  if field0b t then true else match deltab t with Some t' => field0b t' | None => false end.

Section W.
Context (w : valuation).
Let n := lvl w s0.

Definition self_G (γ : nat -> ZFSet) (b : term) : ZFSet -> ZFSet -> ZFSet :=
  match strip_up b with
  | tInd ind _ args => fun x _ => ⟨ AC.fcode ind.(inductive_ind) (map (interp g0 w γ) args) ; x ⟩
  | _ => fun _ _ => ∅
  end.

Definition cont_dataP (inner : term -> bool) (t : term) : option (sigT (cont_ok G g0)) :=
  match t with tInd ic uc args => ce_getP (fun c => contb_atP inner c ic uc args) G g0 cs hcs ic | _ => None end.

Definition fAc (t : term) : ZFSet :=
  match t, cont_dataP selfb t with
  | tInd ic uc _, Some (existT c co) => cg_A (co_cc co ic.(inductive_ind) uc w) ⨯ oneS
  | _, _ => ∅
  end.

Definition cont_idx (γ : nat -> ZFSet) (c : centry) (args : list term) : list ZFSet :=
  map (interp g0 w γ) (firstn c.(ce_p1) args ++ skipn (S c.(ce_p1)) args).

Definition cont_b (c : centry) (args : list term) : term :=
  match strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) with Some (_, b) => b | None => tRel 0 end.

Definition fBc (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match t, cont_dataP selfb t with
  | tInd ic uc args, Some (existT c co) =>
    cg_compB (co_cc co ic.(inductive_ind) uc w) (cont_idx γ c args) (fun _ _ => oneS)
      (fun c' => self_G (pushs (dec #|ce_doms c| c') γ) (cont_b c args))
  | _, _ => fun _ => ∅
  end.

Definition fGc (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match t, cont_dataP selfb t with
  | tInd ic uc args, Some (existT c co) =>
    cg_compG (co_cc co ic.(inductive_ind) uc w) (cont_idx γ c args) (fun _ _ => oneS)
      (fun c' => self_G (pushs (dec #|ce_doms c| c') γ) (cont_b c args))
  | _, _ => fun _ _ => ∅
  end.

(** The data of a composition: the outer container's, with the inner
    container's data in its body. *)
Definition fA2 (t : term) : ZFSet :=
  match t, cont_dataP contb t with
  | tInd ic uc args, Some (existT c co) => cg_A (co_cc co ic.(inductive_ind) uc w) ⨯ fAc (cont_b c args)
  | _, _ => ∅
  end.

Definition fB2 (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match t, cont_dataP contb t with
  | tInd ic uc args, Some (existT c co) =>
    cg_compB (co_cc co ic.(inductive_ind) uc w) (cont_idx γ c args)
      (fun c' => fBc (cont_b c args) (pushs (dec #|ce_doms c| c') γ))
      (fun c' => fGc (cont_b c args) (pushs (dec #|ce_doms c| c') γ))
  | _, _ => fun _ => ∅
  end.

Definition fG2 (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match t, cont_dataP contb t with
  | tInd ic uc args, Some (existT c co) =>
    cg_compG (co_cc co ic.(inductive_ind) uc w) (cont_idx γ c args)
      (fun c' => fBc (cont_b c args) (pushs (dec #|ce_doms c| c') γ))
      (fun c' => fGc (cont_b c args) (pushs (dec #|ce_doms c| c') γ))
  | _, _ => fun _ _ => ∅
  end.

Definition fA0 (t : term) : ZFSet :=
  if selfb t then oneS else if contb t then fAc t else if cont2b t then fA2 t else ∅.

Definition fB0 (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  if selfb t then (fun _ => oneS) else if contb t then fBc t γ else if cont2b t then fB2 t γ else (fun _ => ∅).

Definition fG0 (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  if selfb t then self_G γ t else if contb t then fGc t γ else if cont2b t then fG2 t γ else (fun _ _ => ∅).

(** Run 265: the access data of a field is read on its delta-beta reduct. *)
Definition dred (t : term) : term :=
  if field0b t then t else match deltab t with Some t' => t' | None => t end.
Definition fA (t : term) : ZFSet := fA0 (dred t).
Definition fB (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet := fB0 (dred t) γ.
Definition fG (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet := fG0 (dred t) γ.
End W.

Context (hg0 : genv_ok g0) (hGφ : forall w, G w -> satisfies w φ)
  (hbf : forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl ->
     block_noocc kn' md = false \/ Sort.is_propositional idecl.(ind_sort) = true ->
     g0.(g_ind) (mkInd kn' j) u w args ⊂ bbnd md (subst_instance_valuation u w) j)
  (hbsm : forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl -> bsmallb md idecl -> G w ->
     g0.(g_ind) (mkInd kn' j) u w args ∈ 𝕍 (lvl (subst_instance_valuation u w) idecl.(ind_sort)))
  (hcf : forall c cb u w γ, cdf c = Some cb -> cokb cb u -> no_ind_occ kn (subst_instance u cb.(cst_type)) ->
     G w -> g0.(g_const) c u w ∈ interp g0 w γ (subst_instance u cb.(cst_type)))
  (* run 265: the value of a monomorphic constant is its body's *)
  (hcb : forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
     no_ind_occ kn (subst_instance u b) -> g0.(g_const) c u w ≡ interp g0 w γ (subst_instance u b)).

Lemma constb_sound w (hw : G w) t γ : constb t -> interp g0 w γ t ∈ 𝕍 (lvl w s0).
Proof.
  unfold constb. destruct (chead 0 t) as [[[c u] k]|] eqn:e; [|discriminate].
  destruct (cdf c) as [cb|] eqn:hc; [|discriminate].
  intros h. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
  exact (chead_sound g0 w γ _ t 0 c u k e
    (ctyb_sound g0 w φ s0 (hGφ w hw) k _ γ _ h3 (hcf c cb u w γ hc h1 h2 hw))).
Qed.

Lemma bndb_sound w (hw : G w) ind u args : bndb ind u -> g0.(g_ind) ind u w args ∈ 𝕍 (lvl w s0).
Proof.
  unfold bndb. destruct ind as [mi j]. cbn.
  destruct (bf mi) as [md|] eqn:hf; [|discriminate].
  destruct (nth_error (ind_bodies md) j) as [idecl|] eqn:hj; [|discriminate].
  intros hb; apply orb_prop in hb as [hb|hb].
  2:{ apply andb_prop in hb as [hs hb]. have hl := lvl_leqcb_spec φ _ _ hb w (hGφ w hw).
      rw lvl_subst_instance in hl.
      exact (univ_le_incl hl _ (hbsm mi md j idecl u w args hf hj hs hw)). }
  assert (hs : g0.(g_ind) (mkInd mi j) u w args ⊂ bbnd md (subst_instance_valuation u w) j).
  { apply (hbf mi md j idecl u w args hf hj).
    destruct (Sort.is_propositional (ind_sort idecl)); [right; reflexivity|left].
    cbn in hb. move/andP: hb => [hn _]. destruct (block_noocc mi md); [discriminate|reflexivity]. }
  unfold bbnd in hs. rw hj in hs.
  apply (ZFuniv_trans _ _ (𝒫 (if Sort.is_propositional (ind_sort idecl) then oneS
                               else 𝕍 (lvl (subst_instance_valuation u w) (ind_sort idecl)))));
    [apply ZFinpower; exact hs|apply ZFuniv_power].
  destruct (Sort.is_propositional (ind_sort idecl)) eqn:hp; [exact (oneS_in_univ _)|].
  cbn in hb. apply andb_prop in hb as [_ hb]. have hl := lvl_leqcb_spec φ _ _ hb w (hGφ w hw).
  have hp' : Sort.is_propositional (subst_instance_sort u (ind_sort idecl)) = false.
  { destruct (ind_sort idecl); cbn in *; easy. }
  rw (lvl_super w _ hp') lvl_subst_instance in hl.
  exact (univ_le_incl hl _ (ZFuniv_hierarchy _)).
Qed.

Fixpoint fsmall2b_sound w (hw : G w) t : forall γ, fsmall2b t -> (forall m, γ m ∈ 𝕍 (lvl w s0)) ->
  interp g0 w γ t ∈ 𝕍 (lvl w s0).
Proof.
  destruct t; intros γ h hγ; try (exact (constb_sound w hw _ γ h)); cbn in h; try discriminate.
  all: try (match goal with |- interp _ _ _ (tLambda _ _ ?s2 ?A _ ?b) ∈ _ =>
    apply andb_prop in h as [hA hb]; have hA' := fsmall2b_sound w hw A γ hA hγ;
    cbn [interp]; destruct (Sort.is_propositional s2); [exact (empty_in_univ _)|];
    apply (lam_small _ _ _ hA'); intros a ha;
    apply (fsmall2b_sound w hw b (scons a γ) hb);
    intros [|m]; [exact (ZFuniv_trans _ _ _ ha hA')|exact (hγ m)] end).
  all: try (match goal with |- interp _ _ _ (tProd _ _ ?s2 ?A ?B) ∈ _ =>
    apply andb_prop in h as [hA hB]; have hA' := fsmall2b_sound w hw A γ hA hγ;
    cbn [interp]; destruct (Sort.is_propositional s2); [exact (propPi_small _ _ _)|];
    apply (setPi_small _ _ _ _ hA'); intros a ha;
    apply (fsmall2b_sound w hw B (scons a γ) hB);
    intros [|m]; [exact (ZFuniv_trans _ _ _ ha hA')|exact (hγ m)] end).
  all: try (match goal with |- interp _ _ _ (tApp _ _ ?sB _ _ ?u _) ∈ _ =>
    apply orb_prop in h as [h|h]; [exact (constb_sound w hw _ γ h)|];
    cbn [interp]; destruct (Sort.is_propositional sB); [exact (empty_in_univ _)|];
    exact (app_small _ _ _ (fsmall2b_sound w hw u γ h hγ)) end).
  - exact (hγ _).
  - match goal with |- interp _ _ _ (tSort ?s) ∈ _ => rename s into s1 end.
    apply andb_prop in h as [h1 h2]. apply negb_true_iff in h1.
    cbn [interp]. rw (sort_univ_eq w s1 h1). apply orb_prop in h2 as [h2|h2].
    + apply eqb_eq in h2. rw -h2. rw (lvl_super w s1 h1). apply ZFuniv_hierarchy.
    + have hl := lvl_leqcb_spec φ _ _ h2 w (hGφ w hw). rw (lvl_super w s1 h1) in hl.
      exact (univ_le_incl hl _ (ZFuniv_hierarchy _)).
  - cbn [interp]. apply orb_prop in h as [h|h]; [|exact (bndb_sound w hw _ _ _ h)].
    apply (ce_oku_small G g0 cs hcs φ); [exact (proj2 hGc _ _ hw)|exact (hGφ w hw)|].
    rw length_map. exact (bool_l h).
Qed.

Lemma selfb_inv t : selfb t -> exists j args, strip_up t = tInd (mkInd kn j) (abstract_ind_instance mdecl) args /\
  forallb (no_ind_occ kn) args.
Proof.
  unfold selfb. destruct (strip_up t); try discriminate. destruct ind as [mi j]. cbn.
  intros h. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
  apply eqb_eq in h1. apply eqb_eq in h2. subst. now exists j, args.
Qed.

Lemma self_acc n w γ t : selfb t ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ t) oneS (fun _ => oneS) (self_G w γ t).
Proof.
  intros h. destruct (selfb_inv t h) as [j [args [he ha]]].
  have e : forall X, Qop g0 kn mdecl w X γ t = Qop g0 kn mdecl w X γ (strip_up t).
  { intros X. unfold Qop. exact (eq_sym (interp_strip_up0 _ _ _ t)). }
  unfold self_G. rw he. refine (AccR_ext_T n _ _ _ _ _ _ (qacc_self g0 kn mdecl n w γ j args ha)).
  intros X _. rw e he. reflexivity.
Qed.

Lemma self_small n w X γ t : selfb t -> AC.TSp n X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 n.
Proof.
  intros h hX. destruct (selfb_inv t h) as [j [args [he ha]]].
  unfold Qop. rw -(interp_strip_up0 _ _ _ t) he. exact (qself_small g0 kn mdecl n w X γ j args hX ha).
Qed.

Lemma domsb_ok k sb bs ds : domsb k sb bs ds -> Forall (lbind_ok kn) bs.
Proof.
  induction bs as [|[[[[na sA] sB] D] Bt] bs IH] in k, ds |- *; destruct ds as [|d ds]; cbn; try discriminate;
    intros hb; [constructor|].
  apply andb_prop in hb as [hb h6]. apply andb_prop in hb as [hb h5]. apply andb_prop in hb as [hb h4].
  apply andb_prop in hb as [hb h3]. apply andb_prop in hb as [h1 h2].
  constructor; [split; [exact (negbTE h1)|exact h2]|exact (IH _ _ h6)].
Qed.

Section Doms.
Context (w : valuation) (u0 : Instance.t) (gC : genv) (sb : list term) (γ E : nat -> ZFSet)
  (hE : forall i, i < #|sb| -> interp g0 w γ (nth i sb (tRel 0)) ≡ E i).

Lemma domsb_sound bs : forall ds k γ', (forall v γ d, In d ds -> interp g0 v γ d ≡ interp gC v γ d) ->
  domsb k sb bs ds -> (forall m, γ' (k + m) ≡ γ m) ->
  doms_eq g0 w γ' bs (map (interp gC (subst_instance_valuation u0 w) E) ds).
Proof.
  induction bs as [|[[[[na sA] sB] D] Bt] bs IH]; intros ds k γ' hC; destruct ds as [|d ds]; cbn;
    try discriminate; intros hb he; [exact ttS|].
  apply andb_prop in hb as [hb h6]. apply andb_prop in hb as [hb h5]. apply andb_prop in hb as [hb h4].
  apply andb_prop in hb as [hb h3]. apply andb_prop in hb as [h1 h2].
  apply eqb_eq in h3. subst D. split.
  - refine (trans (interp_lift0 g0 w k _ γ') _).
    refine (trans (interp_ext g0 w _ _ γ he) _).
    refine (trans (interp_subst g0 w sb 0 d γ) _).
    refine (trans (interp_closed g0 w #|sb| d _ E (fun _ => true) h4 _) _).
    + intros i hi. unfold subst_env. rw (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l i)). rw Nat.sub_0_r.
      rw (proj2 (Nat.ltb_lt _ _) hi). exact (hE i hi).
    + refine (trans _ (hC _ _ d (in_eq _ _))).
      refine (trans _ (interp_subst_instance g0 w u0 d E hg0)). rw (closedu_subst_instance u0 d h5). reflexivity.
  - intros a. apply (IH ds (S k)); [|exact h6|exact he].
    intros v γ0 d' hd. exact (hC v γ0 d' (in_cons _ _ _ hd)).
Qed.
End Doms.

Lemma AccR_cast n n' F A B g : n = n' -> AC.AccR n' F A B g -> AC.AccR n F A B g.
Proof. intros e h. destruct e. exact h. Qed.

Lemma small_cast n n' x : n = n' -> x ∈ 𝕍 n' -> x ∈ 𝕍 n.
Proof. intros e h. destruct e. exact h. Qed.

Lemma TSp_cast n n' X : n = n' -> AC.TSp n X -> AC.TSp n' X.
Proof. intros e h. destruct e. exact h. Qed.

(** The data a container field reads. *)
Section ContFieldB.
Context (w : valuation) (γ : nat -> ZFSet) (j0 : nat) (uc : Instance.t) (args : list term) (c : centry)
  (co : cont_ok G g0 c) (bs : list lbind) (b : term) (inner : term -> bool) (hw : G w)
  (hst : strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b))
  (hc : contb_atP inner c (mkInd c.(ce_kn) j0) uc args).
Let p1 := c.(ce_p1).
Let l1 := firstn p1 args.
Let l2 := skipn (S p1) args.
Let Ds := famDs (co_g co) c.(ce_md) p1 c.(ce_s0) (subst_instance_valuation uc w).
Let idx := map (interp g0 w γ) (l1 ++ l2).

Lemma cfb_parts : [/\ p1 < #|args|, (ce_kn c == kn) = false, forallb (no_ind_occ kn) l1,
  forallb (no_ind_occ kn) l2, cuseb φ c uc s0,
  inner b & domsb 0 (List.rev l1) bs (ce_doms c)].
Proof.
  move: hc. unfold contb_atP. rw hst. cbn zeta.
  move=> /andP[e1 /andP[e2 /andP[e3 /andP[e4 /andP[e6 /andP[e7 h5]]]]]].
  split; [exact (proj1 (Nat.ltb_lt _ _) e1)|exact (negbTE e2)|exact e3|exact e4|exact h5|exact e6|exact e7].
Qed.

Lemma cfb_len : #|l1| = p1.
Proof. destruct cfb_parts as [h ? ? ? ? ? ?]. unfold l1. rw length_firstn. lia. Qed.

Lemma cfb_lvl : lvl w s0 = lvl (subst_instance_valuation uc w) c.(ce_s0).
Proof.
  destruct cfb_parts as [? ? ? ? h5 ? ?]. exact (cuseb_lvl _ _ _ _ w h5 (hGφ w hw)).
Qed.

Lemma cfb_q : G (subst_instance_valuation uc w) /\ cleaf c (subst_instance_valuation uc w).
Proof.
  split; [exact (proj2 hGc uc w hw)|].
  destruct cfb_parts as [? ? ? ? h5 ? ?]. exact (cuseb_leaf _ _ _ _ w h5 (hGφ w hw)).
Qed.

Lemma cfb_hE i : i < #|List.rev l1| ->
  interp g0 w γ (nth i (List.rev l1) (tRel 0)) ≡ pushl (padF p1 (firstn p1 idx)) junk i.
Proof.
  intros hi. rw List.length_rev in hi.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) p1) as [h1 _];
    [rw length_map; exact (eq_sym cfb_len)|].
  unfold idx. rw map_app h1. rw padF_self; [rw length_map; exact cfb_len|].
  rw pushl_rev; [rw length_map; exact hi|]. rw (nth_map_rev _ _ (tRel 0) _ hi). reflexivity.
Qed.

Lemma cfb_eD : doms_eq g0 w γ bs (Ds idx).
Proof.
  destruct cfb_parts as [? ? ? ? ? ? hd].
  exact (domsb_sound w uc (co_g co) (List.rev l1) γ _ cfb_hE bs (ce_doms c) 0 γ (co_doms co) hd (fun m => eqS_refl _)).
Qed.

Lemma cfb_hpk l : #|l| = #|Ds idx| -> dec #|ce_doms c| (enc l) ≡ l.
Proof. intros hl. unfold Ds, famDs in hl. rw length_map in hl. unfold ce_doms, ce_dP. rw -hl. exact (dec_enc l). Qed.

Definition cfb_cc := ccomp_at (co_cc co j0 uc w) cfb_q.

Section Body.
Context (A2 : ZFSet) (B2 : ZFSet -> ZFSet -> ZFSet) (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (ha : forall c', AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X (pushs (dec #|ce_doms c| c') γ) b)
     A2 (B2 c') (g2 c'))
  (hm : forall c' X, AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X (pushs (dec #|ce_doms c| c') γ) b ∈ 𝕍 (lvl w s0)).

Lemma cfb_accP : AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ (tInd (mkInd c.(ce_kn) j0) uc args))
  (cc_A cfb_cc ⨯ A2) (cc_compB cfb_cc idx B2 g2) (cc_compG cfb_cc idx B2 g2).
Proof.
  destruct cfb_parts as [hlt hic hl1 hl2 ? hb hd].
  apply (AccR_cast _ _ _ _ _ _ cfb_lvl).
  refine (AccR_ext_T _ _ _ _ _ _ _ (qacc_famP g0 kn mdecl w (mkInd c.(ce_kn) j0) uc hic l1 l2 hl1 hl2 γ Ds (Ds idx) eq_refl
    enc (dec #|ce_doms c|) cfb_hpk bs b (domsb_ok 0 _ bs _ hd) cfb_eD _ _ (fun l => eqS_refl _) p1 cfb_len cfb_cc
    A2 B2 g2 (fun c' => AccR_cast _ _ _ _ _ _ (eq_sym cfb_lvl) (ha c'))
    (fun c' X hX => small_cast _ _ _ (eq_sym cfb_lvl) (hm c' X (TSp_cast _ _ _ (eq_sym cfb_lvl) hX))))).
  intros X _. rw -(strip_lams_spec _ _ _ _ hst). unfold l1, l2. rw (split_nth p1 args (tRel 0) hlt). exact (eqS_refl _).
Qed.

Lemma cfb_smallP X : AC.TSp (lvl w s0) X ->
  Qop g0 kn mdecl w X γ (tInd (mkInd c.(ce_kn) j0) uc args) ∈ 𝕍 (lvl w s0).
Proof.
  destruct cfb_parts as [hlt hic hl1 hl2 ? hb hd]. intros hX.
  apply (small_cast _ _ _ cfb_lvl).
  have e := strip_lams_spec _ _ _ _ hst. have e2 := split_nth p1 args (tRel 0) hlt.
  rw e in e2. rw -e2.
  exact (qsmall_famP g0 kn mdecl w (mkInd c.(ce_kn) j0) uc hic l1 l2 hl1 hl2 γ Ds (Ds idx) eq_refl
    enc (dec #|ce_doms c|) cfb_hpk bs b (domsb_ok 0 _ bs _ hd) cfb_eD _ _ (fun l => eqS_refl _) p1 cfb_len cfb_cc
    X (TSp_cast _ _ _ cfb_lvl hX)
    (fun c' => small_cast _ _ _ (eq_sym cfb_lvl) (hm c' X hX))).
Qed.
End Body.

Lemma cfb_acc (hi : forall t, inner t -> selfb t) :
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ (tInd (mkInd c.(ce_kn) j0) uc args))
  (cc_A cfb_cc ⨯ oneS) (cc_compB cfb_cc idx (fun _ _ => oneS) (fun c' => self_G w (pushs (dec #|ce_doms c| c') γ) b))
  (cc_compG cfb_cc idx (fun _ _ => oneS) (fun c' => self_G w (pushs (dec #|ce_doms c| c') γ) b)).
Proof.
  destruct cfb_parts as [_ _ _ _ _ hb _].
  exact (cfb_accP oneS (fun _ _ => oneS) (fun c' => self_G w (pushs (dec #|ce_doms c| c') γ) b)
    (fun c' => self_acc _ w _ b (hi _ hb)) (fun c' X hX => self_small _ w X _ b (hi _ hb) hX)).
Qed.

Lemma cfb_small (hi : forall t, inner t -> selfb t) X : AC.TSp (lvl w s0) X ->
  Qop g0 kn mdecl w X γ (tInd (mkInd c.(ce_kn) j0) uc args) ∈ 𝕍 (lvl w s0).
Proof.
  destruct cfb_parts as [_ _ _ _ _ hb _].
  exact (cfb_smallP (fun c' X hX => self_small _ w X _ b (hi _ hb) hX) X).
Qed.
End ContFieldB.

Lemma contb_atP_inner inner c ic uc args bs b :
  strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b) -> contb_atP inner c ic uc args -> inner b.
Proof.
  intros hst. unfold contb_atP. rw hst. cbn zeta. by move=> /andP[_ /andP[_ /andP[_ /andP[_ /andP[]]]]].
Qed.

Lemma cont_caseP inner (P : term -> SProp) t : contPb inner t ->
  (forall j0 uc args c co bs b,
     ce_lookupP (fun c' => contb_atP inner c' (mkInd c.(ce_kn) j0) uc args) cs (mkInd c.(ce_kn) j0) = Some c ->
     ce_getP (fun c' => contb_atP inner c' (mkInd c.(ce_kn) j0) uc args) G g0 cs hcs (mkInd c.(ce_kn) j0) = Some (existT _ c co) ->
     strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b) ->
     contb_atP inner c (mkInd c.(ce_kn) j0) uc args -> P (tInd (mkInd c.(ce_kn) j0) uc args)) -> P t.
Proof.
  intros hc0 k. destruct t; try discriminate. destruct ind as [mi j0].
  unfold contPb in hc0. destruct (ce_lookupP _ cs (mkInd mi j0)) as [c|] eqn:hl; [|discriminate].
  destruct (ce_lookupP_kn _ _ _ _ hl) as [ek hc]. cbn in ek. subst mi.
  destruct (ce_getP_lookupP _ G g0 cs hcs _ c hl) as [co eco].
  destruct (strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0))) as [[bs b]|] eqn:hst.
  - exact (k j0 _ _ c co bs b hl eco hst hc).
  - exfalso. unfold contb_atP in hc. rw hst in hc. move: hc. cbn zeta. by move=> /andP[_ /andP[_ /andP[_ /andP[_]]]].
Qed.

Lemma cont_case (P : term -> SProp) t : contb t ->
  (forall j0 uc args c co bs b,
     ce_lookupP (fun c' => contb_atP selfb c' (mkInd c.(ce_kn) j0) uc args) cs (mkInd c.(ce_kn) j0) = Some c ->
     ce_getP (fun c' => contb_atP selfb c' (mkInd c.(ce_kn) j0) uc args) G g0 cs hcs (mkInd c.(ce_kn) j0) = Some (existT _ c co) ->
     strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b) ->
     contb_at c (mkInd c.(ce_kn) j0) uc args -> P (tInd (mkInd c.(ce_kn) j0) uc args)) -> P t.
Proof. exact (cont_caseP selfb P t). Qed.

Lemma cont_acc w (hw : G w) γ t : contb t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (fAc w t) (fBc w t γ) (fGc w t γ).
Proof.
  intros hc. refine (cont_case (fun t => AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t)
    (fAc w t) (fBc w t γ) (fGc w t γ)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. cbv beta.
  unfold fAc, fBc, fGc, cont_dataP. cbv iota beta. rw eco. cbv iota beta. unfold cont_b. rw hst.
  exact (cfb_acc w γ j0 uc args c co bs b selfb hw hst hca (fun _ h => h)).
Qed.

Lemma cont_small w (hw : G w) X γ t : contb t -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hc hX. refine (cont_case (fun t => Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. exact (cfb_small w γ j0 uc args c co bs b selfb hw hst hca (fun _ h => h) X hX).
Qed.

Lemma fAc_small w (hw : G w) t : contb t -> fAc w t ∈ 𝕍 (lvl w s0).
Proof.
  intros hc. refine (cont_case (fun t => fAc w t ∈ 𝕍 (lvl w s0)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. cbv beta.
  unfold fAc, cont_dataP. cbv iota beta. rw eco. cbv iota beta.
  apply (small_cast _ _ _ (cfb_lvl w j0 uc args c bs b selfb hw hst hca)).
  apply setProd_typing; [exact (cg_hA _ (cfb_q w j0 uc args c bs b selfb hw hst hca))|apply oneS_in_univ].
Qed.

Lemma cont2_acc w (hw : G w) γ t : cont2b t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (fA2 w t) (fB2 w t γ) (fG2 w t γ).
Proof.
  intros hc. refine (cont_caseP contb (fun t => AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t)
    (fA2 w t) (fB2 w t γ) (fG2 w t γ)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. cbv beta.
  have hb := contb_atP_inner _ _ _ _ _ _ _ hst hca.
  unfold fA2, fB2, fG2, cont_dataP. cbv iota beta. rw eco. cbv iota beta. unfold cont_b. rw hst.
  exact (cfb_accP w γ j0 uc args c co bs b contb hw hst hca (fAc w b)
    (fun c' => fBc w b (pushs (dec #|ce_doms c| c') γ)) (fun c' => fGc w b (pushs (dec #|ce_doms c| c') γ))
    (fun c' => cont_acc w hw _ b hb) (fun c' X hX => cont_small w hw X _ b hb hX)).
Qed.

Lemma cont2_small w (hw : G w) X γ t : cont2b t -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hc hX. refine (cont_caseP contb (fun t => Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. have hb := contb_atP_inner _ _ _ _ _ _ _ hst hca.
  exact (cfb_smallP w γ j0 uc args c co bs b contb hw hst hca (fun c' X hX => cont_small w hw X _ b hb hX) X hX).
Qed.

Lemma fA2_small w (hw : G w) t : cont2b t -> fA2 w t ∈ 𝕍 (lvl w s0).
Proof.
  intros hc. refine (cont_caseP contb (fun t => fA2 w t ∈ 𝕍 (lvl w s0)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. cbv beta. have hb := contb_atP_inner _ _ _ _ _ _ _ hst hca.
  unfold fA2, cont_dataP. cbv iota beta. rw eco. cbv iota beta. unfold cont_b. rw hst.
  apply setProd_typing; [|exact (fAc_small w hw b hb)].
  apply (small_cast _ _ _ (cfb_lvl w j0 uc args c bs b contb hw hst hca)). exact (cg_hA _ (cfb_q w j0 uc args c bs b contb hw hst hca)).
Qed.

Lemma field0_acc w (hw : G w) γ t : field0b t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (fA0 w t) (fB0 w t γ) (fG0 w t γ).
Proof.
  intros hf. unfold fA0, fB0, fG0. destruct (selfb t) eqn:hs; [exact (self_acc _ w γ t hs)|].
  destruct (contb t) eqn:hc; [exact (cont_acc w hw γ t hc)|].
  destruct (cont2b t) eqn:hc2; [exact (cont2_acc w hw γ t hc2)|].
  unfold field0b, blkb in hf. rw hs hc hc2 in hf. cbn in hf. apply andb_prop in hf as [hf _].
  exact (qacc_free g0 kn mdecl _ w γ t hf).
Qed.

Lemma field0_small w (hw : G w) X γ t : field0b t -> AC.TSp (lvl w s0) X -> (forall m, γ m ∈ 𝕍 (lvl w s0)) ->
  Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hf hX hγ. unfold field0b, blkb in hf.
  destruct (selfb t) eqn:hs; [exact (self_small _ w X γ t hs hX)|].
  destruct (contb t) eqn:hc; [exact (cont_small w hw X γ t hc hX)|].
  destruct (cont2b t) eqn:hc2; [exact (cont2_small w hw X γ t hc2 hX)|].
  cbn in hf. apply andb_prop in hf as [hf1 hf2].
  refine (transpS (fun s => s ∈ 𝕍 _) (sym (Qop_free g0 kn mdecl w X γ t hf1)) _).
  apply orb_prop in hf2 as [hf2|hf2]; [exact (fsmall2b_sound w hw t γ hf2 hγ)|].
  exact (sub_small _ _ _ (betar_sub0 g0 w γ t) (fsmall2b_sound w hw _ γ hf2 hγ)).
Qed.

Lemma blkb_small w (hw : G w) X γ t : blkb t -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hf hX. unfold blkb in hf.
  destruct (selfb t) eqn:hs; [exact (self_small _ w X γ t hs hX)|].
  destruct (contb t) eqn:hc; [exact (cont_small w hw X γ t hc hX)|].
  exact (cont2_small w hw X γ t hf hX).
Qed.

(** Run 265: the delta-beta step, element-wise.  An element of the field
    gives the free arguments' domain conditions; the block arguments meet
    theirs by level. *)
Lemma darg_transp w (hw : G w) X X' γ s a : AC.TSp (lvl w s0) X' -> dargb s a ->
  interp (gV g0 kn mdecl (RX X)) w γ a ∈ interp_sort w s -> interp (gV g0 kn mdecl (RX X')) w γ a ∈ interp_sort w s.
Proof.
  intros hX' h ha. unfold dargb in h. destruct (no_ind_occ kn a) eqn:hn.
  - refine (transpS (fun z => z ∈ _) (sym (Qop_free g0 kn mdecl w X' γ a hn)) _).
    exact (transpS (fun z => z ∈ _) (Qop_free g0 kn mdecl w X γ a hn) ha).
  - destruct (Sort.is_propositional s) eqn:hp; [discriminate h|].
    destruct (lvl_leqcb φ s0 s) eqn:hl; [|discriminate h].
    exact (univ_in_sort w φ s0 s (hGφ w hw) _ hp hl (blkb_small w hw X' γ a h hX')).
Qed.

Lemma delta_head w X γ t c u args cb b : dspine t [] = Some (c, u, args) -> cdf c = Some cb -> cokb cb u ->
  cb.(cst_body) = Some b -> no_ind_occ kn (subst_instance u b) ->
  Qop g0 kn mdecl w X γ t ≡ qapps w (gV g0 kn mdecl (RX X)) γ
    (interp (gV g0 kn mdecl (RX X)) w γ (subst [] 0 (subst_instance u b))) args.
Proof.
  intros e hc hk hb hn. have h := dspine_sound w (gV g0 kn mdecl (RX X)) γ t [] c u args e.
  cbn [qapps] in h. unfold Qop. refine (trans h (fequal (fun F => qapps w _ γ F args) _)).
  rw PCUICLiftSubst.subst_empty. change ((gV g0 kn mdecl (RX X)).(g_const) c u w) with (g0.(g_const) c u w).
  refine (trans (hcb c cb b u w γ hc hk hb hn) _). exact (sym (Qop_free g0 kn mdecl w X γ _ hn)).
Qed.

Lemma delta_in w (hw : G w) γ t t' : deltab t = Some t' -> forall X, AC.TSp (lvl w s0) X -> forall x,
  x ∈ Qop g0 kn mdecl w X γ t -> x ∈ Qop g0 kn mdecl w X γ t' ∧
  (forall X', AC.TSp (lvl w s0) X' -> x ∈ Qop g0 kn mdecl w X' γ t' -> x ∈ Qop g0 kn mdecl w X' γ t).
Proof.
  unfold deltab. destruct (dspine t []) as [[[c u] args]|] eqn:e; [|discriminate].
  destruct (cdf c) as [cb|] eqn:hc; [|discriminate]. destruct (cokb cb u) eqn:hk; [|discriminate].
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate]. destruct (no_ind_occ kn (subst_instance u b)) eqn:hn; [|discriminate].
  intros ed X hX x hx.
  have eX := delta_head w X γ t c u args cb b e hc hk hb hn.
  have hx' := transpS (fun z => x ∈ z) eX hx.
  have hg := dbody_guard w dargb _ γ args _ [] t' _ x ed (eqS_refl _) hx'.
  split; [exact (transpS (fun z => x ∈ z) (dbody_eq w dargb _ γ args _ [] t' _ ed hg (eqS_refl _)) hx')|].
  intros X' hX' hx2.
  have hg' := dguard_transp w dargb _ (gV g0 kn mdecl (RX X')) γ args _ [] t' ed
    (fun s a h ha => darg_transp w hw X X' γ s a hX' h ha) hg.
  refine (transpS (fun z => x ∈ z) (sym (delta_head w X' γ t c u args cb b e hc hk hb hn)) _).
  exact (transpS (fun z => x ∈ z) (sym (dbody_eq w dargb _ γ args _ [] t' _ ed hg' (eqS_refl _))) hx2).
Qed.

Lemma acc_transfer m F F' A B g : (forall X, AC.TSp m X -> forall x, x ∈ F X -> x ∈ F' X ∧
    (forall X', AC.TSp m X' -> x ∈ F' X' -> x ∈ F X')) ->
  AC.AccR m F' A B g -> AC.AccR m F A B g.
Proof.
  intros h h' X hX x hx. destruct (h X hX x hx) as [h1 h2]. destruct (h' X hX x h1) as [a1 [a2 a3]].
  split; [exact a1|split; [exact a2|]]. intros X' hX' hb. exact (h2 X' hX' (a3 X' hX' hb)).
Qed.

Lemma field_dred t : field_okb t -> field0b (dred t) /\ (field0b t = false -> deltab t = Some (dred t)).
Proof.
  unfold field_okb, dred. destruct (field0b t) eqn:h0; [intros _; split; [exact h0|discriminate]|].
  destruct (deltab t) as [t'|]; [intros h; split; [exact h|reflexivity]|discriminate].
Qed.

Lemma field_acc w (hw : G w) γ t : field_okb t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (fA w t) (fB w t γ) (fG w t γ).
Proof.
  intros hf. destruct (field_dred t hf) as [h0 hd]. unfold fA, fB, fG.
  destruct (field0b t) eqn:e.
  - have ed : dred t = t by (unfold dred; rw e; reflexivity). rw ed. exact (field0_acc w hw γ t e).
  - refine (acc_transfer _ _ _ _ _ _ (delta_in w hw γ t _ (hd eq_refl)) (field0_acc w hw γ _ h0)).
Qed.

Lemma field_small w (hw : G w) X γ t : field_okb t -> AC.TSp (lvl w s0) X -> (forall m, γ m ∈ 𝕍 (lvl w s0)) ->
  Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hf hX hγ. destruct (field_dred t hf) as [h0 hd]. destruct (field0b t) eqn:e.
  - exact (field0_small w hw X γ t e hX hγ).
  - refine (sub_small _ _ _ _ (field0_small w hw X γ _ h0 hX hγ)).
    intros x hx. destruct (delta_in w hw γ t _ (hd eq_refl) X hX x hx) as [h _]. exact h.
Qed.

Lemma fA_small w (hw : G w) t : fA w t ∈ 𝕍 (lvl w s0).
Proof.
  unfold fA, fA0. set (t' := dred t). destruct (selfb t') eqn:hs; [apply oneS_in_univ|].
  destruct (contb t') eqn:hc; [exact (fAc_small w hw t' hc)|].
  destruct (cont2b t') eqn:hc2; [exact (fA2_small w hw t' hc2)|apply empty_in_univ].
Qed.

(** ** The block's fields, and its access data *)

Definition allfields : list term :=
  flat_map (fun idecl => flat_map (fun cdecl => map decl_type (ctel cdecl)) idecl.(ind_ctors)) mdecl.(ind_bodies).

Definition fld (j k i : nat) : term :=
  match nth_error mdecl.(ind_bodies) j with
  | Some idecl => match nth_error idecl.(ind_ctors) k with
    | Some cdecl => match nth_error (ctel cdecl) i with Some d => d.(decl_type) | None => tRel 0 end
    | None => tRel 0 end
  | None => tRel 0 end.

Definition qAb (w : valuation) : ZFSet := union_list (map (fA w) allfields).
Definition qB w j k i γ := fB w (fld j k i) γ.
Definition qG w j k i γ := fG w (fld j k i) γ.

Lemma fld_in j idecl k cdecl i d : nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  fld j k i = d.(decl_type) /\ In d.(decl_type) allfields.
Proof.
  intros hj hk hi. unfold fld. rw hj hk hi. split; [reflexivity|].
  apply in_flat_map. exists idecl. split; [exact (nth_error_In _ _ hj)|].
  apply in_flat_map. exists cdecl. split; [exact (nth_error_In _ _ hk)|].
  apply in_map. exact (nth_error_In _ _ hi).
Qed.

Lemma union_list_sub l a : In a l -> a ⊂ union_list l.
Proof.
  induction l as [|b l IH]; cbn; [easy|]. intros [->|h] x hx; apply inSetUnion; [left; exact hx|right; exact (IH h x hx)].
Qed.

Lemma qAb_small w (hw : G w) : qAb w ∈ 𝕍 (lvl w s0).
Proof.
  unfold qAb. apply union_list_in_univ. induction allfields as [|t l IH]; cbn; [exact ttS|].
  exact (mkAndS (fA_small w hw t) IH).
Qed.

Definition block_okb : bool :=
  (if (if (if (if (if (if forallb field_okb allfields then forallb (qbody_ok kn mdecl) mdecl.(ind_bodies) else false) then qass_tel mdecl.(ind_params) else false) then (#|mdecl.(ind_params)| =? mdecl.(ind_npars)) else false) then qsortsb s0 (ptel mdecl) else false) then negb (Sort.is_propositional s0) else false) then (subst_instance_sort (abstract_ind_instance mdecl) s0 == s0) else false).

Context (hb : block_okb).

Lemma block_parts : [/\ forallb field_okb allfields, forallb (qbody_ok kn mdecl) mdecl.(ind_bodies),
  qass_tel mdecl.(ind_params), #|mdecl.(ind_params)| = mdecl.(ind_npars),
  qsortsb s0 (ptel mdecl), Sort.is_propositional s0 = false &
  subst_instance_sort (abstract_ind_instance mdecl) s0 = s0].
Proof.
  move: hb. unfold block_okb. intros h.
  apply andb_prop in h as [h h7]. apply andb_prop in h as [h h6]. apply andb_prop in h as [h h5].
  apply andb_prop in h as [h h4]. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
  split; try assumption; [exact (proj1 (Nat.eqb_eq _ _) h4)|exact (negbTE h6)|exact (eqb_eq _ _ h7)].
Qed.

Definition qGp (w : valuation) (pv : list ZFSet) : SProp := forall i, nth i pv ∅ ∈ 𝕍 (lvl w s0).

Lemma block_hinv w w' : vagree w w' -> lvl w s0 = lvl w' s0.
Proof. intros h. unfold lvl. now rw (to_csort_agree w w' s0 h). Qed.

Lemma block_hwa w : lvl (subst_instance_valuation (abstract_ind_instance mdecl) w) s0 = lvl w s0.
Proof. destruct block_parts as [? ? ? ? ? ? h]. rw -lvl_subst_instance. now rw h. Qed.

Lemma block_hacc w j idecl k cdecl i d γ : G w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ d.(decl_type)) (qAb w) (qB w j k i γ) (qG w j k i γ).
Proof.
  intros hw hj hk hi. destruct (fld_in j idecl k cdecl i d hj hk hi) as [ef hin].
  unfold qB, qG. rw ef. destruct block_parts as [hf ? ? ? ? ? ?].
  apply (acc_widen _ _ (fA w d.(decl_type))).
  - apply union_list_sub. apply in_map. exact hin.
  - apply (field_acc w hw). exact (proj1 (forallb_forall _ _) hf _ hin).
Qed.

Lemma block_hfs w j idecl k cdecl i d X pv bs : G w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  qGp w pv -> #|bs| = i -> (forall b, In b bs -> b ∈ 𝕍 (lvl w s0)) -> AC.TSp (lvl w s0) X ->
  Qop g0 kn mdecl w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 (lvl w s0).
Proof.
  intros hw hj hk hi hp _ hbs hX. destruct (fld_in j idecl k cdecl i d hj hk hi) as [_ hin].
  destruct block_parts as [hf ? ? ? ? ? ?].
  apply (field_small w hw); [exact (proj1 (forallb_forall _ _) hf _ hin)|exact hX|].
  apply pushl_small; [apply pushl_small; [intros; apply empty_in_univ|exact hp]|].
  intros m. destruct (Nat.lt_ge_cases m #|bs|) as [h|h].
  - apply hbs. apply nth_In. exact h.
  - rw nth_overflow; [exact h|]. apply empty_in_univ.
Qed.

Lemma block_hGp_in R w pv : #|pv| = mdecl.(ind_npars) -> tsat (gV g0 kn mdecl R) w (ptel mdecl) junk pv -> qGp w pv.
Proof.
  intros hl ht. destruct block_parts as [? ? ? hn hq hs ?].
  refine (tsat_sorts _ w s0 hs _ hq junk pv _ ht). unfold ptel. rw List.length_rev. lia.
Qed.

Theorem block_ctor_mono : ctor_mono_on g0 kn mdecl G.
Proof.
  destruct block_parts as [? hbo hpa hn ? ? ?].
  refine (qnested_ctor_mono g0 kn mdecl qGp G hGc (fun w => lvl w s0) qAb qAb_small qB qG block_hacc block_hfs
    (fun j idecl h => proj1 (forallb_forall _ _) hbo _ (nth_error_In _ _ h)) hg0 block_hinv block_hwa
    _ _ hpa hn block_hGp_in).
  - intros w w' pv h hp i. rw -(block_hinv w w' h). exact (hp i).
  - intros w pv. split; intros hp i; [rw -(block_hwa w)|rw (block_hwa w)]; exact (hp i).
Qed.

Theorem block_small w (hw : G w) j args :
  fib (bbnd mdecl (subst_instance_valuation (abstract_ind_instance mdecl) w))
    (block_lfp g0 kn mdecl (subst_instance_valuation (abstract_ind_instance mdecl) w)) j args ∈ 𝕍 (lvl w s0).
Proof.
  destruct block_parts as [? hbo hpa hn ? ? ?].
  refine (qnested_lfp_small g0 kn mdecl qGp G hGc (fun w => lvl w s0) qAb qAb_small qB qG block_hacc block_hfs
    (fun j idecl h => proj1 (forallb_forall _ _) hbo _ (nth_error_In _ _ h)) hg0 block_hinv block_hwa
    _ _ hpa hn block_hGp_in w hw j args).
  - intros w1 w' pv h hp i. rw -(block_hinv w1 w' h). exact (hp i).
  - intros w1 pv. split; intros hp i; [rw -(block_hwa w1)|rw (block_hwa w1)]; exact (hp i).
Qed.
End Block.

(** ** Earlier recursive blocks (run 260)

    The first inductive declaration of a name in an environment, kept when
    its block is recursive: its types lie in the bound [bbnd] of the
    block. *)
Fixpoint ind_find (kn : kername) (decls : global_declarations) : option mutual_inductive_body :=
  match decls with
  | [] => None
  | (kn', InductiveDecl md) :: rest => if kn == kn' then Some md else ind_find kn rest
  | (kn', ConstantDecl _) :: rest => if kn == kn' then None else ind_find kn rest
  end.

Definition bf_of (decls : global_declarations) (kn : kername) : option mutual_inductive_body :=
  match ind_find kn decls with
  | Some md => Some md
  | None => None
  end.

Lemma bf_of_ok decls kn md j idecl u w args : bf_of decls kn = Some md ->
  nth_error md.(ind_bodies) j = Some idecl ->
  block_noocc kn md = false \/ Sort.is_propositional idecl.(ind_sort) = true ->
  (genv_of decls).(g_ind) (mkInd kn j) u w args ⊂ bbnd md (subst_instance_valuation u w) j.
Proof.
  unfold bf_of. induction decls as [|[kn' [cb|md']] rest IH]; cbn; try discriminate.
  - destruct (kn == kn'); [discriminate|exact IH].
  - unfold ind_of. cbn. destruct (kn == kn') eqn:e.
    + apply eqb_eq in e. subst kn'. intros h hj hc. injection h as e'. subst md'.
      unfold bbnd. rw hj. destruct (block_noocc kn md) eqn:hn.
      * destruct hc as [hc|hc]; [discriminate|]. intros x hx.
        apply ZFincomp in hx. destruct hx as [hx _]. apply ZFincomp in hx.
        destruct hx as [hx _]. unfold ind_carrier in hx. rw hc in hx. rw hc. exact hx.
      * intros x hx. apply ZFincomp in hx. rw hj in hx. exact (fstS hx).
    + exact IH.
Qed.


(** The first constant declaration of a name (run 261). *)
Fixpoint cst_find (kn : kername) (decls : global_declarations) : option constant_body :=
  match decls with
  | [] => None
  | (kn', ConstantDecl cb) :: rest => if kn == kn' then Some cb else cst_find kn rest
  | (kn', InductiveDecl _) :: rest => if kn == kn' then None else cst_find kn rest
  end.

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

End ModelNestedAuto.
