(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContAuto ModelConstSmall ModelPCUICLemmas ModelSatClos ModelNestedAuto ModelContKind.

(** * Redex kinds of family containers, and the registration chain (run 269)

    The β and ζ field kinds (a kind under a redex or a let), packed kinds
    ([kpack]) and their combinators, and the registration of blocks as
    containers ([regkb] .. [cs_env], moved here from [ModelContKind] so
    that the registration kind can use the redex kinds).

    Not in the hot [Include] chain. *)

Module ModelContRedex (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelContKind.ModelContKind Z C.
Import L.
Set Default Goal Selector "!".

(** ** β: a redex [(λ x1..xn. b) a1 .. an] denotes a guarded comprehension

    (Run 268 prototype Q2b, landed in run 269.)  [app] of a [lam] outside
    its domain is empty, so a redex is its body at the arguments,
    restricted by the family-independent guard that each argument lies in
    its domain ([q_app_lam_eq], [lamsI_apps]).  The β kind [βb] wraps any
    inner kind [ib]; the guard is carried by [acc_guard] and [comp_small].
    The ζ kind [ζb] is an equation ([zeta_eq]). *)

Lemma q_comp_ext S S' (Q Q' : SProp) : S ≡ S' -> (Q -> Q') -> (Q' -> Q) -> { y ϵ S ∣ Q } ≡ { y ϵ S' ∣ Q' }.
Proof.
  intros e h1 h2. destruct e. apply ZFext.
  - intros z hz. apply ZFincomp in hz. apply ZFincomp. split; [exact (fstS hz)|exact (h1 (sndS hz))].
  - intros z hz. apply ZFincomp in hz. apply ZFincomp. split; [exact (fstS hz)|exact (h2 (sndS hz))].
Qed.

Lemma q_comp_true S : S ≡ { y ϵ S ∣ TrueS }.
Proof.
  apply ZFext; intros z hz; [apply ZFincomp; split; [exact hz|exact ttS]|].
  apply ZFincomp in hz. exact (fstS hz).
Qed.

Lemma q_comp_comp S (Q1 Q2 : SProp) : { y ϵ { z ϵ S ∣ Q1 } ∣ Q2 } ≡ { y ϵ S ∣ Q2 ∧ Q1 }.
Proof.
  apply ZFext; intros z hz; apply ZFincomp in hz; apply ZFincomp.
  - destruct hz as [hz h2]. apply ZFincomp in hz. destruct hz as [hz h1]. split; [exact hz|split; [exact h2|exact h1]].
  - destruct hz as [hz [h2 h1]]. split; [apply ZFincomp; split; [exact hz|exact h1]|exact h2].
Qed.

Lemma q_comp_holds S (Q : SProp) : Q -> { y ϵ S ∣ Q } ≡ S.
Proof.
  intros hq. apply ZFext; intros z hz; [apply ZFincomp in hz; exact (fstS hz)|].
  apply ZFincomp. split; [exact hz|exact hq].
Qed.

(** Application of a guarded graph. *)
Lemma q_app_guard F (Q : SProp) a : app ({ z ϵ F ∣ Q }) a ≡ { y ϵ app F a ∣ Q }.
Proof.
  apply ZFext.
  - intros z hz. apply ZFincomp. split.
    + refine (app_mono _ _ _ _ _ hz). intros p hp. apply ZFincomp in hp. exact (fstS hp).
    + destruct (app_elem _ _ _ hz) as [p hp]. apply ZFincomp in hp. exact (sndS hp).
  - intros z hz. apply ZFincomp in hz. destruct hz as [hz hq].
    exact (transpS (fun F => z ∈ app F a) (sym (q_comp_holds F Q hq)) hz).
Qed.

(** The redex: the body at the argument, guarded by the argument being in the domain. *)
Lemma q_app_lam_eq A f a : app (lam A f) a ≡ { y ϵ f a ∣ a ∈ A }.
Proof.
  apply ZFext.
  - intros z hz. apply ZFincomp. split; [exact (app_lam_sub A f a z hz)|exact (app_lam_dom A f a z hz)].
  - intros z hz. apply ZFincomp in hz. destruct hz as [hz ha].
    exact (transpS (fun s => z ∈ s) (sym (app_lam A f a ha)) hz).
Qed.

Definition q_appsS (F : ZFSet) (l : list ZFSet) : ZFSet := fold_left app l F.

Lemma appsS_guard F (Q : SProp) l : q_appsS ({ z ϵ F ∣ Q }) l ≡ { y ϵ q_appsS F l ∣ Q }.
Proof.
  induction l as [|a l IH] in F |- *; cbn; [reflexivity|].
  refine (trans (fequal (fun s => q_appsS s l) (q_app_guard F Q a)) _). exact (IH (app F a)).
Qed.

Section Spine.
Context (g0 : genv) (hg0 : genv_ok g0) (kn : kername) (mdecl : mutual_inductive_body).
Let gb := block_base g0 kn mdecl.

Fixpoint q_dguard (w : valuation) (γ : nat -> ZFSet) (bs : list lbind) (avs : list ZFSet) : SProp :=
  match bs, avs with
  | (_, _, _, D, _) :: bs, a :: avs => a ∈ interp gb w γ D ∧ q_dguard w (scons a γ) bs avs
  | _, _ => TrueS
  end.

Lemma lamsI_apps w bs : forall γ f avs, #|bs| = #|avs| ->
  q_appsS (lamsI g0 kn mdecl w γ bs f) avs ≡ { y ϵ f (pushs avs γ) ∣ q_dguard w γ bs avs }.
Proof.
  induction bs as [|[[[[na sA] sB] D] Bt] bs IH]; intros γ f [|a avs]; cbn; try discriminate; intros hl.
  - exact (q_comp_true _).
  - refine (trans (fequal (fun s => q_appsS s avs) (q_app_lam_eq _ _ a)) _).
    refine (trans (appsS_guard _ _ avs) _).
    refine (trans (q_comp_ext _ _ _ _ (IH (scons a γ) f avs ltac:(lia)) (fun h => h) (fun h => h)) _).
    refine (trans (q_comp_comp _ _ _) _). apply q_comp_ext; [reflexivity|intros h; exact h|intros h; exact h].
Qed.

(** Application spines. *)
Definition q_sarg (n : stkn) : term := let '(_, _, _, _, _, a) := n in a.
Definition q_snp (n : stkn) : bool := let '(_, _, sB, _, _, _) := n in negb (Sort.is_propositional sB).

Fixpoint q_unapp (t : term) : term * list stkn :=
  match t with
  | tApp na sA sB A B h a => let '(h0, stk) := q_unapp h in (h0, stk ++ [(na, sA, sB, A, B, a)])
  | _ => (t, [])
  end.

Lemma q_mkst_snoc h stk na sA sB A B a : mkst h (stk ++ [(na, sA, sB, A, B, a)]) = tApp na sA sB A B (mkst h stk) a.
Proof. induction stk as [|[[[[[na' sA'] sB'] A'] B'] a'] stk IH] in h |- *; cbn; [reflexivity|]. apply IH. Qed.

Lemma unapp_spec t h stk : q_unapp t = (h, stk) -> t = mkst h stk.
Proof.
  induction t in h, stk |- *; cbn; try (intros [= -> <-]; reflexivity).
  destruct (q_unapp t3) as [h0 stk0] eqn:e. intros [= <- <-]. rw q_mkst_snoc. now rw -(IHt3 _ _ eq_refl).
Qed.

Lemma interp_mkst g w γ h stk : forallb q_snp stk ->
  interp g w γ (mkst h stk) ≡ q_appsS (interp g w γ h) (map (fun n => interp g w γ (q_sarg n)) stk).
Proof.
  induction stk as [|[[[[[na sA] sB] A] B] a] stk IH] in h |- *; cbn; [reflexivity|].
  intros hh. apply andb_prop in hh as [hs hr]. refine (trans (IH _ hr) _). cbn [interp].
  destruct (Sort.is_propositional sB); [discriminate|reflexivity].
Qed.

(** The beta kind over a base kind [ib]. *)
Context (upc : ZFSet -> list ZFSet) (H : valuation -> Prop) (nw : valuation -> nat)
  (ib : nat -> term -> bool) (iF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet)
  (iA : valuation -> nat -> term -> ZFSet) (iB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet)
  (ig : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet)
  (hi : fkind_ok gb kn mdecl upc H nw ib iF iA iB ig).

Definition q_lbok (bd : lbind) : bool :=
  let '(_, _, sB, D, _) := bd in negb (Sort.is_propositional sB) && no_ind_occ kn D.

Lemma lbok_ok bs : forallb q_lbok bs -> Forall (lbind_ok kn) bs.
Proof.
  induction bs as [|[[[[na sA] sB] D] Bt] bs IH]; cbn; [constructor|].
  intros hh. apply andb_prop in hh as [hh hr]. apply andb_prop in hh as [h1 h2]. constructor; [split; [now destruct (Sort.is_propositional sB)|exact h2]|exact (IH hr)].
Qed.

(** [Some (bs, b, stk)] for [strip_up t = (λ bs. b) stk] with [#|bs| = #|stk| > 0]. *)
Definition q_bview (t : term) : option (list lbind * term * list stkn) :=
  let '(h, stk) := q_unapp (strip_up t) in
  match stk with [] => None | _ =>
  match strip_lams #|stk| h with Some (bs, b) => Some (bs, b, stk) | None => None end end.

Lemma bview_spec t bs b stk : q_bview t = Some (bs, b, stk) -> strip_up t = mkst (lams bs b) stk /\ #|bs| = #|stk|.
Proof.
  unfold q_bview. destruct (q_unapp (strip_up t)) as [h stk0] eqn:e. destruct stk0 as [|n0 stk0]; [discriminate|].
  destruct (strip_lams _ h) as [[bs' b']|] eqn:es; [|discriminate]. intros [= <- <- <-].
  split; [rw (unapp_spec _ _ _ e); now rw (strip_lams_spec _ _ _ _ es)|exact (strip_lams_len _ _ _ _ es)].
Qed.

Definition βb (k : nat) (t : term) : bool :=
  match q_bview t with
  | Some (bs, b, stk) => forallb q_snp stk && forallb (fun n => free_t kn mdecl k (q_sarg n)) stk &&
      lams_ft kn mdecl k bs && forallb q_lbok bs && ib (k + #|bs|) b
  | None => false end.
Definition βavs w γ (stk : list stkn) : list ZFSet := map (fun n => interp gb w γ (q_sarg n)) stk.
Definition βF w Z γ k t : ZFSet :=
  match q_bview t with
  | Some (bs, b, stk) => q_appsS (lamsI g0 kn mdecl w γ bs (fun γ1 => iF w Z γ1 (k + #|bs|) b)) (βavs w γ stk)
  | None => ∅ end.
Definition βA w k t : ZFSet := match q_bview t with Some (bs, b, _) => iA w (k + #|bs|) b | None => ∅ end.
Definition βB w γ k t : ZFSet -> ZFSet :=
  match q_bview t with Some (bs, b, stk) => iB w (pushs (βavs w γ stk) γ) (k + #|bs|) b | None => fun _ => ∅ end.
Definition βg w γ k t : ZFSet -> ZFSet -> ZFSet :=
  match q_bview t with Some (bs, b, stk) => ig w (pushs (βavs w γ stk) γ) (k + #|bs|) b | None => fun _ _ => ∅ end.

Lemma βF_eq w Z γ k bs b stk : #|bs| = #|stk| ->
  q_appsS (lamsI g0 kn mdecl w γ bs (fun γ1 => iF w Z γ1 (k + #|bs|) b)) (βavs w γ stk) ≡
  { y ϵ iF w Z (pushs (βavs w γ stk) γ) (k + #|bs|) b ∣ q_dguard w γ bs (βavs w γ stk) }.
Proof. intros hl. apply lamsI_apps. unfold βavs. now rw length_map. Qed.

Lemma args_IR g1 w1 g2 w2 (hIR : IR kn mdecl g1 w1 g2 w2) k γ γ' stk :
  forallb (fun n => free_t kn mdecl k (q_sarg n)) stk -> (forall i, (i =? k) = false -> γ i ≡ γ' i) ->
  map (fun n => interp g1 w1 γ (q_sarg n)) stk ≡ map (fun n => interp g2 w2 γ' (q_sarg n)) stk.
Proof.
  intros ha hd. induction stk as [|n stk IH]; cbn in *; [reflexivity|].
  apply andb_prop in ha as [h1 h2]. exact (fequal2 cons (hIR k _ γ γ' h1 hd) (IH h2)).
Qed.

Lemma β_ok : fkind_ok gb kn mdecl upc H nw βb βF βA βB βg.
Proof.
  split; unfold βb, βF, βA, βB, βg.
  - intros w hw γ k t hb. destruct (q_bview t) as [[[bs b] stk]|] eqn:ev; [|discriminate].
    destruct (bview_spec _ _ _ _ ev) as [_ hl].
    apply andb_prop in hb as [hb0 hb]. clear hb0.
    refine (AccR_ext_T _ _ _ _ _ _ (fun Z _ => sym (βF_eq w Z γ k bs b stk hl)) _).
    exact (acc_guard _ _ _ _ _ _ (ko_acc hi w hw _ _ _ hb)).
  - intros w Z γ k t hw hZ hb. destruct (q_bview t) as [[[bs b] stk]|] eqn:ev; [|discriminate].
    destruct (bview_spec _ _ _ _ ev) as [_ hl].
    apply andb_prop in hb as [hb0 hb]. clear hb0.
    refine (transpS (fun s => s ∈ 𝕍 (nw w)) (sym (βF_eq w Z γ k bs b stk hl)) _).
    apply comp_small. exact (ko_small hi w Z _ _ _ hw hZ hb).
  - intros w k t hw hb. destruct (q_bview t) as [[[bs b] stk]|] eqn:ev; [|discriminate].
    apply andb_prop in hb as [hb0 hb]. clear hb0. exact (ko_A hi w _ _ hw hb).
  - intros R w Pv Z hX k t γ γ' hb hd hP. destruct (q_bview t) as [[[bs b] stk]|] eqn:ev; [|discriminate].
    destruct (bview_spec _ _ _ _ ev) as [et hl].
    apply andb_prop in hb as [hb0 hb]. apply andb_prop in hb0 as [hb0 hok]. apply andb_prop in hb0 as [hb0 hft]. apply andb_prop in hb0 as [hs ha].
    rw -(interp_strip_up0 (gV gb kn mdecl R) w γ' t) et.
    refine (trans _ (sym (interp_mkst _ _ _ _ _ hs))).
    refine (trans _ (fequal (q_appsS _) (args_IR _ _ _ _ (IR_gV gb kn mdecl R w) k γ γ' stk ha hd))). apply (fequal (fun F => q_appsS F _)).
    apply (lamsI_gV g0 kn mdecl R w γ γ' bs b k (k + #|bs|) _ eq_refl hft (lbok_ok _ hok) hd).
    intros γ1 γ1' h1 h2. exact (ko_ag hi R w Pv Z hX _ _ γ1 γ1' hb h1 (trans h2 hP)).
  - intros w w' hv Z γ k t hb. destruct (q_bview t) as [[[bs b] stk]|] eqn:ev; [|discriminate].
    apply andb_prop in hb as [hb0 hb]. apply andb_prop in hb0 as [hb0 hok]. apply andb_prop in hb0 as [hb0 hft]. apply andb_prop in hb0 as [hs ha].
    refine (trans _ (fequal (q_appsS _) (args_IR _ _ _ _ (IR_vagree gb kn mdecl (block_base_ok g0 kn mdecl hg0) w w' hv) k γ γ stk ha (fun _ _ => eqS_refl _)))). apply (fequal (fun F => q_appsS F _)).
    apply (lamsI_IR g0 kn mdecl w w' (IR_vagree gb kn mdecl (block_base_ok g0 kn mdecl hg0) w w' hv) γ bs k _ _ hft).
    intros γ1. exact (ko_v hi w w' hv Z γ1 _ _ hb).
  - intros w Z γ k t hb. destruct (q_bview t) as [[[bs b] stk]|] eqn:ev; [|discriminate].
    apply andb_prop in hb as [hb0 hb]. apply andb_prop in hb0 as [hb0 hok]. apply andb_prop in hb0 as [hb0 hft]. apply andb_prop in hb0 as [hs ha].
    refine (trans _ (fequal (q_appsS _) (args_IR _ _ _ _ (IR_wa gb kn mdecl (block_base_ok g0 kn mdecl hg0) w) k γ γ stk ha (fun _ _ => eqS_refl _)))). apply (fequal (fun F => q_appsS F _)).
    apply (lamsI_IR g0 kn mdecl _ w (IR_wa gb kn mdecl (block_base_ok g0 kn mdecl hg0) w) γ bs k _ _ hft).
    intros γ1. exact (ko_wa hi w Z γ1 _ _ hb).
Qed.

(** ζ: a let denotes its body at the value of its definiens (an equation). *)
Definition ζb (k : nat) (t : term) : bool :=
  match strip_up t with tLetIn _ _ b _ t' _ => free_t kn mdecl k b && ib (S k) t' | _ => false end.
Definition ζF w Z γ k t : ZFSet :=
  match strip_up t with tLetIn _ _ b _ t' _ => iF w Z (scons (interp gb w γ b) γ) (S k) t' | _ => ∅ end.
Definition ζA w k t : ZFSet := match strip_up t with tLetIn _ _ b _ t' _ => iA w (S k) t' | _ => ∅ end.
Definition ζB w γ k t : ZFSet -> ZFSet :=
  match strip_up t with tLetIn _ _ b _ t' _ => iB w (scons (interp gb w γ b) γ) (S k) t' | _ => fun _ => ∅ end.
Definition ζg w γ k t : ZFSet -> ZFSet -> ZFSet :=
  match strip_up t with tLetIn _ _ b _ t' _ => ig w (scons (interp gb w γ b) γ) (S k) t' | _ => fun _ _ => ∅ end.

Lemma ζ_ok : fkind_ok gb kn mdecl upc H nw ζb ζF ζA ζB ζg.
Proof.
  split; unfold ζb, ζF, ζA, ζB, ζg.
  - intros w hw γ k t hb. destruct (strip_up t); try discriminate. apply andb_prop in hb as [_ hb].
    exact (ko_acc hi w hw _ _ _ hb).
  - intros w Z γ k t hw hZ hb. destruct (strip_up t); try discriminate. apply andb_prop in hb as [_ hb].
    exact (ko_small hi w Z _ _ _ hw hZ hb).
  - intros w k t hw hb. destruct (strip_up t); try discriminate. apply andb_prop in hb as [_ hb].
    exact (ko_A hi w _ _ hw hb).
  - intros R w Pv Z hX k t γ γ' hb hd hP. rw -(interp_strip_up0 (gV gb kn mdecl R) w γ' t).
    destruct (strip_up t); try discriminate. apply andb_prop in hb as [hf hb]. cbn [interp].
    refine (ko_ag hi R w Pv Z hX _ _ _ _ hb _ hP).
    intros [|i] hi'; cbn; [exact (IR_gV gb kn mdecl R w k _ γ γ' hf hd)|exact (hd i hi')].
  - intros w w' hv Z γ k t hb. destruct (strip_up t); try discriminate. apply andb_prop in hb as [hf hb].
    refine (trans (ko_v hi w w' hv Z _ _ _ hb) _).
    exact (fequal (fun a => iF w' Z (scons a γ) (S k) _)
      (IR_vagree gb kn mdecl (block_base_ok g0 kn mdecl hg0) w w' hv k _ γ γ hf (fun _ _ => eqS_refl _))).
  - intros w Z γ k t hb. destruct (strip_up t); try discriminate. apply andb_prop in hb as [hf hb].
    refine (trans (ko_wa hi w Z _ _ _ hb) _).
    exact (fequal (fun a => iF w Z (scons a γ) (S k) _)
      (IR_wa gb kn mdecl (block_base_ok g0 kn mdecl hg0) w k _ γ γ hf (fun _ _ => eqS_refl _))).
Qed.
End Spine.

(** ι: a match on a constructor whose value carries tag [k] denotes branch [k]
    at the branch values (an equation; no guard). *)
Lemma iota_eq g v γ ci (p : predicate term) ind k u args brs br e :
  Sort.is_propositional p.(psort) = false ->
  g.(g_ctor) ind k u v (map (interp g v γ) args) ≡ ⟨ tag k ; e ⟩ ->
  nth_error brs k = Some br ->
  interp g v γ (tCase ci p (tConstruct ind k u args) brs) ≡
  interp g v (ctx_env #|br.(bcontext)| (g.(g_branch) ci.(ci_ind) k p.(puinst) v
      (map (interp g v γ) p.(pparams)) ⟨ tag k ; e ⟩) γ) br.(bbody).
Proof.
  intros hp hc hk. rw interp_tCase hp. unfold case_val. cbn [interp].
  refine (trans (fequal (fun cv => case_sel cv (mapi (fun k br => interp g v (ctx_env #|bcontext br|
     (g_branch g (ci_ind ci) k (puinst p) v (map (interp g v γ) (pparams p)) cv) γ) (bbody br)) brs)) hc) _).
  refine (trans (case_sel_ctor k e _ _) _).
  - rw mapi_length. apply nth_error_Some. now rw hk.
  - rw nth_nth_error nth_error_mapi hk. reflexivity.
Qed.

(** ζ, as an equation of [interp]. *)
Lemma zeta_eq g v γ na sA b B t T :
  interp g v γ (tLetIn na sA b B t T) = interp g v (scons (interp g v γ b) γ) t.
Proof. reflexivity. Qed.

(** ** Registering a block as a container, and the environment's containers

    Run 263: a field may also pass the environment check [fsmall2b] with
    the earlier blocks [bf_of rest], the constants [cst_find] and the
    constraints [clos_cs φ s0].  The check is switched by [xo]: [xo = None]
    is the run-262 registration, sound at every valuation; [xo = Some φ] is
    sound on a guard set satisfying [φ] on which the earlier blocks are
    small and the constants typed ([orc_ok], from the models of the
    tails). *)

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
    decided under [φ] only.  Run 269: a base shape or a lifted one may sit
    under a β-redex or a let ([βb], [ζb]). *)
Definition regk0 kn mdecl m : nat -> term -> bool :=
  let b := bkb kn mdecl m in okb b (okb (βb kn mdecl b) (ζb kn mdecl b)).
Definition regk1 cs kn mdecl s0 φ m : nat -> term -> bool :=
  let b := regk0 kn mdecl m in okb b (lkb kn mdecl cs s0 φ b).
Definition regkb xo cs kn mdecl p1 s0 : nat -> term -> bool :=
  match xo with
  | None => fun _ _ => false
  | Some φ => let m := famm mdecl p1 s0 in
      let b := lkb kn mdecl cs s0 φ (regk1 cs kn mdecl s0 φ m) in
      okb b (okb (βb kn mdecl b) (ζb kn mdecl b))
  end.

(** A kind with its data (run 269): the combinators of [CKind] and of the
    β/ζ kinds, packed. *)
Record kpack (gb : genv) (kn : kername) (mdecl : mutual_inductive_body) (upc : ZFSet -> list ZFSet)
  (H : valuation -> Prop) (nw : valuation -> nat) (kb : nat -> term -> bool) : Type := {
  kpF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet;
  kpA : valuation -> nat -> term -> ZFSet;
  kpB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet;
  kpg : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet;
  kp_ok : fkind_ok gb kn mdecl upc H nw kb kpF kpA kpB kpg }.
Arguments kpF {gb kn mdecl upc H nw kb}. Arguments kpA {gb kn mdecl upc H nw kb}.
Arguments kpB {gb kn mdecl upc H nw kb}. Arguments kpg {gb kn mdecl upc H nw kb}.
Arguments kp_ok {gb kn mdecl upc H nw kb}.

Section KPack.
Context (g0 : genv) (hg0 : genv_ok g0) (kn : kername) (mdecl : mutual_inductive_body) (upc : ZFSet -> list ZFSet)
  (H : valuation -> Prop) (nw : valuation -> nat).
Let gb := block_base g0 kn mdecl.

Definition kp_or b1 b2 (k1 : kpack gb kn mdecl upc H nw b1) (k2 : kpack gb kn mdecl upc H nw b2) :
  kpack gb kn mdecl upc H nw (okb b1 b2) :=
  {| kp_ok := ok_ok g0 kn mdecl upc b1 b2 _ _ _ _ _ _ _ _ H nw (kp_ok k1) (kp_ok k2) |}.

Definition kp_β ib (k : kpack gb kn mdecl upc H nw ib) : kpack gb kn mdecl upc H nw (βb kn mdecl ib) :=
  {| kp_ok := β_ok g0 hg0 kn mdecl upc H nw ib _ _ _ _ (kp_ok k) |}.

Definition kp_ζ ib (k : kpack gb kn mdecl upc H nw ib) : kpack gb kn mdecl upc H nw (ζb kn mdecl ib) :=
  {| kp_ok := ζ_ok g0 hg0 kn mdecl upc H nw ib _ _ _ _ (kp_ok k) |}.

(** A kind, also under one redex or let. *)
Definition kp_red ib (k : kpack gb kn mdecl upc H nw ib) :
  kpack gb kn mdecl upc H nw (okb ib (okb (βb kn mdecl ib) (ζb kn mdecl ib))) :=
  kp_or _ _ k (kp_or _ _ (kp_β ib k) (kp_ζ ib k)).
End KPack.

Section RegKind.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (cs : list centry) (G : valuation -> Prop)
  (hGc : gclosed G) (hcs : cont_env G g0 cs) (s0 : sort) (φ : UnivConstraintSet.t)
  (hGφ : forall w, G w -> satisfies w φ) (m : nat) (hg0 : genv_ok g0).
Let gb := block_base g0 kn mdecl.
Let K b := kpack gb kn mdecl (dec m) G (fun w => lvl w s0) b.

Lemma rk_hpc : forall vs, #|vs| = m -> dec m (enc vs) ≡ vs.
Proof. intros vs <-. exact (dec_enc vs). Qed.

Definition kp_lift ib (k : K ib) : K (lkb kn mdecl cs s0 φ ib) :=
  {| kp_ok := lk_ok g0 hg0 kn mdecl (dec m) cs G hGc hcs s0 φ hGφ ib _ _ _ _ (kp_ok k) |}.

Definition kp_base : K (bkb kn mdecl m) :=
  {| kp_ok := bk_ok g0 hg0 kn mdecl m enc (dec m) rk_hpc G (fun w => lvl w s0) |}.

Definition rk0 : K (regk0 kn mdecl m) := kp_red g0 hg0 kn mdecl _ G _ _ kp_base.
Definition rk1 : K (regk1 cs kn mdecl s0 φ m) := kp_or g0 kn mdecl _ G _ _ _ rk0 (kp_lift _ rk0).
Definition rk_pack : K (let b := lkb kn mdecl cs s0 φ (regk1 cs kn mdecl s0 φ m) in
    okb b (okb (βb kn mdecl b) (ζb kn mdecl b))) :=
  kp_red g0 hg0 kn mdecl _ G _ _ (kp_lift _ rk1).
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
        (kp_ok (rk_pack (genv_of rest) kn mdecl _ G hGc hcs s0 φ (hφ φ eq_refl) _ (genv_of_ok rest))) (mkInd kn j) u v eq_refl).
    + exact (fam_ccompG_envg rest kn mdecl p1 nq _ s0 G hGc hfs0 _ (regleb_sound _ G hφ s0) _ (reg_parts _ _ _ _ _ _ _ _ hb) _ _ _ _
        (fkind_none0 _ _ _ _ _ _) (mkInd kn j) u v eq_refl).
  - intros j u w Pv idx hw. destruct xo as [φ|] eqn:ex.
    + exact (fam_small_envg rest kn mdecl p1 nq _ s0 G hGc hfs0 _ (regleb_sound _ G hφ s0) _ (reg_parts _ _ _ _ _ _ _ _ hb) _ _ _ _
        (kp_ok (rk_pack (genv_of rest) kn mdecl _ G hGc hcs s0 φ (hφ φ eq_refl) _ (genv_of_ok rest))) (mkInd kn j) u w Pv idx eq_refl hw).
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


End ModelContRedex.
