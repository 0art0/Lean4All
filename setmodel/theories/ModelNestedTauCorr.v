(** * The compiled block read through τ (milestone G6b, S1)

    The decidable check [tau_block_okb] on a compiled target block (used for
    blocks with captures only) and the reading of its field types by the
    τ-image interpretation [tau_target_genv]:

    - no field is a function into the block ([tau_nopib]);
    - no field type, recursive index or result index mentions an earlier
      recursive field (their values are changed by τ);
    - fixed field types, recursive indices and result indices do not
      mention the block.

    [tau_field_interp]: under [tau_target_genv] a recursive field type
    denotes the τ-image family and a fixed field type denotes what it
    denotes in the target interpretation.

    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.PCUIC Require PCUICInduction.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv.

Module ModelNestedTauCorr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauGenv.ModelNestedTauGenv Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Set Default Goal Selector "!".

Module TauCorr.

(** ** The check on the compiled block *)
Definition tau_free (tg : kername) (k : nat) (t : term) : bool := wfm (fun c => negb (c == tg)) k t.
(** [R]: the variables of the earlier recursive fields. *)
Definition tau_noR (R : list nat) (t : term) : bool := forallb (fun i => noccur_between i 1 t) R.
Definition tau_bump (rec : bool) (R : list nat) : list nat := (if rec then [0] else []) ++ map S R.

(** Gate gaps after E2, step 1c (c1): the closedness test with the case
    of a constant is still model well-scopedness. *)
Lemma mvp_wfc_wfm k t : mvp_wfc k t = true -> wfm (fun _ => true) k t.
Proof.
  induction t using PCUICInduction.term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try exact h.
  - move/andP: h => [h1 h2]. apply/andP; split; auto.
  - match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in h |- *; [reflexivity|].
    move/andP: h => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
Qed.

(** Run 44 (B'): the same for the test with the lift case ([mvp_wfu]),
    which contains [mvp_wfc]. *)
Lemma mvp_wfu_wfm k t : mvp_wfu k t = true -> wfm (fun _ => true) k t.
Proof.
  induction t using PCUICInduction.term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try exact h.
  - move/andP: h => [h1 h2]. apply/andP; split; auto.
  - move/andP: h => [/andP [/andP [h1 h2] h3] h4]. rewrite (IHt1 _ h1) (IHt2 _ h2) (IHt3 _ h3) (IHt4 _ h4). reflexivity.
  - match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in h |- *; [reflexivity|].
    move/andP: h => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
  - auto.
Qed.

Lemma mvp_wfu_of_wfc k t : mvp_wfc k t = true -> mvp_wfu k t = true.
Proof.
  induction t using PCUICInduction.term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try exact h.
  - move/andP: h => [h1 h2]. apply/andP; split; auto.
  - match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in h |- *; [reflexivity|].
    move/andP: h => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
Qed.

Section Checks.
Context (tg : kername) (mt : mutual_inductive_body).
Let uv := abstract_instance mt.(ind_universes).
Let n := mt.(ind_npars).
Definition tau_field_recb q t : bool :=
 match classify_ifield tg xpredT uv n q t with ik_fixed => false | _ => true end.
Definition tau_field_okb q R t : bool :=
 tau_noR R t &&
 match classify_ifield tg xpredT uv n q t with
 | ik_rec _ it => forallb (tau_free tg (q + n)) it
 | ik_pi _ _ _ _ _ _ => false
 | ik_fixed => tau_free tg (q + n) t
 end.
Fixpoint tau_fields_okb q R (T : context) (idx : list term) : bool :=
 match T with
 | [] => forallb (fun t => tau_noR R t && tau_free tg (q + n) t) idx
 | d :: T => tau_field_okb q R d.(decl_type) &&
     tau_fields_okb (S q) (tau_bump (tau_field_recb q d.(decl_type)) R) T idx
 end.
(* G7e (E4): the check reads only the types of the fields. *)
Lemma tau_fields_okb_types q R T T' idx : map decl_type T = map decl_type T' ->
  tau_fields_okb q R T idx = tau_fields_okb q R T' idx.
Proof.
  induction T as [|d T IH] in q, R, T' |- *; destruct T' as [|d' T']; intros e; try discriminate; [reflexivity|].
  cbn in e. injection e as e1 e2. cbn [tau_fields_okb]. rewrite e1. now rewrite (IH _ _ T' e2).
Qed.
Definition tau_block_okb : bool :=
 tau_nopib tg mt xpredT &&
 forallb (fun body => forallb (fun cd => tau_fields_okb 0 [] (List.rev cd.(cstr_args)) cd.(cstr_indices))
   body.(ind_ctors)) mt.(ind_bodies).
End Checks.

(** Environments that agree off the recursive fields. *)
Definition tau_env_rel (R : list nat) (E' E : nat -> ZFSet) : SProp :=
 forall i, existsb (Nat.eqb i) R = false -> E' i ≡ E i.

Lemma existsb_eqb_map_S i R : existsb (Nat.eqb (S i)) (map S R) = existsb (Nat.eqb i) R.
Proof. induction R as [|r R IH]; cbn; [reflexivity|]. now rewrite IH. Qed.

Lemma tau_env_rel_nil E' E : (forall i, E' i ≡ E i) -> tau_env_rel [] E' E.
Proof. intros h i _. exact (h i). Qed.

Lemma tau_env_rel_scons rec R E' E a' a : tau_env_rel R E' E -> (rec = false -> a' ≡ a) ->
 tau_env_rel (tau_bump rec R) (scons a' E') (scons a E).
Proof.
 intros rel ha [|i] hi; unfold tau_bump in hi; rewrite existsb_app in hi; apply orb_false_elim in hi as [h1 h2].
 - cbn. apply ha. destruct rec; [discriminate h1|reflexivity].
 - cbn. apply rel. rewrite existsb_eqb_map_S in h2. exact h2.
Qed.

Lemma tau_noR_interp g w R t E' E : tau_noR R t = true -> tau_env_rel R E' E -> interp g w E' t ≡ interp g w E t.
Proof.
 intros noR rel. apply (interp_noccur g w t (fun k => existsb (Nat.eqb k) R)).
 - intros k hk. apply existsb_exists in hk as [x [hin e]]. apply Nat.eqb_eq in e. subst x.
   exact (proj1 (forallb_forall _ _) noR k hin).
 - exact rel.
Qed.

(** ** Field types under the τ-image interpretation *)
Section Central.
Context (gt : genv) (hgt : genv_ok gt) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
 (nopi : tau_nopib tg mt xpredT = true)
 (count : #|mt.(ind_params)| = mt.(ind_npars)) (pars : assumption_context mt.(ind_params))
 (ut : Instance.t) (v : valuation) (ut_length : #|ut| = #|abstract_instance mt.(ind_universes)|)
 (Bs : list ZFSet) (Bs_length : #|Bs| = mt.(ind_npars)).
Let g' := tau_target_genv_at gt tg mt caps.
Let wt := subst_instance_valuation ut v.
Let uv : Instance.t := abstract_instance mt.(ind_universes).
Let n := mt.(ind_npars).
Let timg := tau_img gt tg mt xpredT caps ut v Bs.

Lemma tau_free_interp k t γ : tau_free tg k t = true -> interp g' wt γ t ≡ interp gt wt γ t.
Proof. intro free. exact (interp_genv g' gt wt k t γ _ free (tau_target_genv_at_agree gt tg mt caps)). Qed.

Lemma tau_free_interp_map k l γ : forallb (tau_free tg k) l = true -> map (interp g' wt γ) l ≡ map (interp gt wt γ) l.
Proof.
 intro free. apply ST.map_eqS. intros t hin. exact (tau_free_interp k t γ (proj1 (forallb_forall _ _) free t hin)).
Qed.

Lemma tau_abstract_agree : inst_agree uv ut wt v.
Proof.
 split; [reflexivity|]. intro i. unfold wt. rewrite -nth_subst_instance_val.
 exact (proj2 (inst_agree_abstract ut mt.(ind_universes) v ut_length) i).
Qed.

Lemma tau_penv As : #|As| = n -> forall p, p < n -> penv gt wt mt As (n - S p) ≡ nth p As ∅.
Proof.
 intros length p bound. unfold penv, ptel. fold n in count.
 refine (trans (tenv_assumption_context gt wt mt.(ind_params) junk As pars ltac:(lia) (n - S p) ltac:(lia)) _).
 rewrite rev_nth; [lia|]. now replace (#|As| - S (n - S p)) with p by lia.
Qed.

Lemma tau_rec_interp q E j it : (forall i, E (q + i) ≡ penv gt wt mt Bs i) ->
 interp g' wt E (tInd (mkInd tg j) uv (container_args n q ++ it)) ≡ timg j (map (interp g' wt E) it).
Proof.
 intro shift. cbn [interp]. unfold g' at 1, tau_target_genv_at. cbn [g_ind inductive_mind inductive_ind].
 rewrite eqb_refl. unfold tau_ind. fold n. rewrite map_app.
 assert (e : map (interp g' wt E) (container_args n q) ≡ Bs).
 { unfold container_args. rewrite map_map. cbn.
   have h := map_seq_nth (fun p => E (q + (n - S p))) Bs. rewrite Bs_length in h. apply h.
   intros p bound. exact (trans (shift (n - S p)) (tau_penv Bs Bs_length p bound)). }
 refine (transpS (fun l => tau_img gt tg mt xpredT caps uv wt (firstn n (l ++ map (interp g' wt E) it)) j
   (skipn n (l ++ map (interp g' wt E) it)) ≡ timg j (map (interp g' wt E) it)) (sym e) _).
 assert (e1 : forall X : list ZFSet, firstn n (Bs ++ X) = Bs).
 { intro X. unfold n. rewrite -Bs_length. apply firstn_app_len. }
 assert (e2 : forall X : list ZFSet, skipn n (Bs ++ X) = X).
 { intro X. unfold n. rewrite -Bs_length. apply skipn_app_len. }
 rewrite e1 e2.
 exact (tau_img_agree gt hgt tg mt xpredT caps nopi uv ut wt v Bs j _ tau_abstract_agree).
Qed.

(** The central reading: [E'] agrees with [E] off the recursive fields. *)
Lemma tau_field_interp q R E' E t : tau_field_okb tg mt q R t = true ->
 (forall i, E (q + i) ≡ penv gt wt mt Bs i) -> tau_env_rel R E' E ->
 match classify_ifield tg xpredT uv n q t with
 | ik_rec j it => interp g' wt E' t ≡ timg j (map (interp gt wt E) it)
 | ik_pi _ _ _ _ _ _ => FalseS
 | ik_fixed => interp g' wt E' t ≡ interp gt wt E t
 end.
Proof.
 intros ok shift rel. unfold tau_field_okb in ok. apply andb_prop in ok as [noR ok].
 have e := tau_noR_interp g' wt R t E' E noR rel. fold uv n in ok.
 destruct (classify_ifield tg xpredT uv n q t) as [j it| |] eqn:kind.
 - destruct (classify_irec_spec _ _ _ _ _ _ _ _ kind) as [-> _].
   refine (trans e (trans (tau_rec_interp q E j it shift) _)).
   exact (fequal (timg j) (tau_free_interp_map _ it E ok)).
 - discriminate ok.
 - exact (trans e (tau_free_interp _ t E ok)).
Qed.
End Central.

(** ** Auxiliary facts *)
Lemma firstn_app_exact {A} (l l' : list A) n : #|l| = n -> firstn n (l ++ l') = l.
Proof. intros <-. apply firstn_app_len. Qed.
Lemma skipn_app_exact {A} (l l' : list A) n : #|l| = n -> skipn n (l ++ l') = l'.
Proof. intros <-. apply skipn_app_len. Qed.

Lemma nth_error_rev_some {A} (l : list A) j x : nth_error (List.rev l) j = Some x ->
 j < #|l| /\ nth_error l (#|l| - S j) = Some x.
Proof.
 intro e. assert (b : j < #|l|).
 { rewrite -(List.length_rev l). apply nth_error_Some. congruence. }
 split; [exact b|]. rewrite (nth_error_nth' l x (n := #|l| - S j)); [lia|]. f_equal.
 rewrite -rev_nth; [exact b|]. exact (nth_error_nth _ _ x e).
Qed.

Lemma tenv_none_nth g w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
 forall γ bs i, #|bs| = #|T| -> i < #|T| -> tenv g w T γ bs i ≡ nth i (List.rev bs) ∅.
Proof.
 induction 1 as [|d T body _ IH]; intros γ bs i len bound; cbn in bound; [lia|].
 destruct bs as [|a bs]; [discriminate len|]. cbn in len. cbn [tenv]. rewrite body. cbn [hd tl List.rev].
 destruct (Nat.ltb_spec i #|T|) as [lt|ge].
 - rewrite app_nth1; [rewrite List.length_rev; lia|]. exact (IH _ bs i ltac:(lia) lt).
 - assert (i = #|T| + 0) as -> by lia. rewrite app_nth2; [rewrite List.length_rev; lia|].
   rewrite List.length_rev. replace (#|T| + 0 - #|bs|) with 0 by lia. exact (tenv_shift g w T _ bs 0).
Qed.

Lemma cap_args_interp g w E (cs : list ZFSet) m d : #|cs| = m ->
 (forall j, j < m -> E (d + j) ≡ nth j (List.rev cs) ∅) ->
 map (interp g w E) (mvp_cap_args m d) ≡ cs.
Proof.
 intros <- h. unfold mvp_cap_args. rewrite map_rev map_map.
 have h2 := map_seq_nth (fun j => E (d + j)) (List.rev cs). rewrite List.length_rev in h2.
 refine (transpS (fun l => List.rev l ≡ cs) (sym (h2 h)) _). rewrite List.rev_involutive. reflexivity.
Qed.
Lemma cap_args_length m d : #|mvp_cap_args m d| = m.
Proof. unfold mvp_cap_args. now rewrite List.length_rev length_map length_seq. Qed.

Lemma tau_free_not_rec tg sel uv n q k t : tau_free tg k t = true -> indexed_rec tg sel uv n q t = None.
Proof.
 unfold tau_free. destruct t; try reflexivity. cbn.
 destruct (eqb_spec (inductive_mind ind) tg); cbn; [discriminate|reflexivity].
Qed.
Lemma tau_free_fixed tg sel uv n q k t : tau_free tg k t = true -> classify_ifield tg sel uv n q t = ik_fixed.
Proof.
 intro h. unfold classify_ifield. rewrite (tau_free_not_rec tg sel uv n q k t h).
 destruct t; try reflexivity. destruct (Sort.is_propositional _); [reflexivity|].
 unfold tau_free in h. cbn in h. apply andb_prop in h as [_ h].
 now rewrite (tau_free_not_rec tg sel uv n (S q) (S k) _ h).
Qed.

Lemma tau_noR_ind R ind u args t : tau_noR R (tInd ind u args) = true -> In t args -> tau_noR R t = true.
Proof.
 unfold tau_noR. intros h hin. apply forallb_forall. intros i hi.
 have hi' := proj1 (forallb_forall _ _) h i hi. cbn in hi'. exact (proj1 (forallb_forall _ _) hi' t hin).
Qed.

(** A field without occurrence of the block is fixed. *)
Lemma no_ind_occ_fixed tg sel uv n q t : no_ind_occ tg t -> classify_ifield tg sel uv n q t = ik_fixed.
Proof.
 intros h. unfold classify_ifield, indexed_rec.
 destruct t as [| | | | |na s1 s2 X B| | | | | | | | | | | | |]; try reflexivity.
 - cbn in h. move: h => /andP [_ hB]. destruct (Sort.is_propositional s2); [reflexivity|].
   destruct B; try reflexivity. cbn in hB. move: hB => /andP [hne _].
   destruct (eqb_spec (inductive_mind ind) tg) as [e|]; [|reflexivity].
   rw e eqb_refl in hne. discriminate.
 - cbn in h. move: h => /andP [hne _].
   destruct (eqb_spec (inductive_mind ind) tg) as [e|]; [|reflexivity].
   rw e eqb_refl in hne. discriminate.
Qed.

(** ** The certificate of a copy with captures and its soundness *)
Section CopyCert.
Context (gt : genv) (hgt : genv_ok gt) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
 (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT)
 (kc : kername) (cmd : mutual_inductive_body) (selc : nat -> bool)
 (v : valuation) (uc ut : Instance.t) (closed_uc : closedu_instance 0 uc)
 (ut_length : #|ut| = #|abstract_instance mt.(ind_universes)|)
 (copies : list nat) (m : nat) (key : list term) (capTs : list term) (Ks Bs cs : list ZFSet)
 (key_length : #|key| = cmd.(ind_npars)) (capTs_length : #|capTs| = m) (cs_length : #|cs| = m)
 (Bs_length : #|Bs| = mt.(ind_npars)).
Let g' := tau_target_genv_at gt tg mt caps.
Let wc := subst_instance_valuation uc v.
Let wt := subst_instance_valuation ut v.
Let count := ibs_count _ _ sht.
Let pars := ibs_parameters _ _ sht.
(** The environment of the key arguments: the capture values, innermost
    first, then the target parameters. *)
Definition tau_cap_env : nat -> ZFSet :=
 fun i => if i <? m then nth i (List.rev cs) ∅ else penv gt wt mt Bs (i - m).
Context (capTs_free : forallb (tau_free tg 0) capTs = true)
 (cs_fit : forall p B, nth_error capTs p = Some B -> nth p cs ∅ ∈ interp gt wt junk B)
 (Ks_key : forall i, i < cmd.(ind_npars) ->
    penv gt wc cmd Ks i ≡ interp g' wt tau_cap_env (nth i (List.rev key) (tRel 0))).

(** Run 14 (X): the closed-argument oracle of the β side condition, and
    its soundness in the target environment read through τ ([xok := fun _ _
    _ _ => false] is the certificate before run 14).
    Run 44 (B'): the oracle reads the domain entries [D] of the earlier
    fields and captures and the field [X]; when the field is itself the
    application, its soundness may assume that the environment inhabits
    the entries of [D] that are closed up to lifts ([mvp_wfu]). *)
Context (xok : list term -> term -> term -> term -> bool)
 (hxok : forall D X γ x A,
    (mvp_is_app X = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g' wt junk B) ->
    xok D X x A = true -> interp g' wt γ x ∈ interp g' wt γ A).
(** Run 16 (table): a checked reduction oracle on key-specialised fixed
    fields, sound as an equality of denotations ([nok := fun _ _ => false]
    is the previous certificate). *)
(** Run 17 (M3a): the oracle reads the domain entries [D] of the earlier
    fields and captures; its soundness may assume that the environment
    inhabits the closed ones.  Run 18 (M3b): and that past [D] it is the
    environment of the target parameters. *)
Context (nok : list term -> term -> term -> bool)
 (hnok : forall D γ t t', (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' wt junk B) ->
    (forall i, γ (#|D| + i) ≡ penv gt wt mt Bs i) ->
    nok D t t' = true -> interp g' wt γ t ≡ interp g' wt γ t').

Definition tau_spec q (t : term) : term := subst (List.rev key) q (subst_instance uc t).
(** Run 30 (S2): a lift is interpreted as its body, so a copy field may be
    the key-specialised container field with its outer lifts removed. *)
Lemma interp_mvp_strip_up g0 v0 γ t : interp g0 v0 γ (NestedMvpIContainer.mvp_strip_up t) = interp g0 v0 γ t.
Proof. induction t in γ |- *; try reflexivity. exact (IHt γ). Qed.
Definition tau_idx_certb q (ic it : list term) : bool :=
 forallb (tau_free tg (q + cmd.(ind_npars))) ic && (it == mvp_cap_args m q ++ map (tau_spec q) ic).
(** G7c-2a: [fd] lists the domain entries of the earlier container fields
    (innermost first): the key-specialised type of a fixed field that is
    not a β-field, a dummy otherwise ([mvp_fdom]).
    Run 51 (route E): the domain annotation of a β-field redex is read in
    the fragment with lifts ([mvp_wfu 0], which contains the fragment
    [mvp_wfc 0] the gate tests): the model needs it well scoped only. *)
Definition tau_fdom q (tc : term) : term := mvp_fdom tg kc tc (tau_spec q tc).
Definition tau_ifield_certb (fd : list term) q (tc tt : term) : bool :=
 match classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc,
       classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt with
 | ik_rec b ic, ik_rec j it => (nth_error copies b == Some j) && tau_idx_certb q ic it
 | ik_fixed, _ => tau_free tg (q + cmd.(ind_npars)) tc &&
     ((tt == tau_spec q tc) ||
      (mvp_beta_okb (mvp_wfu 0) (xok (fd ++ List.rev capTs) (tau_spec q tc)) (fd ++ List.rev capTs) (tau_spec q tc) &&
       (Some tt == mvp_beta tg (tau_spec q tc))) || nok (fd ++ List.rev capTs) (tau_spec q tc) tt ||
      (tt == NestedMvpIContainer.mvp_strip_up (tau_spec q tc)))
 | _, _ => false
 end.
Fixpoint tau_ifields_certb (fd : list term) q (Tc Tt : context) (ic it : list term) : bool :=
 match Tc, Tt with
 | [], [] => tau_idx_certb q ic it
 | c :: Tc, t :: Tt => tau_ifield_certb fd q c.(decl_type) t.(decl_type) &&
     tau_ifields_certb (tau_fdom q c.(decl_type) :: fd) (S q) Tc Tt ic it
 | _, _ => false
 end.
Definition tau_ictor_certb (cc ct : constructor_body) : bool :=
 (map decl_type (firstn m (List.rev ct.(cstr_args))) == capTs) &&
 (#|ct.(cstr_args)| == m + #|cc.(cstr_args)|) &&
 tau_ifields_certb [] 0 (List.rev cc.(cstr_args)) (skipn m (List.rev ct.(cstr_args))) cc.(cstr_indices) ct.(cstr_indices).
Fixpoint tau_ictors_certb (Cc Ct : list constructor_body) : bool :=
 match Cc, Ct with
 | [], [] => true
 | c :: Cc, t :: Ct => tau_ictor_certb c t && tau_ictors_certb Cc Ct
 | _, _ => false
 end.
Definition tau_icopies_certb : bool :=
 forallb (fun b => match nth_error copies b with
   | Some j => selc b && match nth_error cmd.(ind_bodies) b, nth_error mt.(ind_bodies) j with
                        | Some bc, Some bt => tau_ictors_certb bc.(ind_ctors) bt.(ind_ctors)
                        | _, _ => false
                        end
   | None => true
   end) (seq 0 #|copies|).

(** Run 137 (L6 item 8): the born link.  On the emitted born layout a
    container field that is fixed for the container (an occurrence of another
    key's container) may be a target reference to that key's copy; [lok] is
    the checked oracle of this case, read by the model through the link
    [frec] of [bfield_corr].  The certificates [tau_*_certb_l lok] extend
    [tau_*_certb] by this case only ([tau_*_certb_l_of]). *)
Definition tau_blink_certb (lok : list term -> nat -> term -> term -> bool) (fd : list term) q (tc tt : term) : bool :=
 match classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc,
       classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt with
 | ik_fixed, ik_rec _ _ => tau_free tg (q + cmd.(ind_npars)) tc && lok fd q tc tt
 | _, _ => false
 end.
Definition tau_ifield_certb_l lok fd q tc tt : bool := tau_ifield_certb fd q tc tt || tau_blink_certb lok fd q tc tt.
Fixpoint tau_ifields_certb_l lok (fd : list term) q (Tc Tt : context) (ic it : list term) : bool :=
 match Tc, Tt with
 | [], [] => tau_idx_certb q ic it
 | c :: Tc, t :: Tt => tau_ifield_certb_l lok fd q c.(decl_type) t.(decl_type) &&
     tau_ifields_certb_l lok (tau_fdom q c.(decl_type) :: fd) (S q) Tc Tt ic it
 | _, _ => false
 end.
Definition tau_ictor_certb_l lok (cc ct : constructor_body) : bool :=
 (map decl_type (firstn m (List.rev ct.(cstr_args))) == capTs) &&
 (#|ct.(cstr_args)| == m + #|cc.(cstr_args)|) &&
 tau_ifields_certb_l lok [] 0 (List.rev cc.(cstr_args)) (skipn m (List.rev ct.(cstr_args))) cc.(cstr_indices) ct.(cstr_indices).
Fixpoint tau_ictors_certb_l lok (Cc Ct : list constructor_body) : bool :=
 match Cc, Ct with
 | [], [] => true
 | c :: Cc, t :: Ct => tau_ictor_certb_l lok c t && tau_ictors_certb_l lok Cc Ct
 | _, _ => false
 end.
Definition tau_icopies_certb_l lok : bool :=
 forallb (fun b => match nth_error copies b with
   | Some j => selc b && match nth_error cmd.(ind_bodies) b, nth_error mt.(ind_bodies) j with
                        | Some bc, Some bt => tau_ictors_certb_l lok bc.(ind_ctors) bt.(ind_ctors)
                        | _, _ => false
                        end
   | None => true
   end) (seq 0 #|copies|).
Lemma tau_ifields_certb_l_of lok Tc : forall Tt fd q ic it,
 tau_ifields_certb fd q Tc Tt ic it = true -> tau_ifields_certb_l lok fd q Tc Tt ic it = true.
Proof.
 induction Tc as [|c Tc IH]; intros [|t Tt] fd q ic it h; cbn in h |- *; try exact h.
 apply andb_prop in h as [h1 h2]. rewrite /tau_ifield_certb_l h1 (IH _ _ _ _ _ h2). reflexivity.
Qed.
Lemma tau_ictors_certb_l_of lok Cc : forall Ct, tau_ictors_certb Cc Ct = true -> tau_ictors_certb_l lok Cc Ct = true.
Proof.
 induction Cc as [|c Cc IH]; intros [|t Ct] h; cbn in h |- *; try exact h.
 apply andb_prop in h as [h1 h2]. rewrite (IH _ h2) andb_true_r.
 unfold tau_ictor_certb in h1. unfold tau_ictor_certb_l.
 apply andb_prop in h1 as [h0 h1]. rewrite h0 (tau_ifields_certb_l_of _ _ _ _ _ _ _ h1). reflexivity.
Qed.
Lemma tau_icopies_certb_l_of lok : tau_icopies_certb = true -> tau_icopies_certb_l lok = true.
Proof.
 unfold tau_icopies_certb, tau_icopies_certb_l. intros h. apply forallb_forall. intros b hb.
 have hc := proj1 (forallb_forall _ _) h b hb. cbn in hc |- *.
 destruct (nth_error copies b); [|reflexivity]. destruct (selc b); [|exact hc]. cbn in hc |- *.
 destruct (nth_error cmd.(ind_bodies) b); [|exact hc]. destruct (nth_error mt.(ind_bodies) _); [|exact hc].
 exact (tau_ictors_certb_l_of _ _ _ hc).
Qed.

(** The copy environment [Ec] and the target environment [Et] at depth [q]. *)
Definition tau_ienv_rel q (R : list nat) (Ec Et : nat -> ZFSet) : SProp :=
 (forall i, i < q -> existsb (Nat.eqb i) R = false -> Ec i ≡ Et i) ∧
 ((forall i, Ec (q + i) ≡ penv gt wc cmd Ks i) ∧ (forall i, Et (q + i) ≡ tau_cap_env i)).
Definition tau_mix q (Ec Et : nat -> ZFSet) : nat -> ZFSet := fun i => if i <? q then Ec i else Et i.
(** G7c-2a: the values of the earlier fields inhabit their domain entries. *)
Definition tau_fd_inv (fd : list term) (Ec : nat -> ZFSet) : SProp :=
 forall i B, nth_error fd i = Some B -> mvp_wfu 0 B = true -> Ec i ∈ interp g' wt junk B.

Lemma tau_mix_rel q R Ec Et : tau_ienv_rel q R Ec Et -> tau_env_rel R (tau_mix q Ec Et) Et.
Proof.
 intros [h _] i hi. unfold tau_mix. destruct (Nat.ltb_spec i q) as [lt|ge]; [exact (h i lt hi)|reflexivity].
Qed.

Lemma tau_ienv_shift q R Ec Et : tau_ienv_rel q R Ec Et -> forall i, Et (q + m + i) ≡ penv gt wt mt Bs i.
Proof.
 intros [_ [_ ht]] i. rewrite -Nat.add_assoc. refine (trans (ht (m + i)) _). unfold tau_cap_env.
 destruct (Nat.ltb_spec (m + i) m); [lia|]. now replace (m + i - m) with i by lia.
Qed.

Lemma tau_ifixed_corr q R Ec Et tc : tau_ienv_rel q R Ec Et -> tau_free tg (q + cmd.(ind_npars)) tc = true ->
 interp gt wc Ec tc ≡ interp g' wt (tau_mix q Ec Et) (tau_spec q tc).
Proof.
 intros [_ [hc ht]] free. unfold tau_spec.
 refine (trans _ (sym (interp_subst g' wt (List.rev key) q (subst_instance uc tc) (tau_mix q Ec Et)))).
 set (γ := subst_env g' wt (List.rev key) q (tau_mix q Ec Et)).
 refine (trans _ (sym (tau_free_interp gt tg mt caps ut v (q + cmd.(ind_npars)) (subst_instance uc tc) γ
   (wfm_subst_instance _ _ _ _ free)))).
 refine (trans _ (sym (interp_subst_instance gt wt uc tc γ hgt))).
 refine (trans _ (interp_agree gt wc (subst_instance_valuation uc wt) tc γ hgt
   (vagree_sym _ _ (vagree_closedu_instance uc ut v closed_uc)))).
 apply (interp_closed gt wc (q + cmd.(ind_npars)) tc Ec γ _ free). intros n0 bound. unfold γ, subst_env, tau_mix.
 destruct (Nat.ltb_spec n0 q) as [lt|ge]; [reflexivity|].
 rewrite List.length_rev key_length. destruct (Nat.ltb_spec (n0 - q) cmd.(ind_npars)); [|lia].
 assert (bk : n0 - q < cmd.(ind_npars)) by lia.
 assert (e0 : Ec n0 ≡ Ec (q + (n0 - q))) by (replace (q + (n0 - q)) with n0 by lia; reflexivity).
 refine (trans e0 (trans (hc (n0 - q)) (trans (Ks_key (n0 - q) bk) _))).
 apply interp_ext. intro i. destruct (Nat.ltb_spec (q + i) q); [lia|]. exact (sym (ht i)).
Qed.

(** Run 17: the membership fact of the domain entries, factored out of
    [tau_spec_beta]. *)
Lemma tau_dom_mem fd q R Ec Et : tau_ienv_rel q R Ec Et -> #|fd| = q -> tau_fd_inv fd Ec ->
 forall i B, nth_error (fd ++ List.rev capTs) i = Some B -> mvp_wfu 0 B = true ->
 tau_mix q Ec Et i ∈ interp g' wt junk B.
Proof.
 intros [_ [_ ht]] fl fi i B hn hB. destruct (Nat.ltb_spec i q) as [lt|ge].
 { rewrite nth_error_app1 in hn; [lia|].
   have mem := fi i B hn hB.
   assert (e1 : Ec i ≡ tau_mix q Ec Et i).
   { unfold tau_mix. destruct (Nat.ltb_spec i q); [reflexivity|lia]. }
   exact (transpS (fun x => x ∈ _) e1 mem). }
 rewrite nth_error_app2 in hn; [lia|]. rewrite fl in hn. rename hn into hcd.
 destruct (nth_error_rev_some _ _ _ hcd) as [bound hp]. rewrite capTs_length in bound, hp.
 have free := proj1 (forallb_forall _ _) capTs_free B (nth_error_In _ _ hp).
 have fit := cs_fit _ _ hp.
 assert (ev : tau_mix q Ec Et i ≡ nth (m - S (i - q)) cs ∅).
 { unfold tau_mix. destruct (Nat.ltb_spec i q); [lia|].
   assert (e0 : Et i ≡ Et (q + (i - q))) by (replace (q + (i - q)) with i by lia; reflexivity).
   refine (trans e0 (trans (ht (i - q)) _)). unfold tau_cap_env. destruct (Nat.ltb_spec (i - q) m); [|lia].
   rewrite rev_nth; [lia|]. now rewrite cs_length. }
 assert (et : interp g' wt junk B ≡ interp gt wt junk B) by exact (tau_free_interp gt tg mt caps ut v 0 B _ free).
 exact (transpS (fun X => tau_mix q Ec Et i ∈ X) (sym et) (transpS (fun a => a ∈ interp gt wt junk B) (sym ev) fit)).
Qed.

Lemma tau_spec_beta fd q R Ec Et tc tt : tau_ienv_rel q R Ec Et -> #|fd| = q -> tau_fd_inv fd Ec ->
 (tt == tau_spec q tc) ||
 (mvp_beta_okb (mvp_wfu 0) (xok (fd ++ List.rev capTs) (tau_spec q tc)) (fd ++ List.rev capTs) (tau_spec q tc) &&
  (Some tt == mvp_beta tg (tau_spec q tc))) || nok (fd ++ List.rev capTs) (tau_spec q tc) tt ||
 (tt == NestedMvpIContainer.mvp_strip_up (tau_spec q tc)) = true ->
 interp g' wt (tau_mix q Ec Et) (tau_spec q tc) ≡ interp g' wt (tau_mix q Ec Et) tt.
Proof.
 intros rel fl fi h.
 apply orb_prop in h as [h|hs]; [|apply eqb_eq in hs; subst tt; rewrite interp_mvp_strip_up; reflexivity].
 have mem := tau_dom_mem fd q R Ec Et rel fl fi.
 assert (hpe : forall i, tau_mix q Ec Et (#|fd ++ List.rev capTs| + i) ≡ penv gt wt mt Bs i).
 { intros i. rewrite length_app List.length_rev capTs_length fl. unfold tau_mix.
   destruct (Nat.ltb_spec (q + m + i) q); [lia|]. exact (tau_ienv_shift q R Ec Et rel i). }
 have memc : forall i B, nth_error (fd ++ List.rev capTs) i = Some B -> mvp_wfc 0 B = true ->
   tau_mix q Ec Et i ∈ interp g' wt junk B := fun i B hn hB => mem i B hn (mvp_wfu_of_wfc 0 B hB).
 apply orb_prop in h as [h|hn]; [|exact (hnok _ _ _ _ memc hpe hn)].
 apply orb_prop in h as [e|h]; [apply eqb_eq in e; subst tt; reflexivity|].
 apply andb_prop in h as [okb e]. apply eqb_eq in e.
 assert (hdom : forall i B, nth_error (fd ++ List.rev capTs) i = Some B -> mvp_wfu 0 B = true ->
   tau_mix q Ec Et i ∈ interp g' wt (tau_mix q Ec Et) B).
 { intros i B hn hB. refine (transpS (fun X => tau_mix q Ec Et i ∈ X) _ (mem i B hn hB)).
   apply (interp_closed g' wt 0 B _ _ _ (mvp_wfu_wfm 0 B hB)). intros n0 b0. lia. }
 destruct (mvp_is_app (tau_spec q tc)) eqn:ea.
 - (* run 44 (B'): the field is the application; the oracle is sound at
      the environment of the field *)
   refine (GR.interp_mvp_beta_leaf g' wt tg (mvp_wfu 0) _ (fun A hA => mvp_wfu_wfm 0 A hA)
     (tau_spec q tc) tt (fd ++ List.rev capTs) (tau_mix q Ec Et) ea _ (eq_sym e) okb hdom).
   intros x A hx. exact (hxok _ _ _ x A (fun _ => mem) hx).
 - refine (GR.interp_mvp_beta g' wt tg (mvp_wfu 0) _ (fun A hA => mvp_wfu_wfm 0 A hA)
     (fun γ x A hx => hxok _ _ γ x A (fun e' => _) hx)
     (tau_spec q tc) tt (fd ++ List.rev capTs) (tau_mix q Ec Et) (eq_sym e) okb hdom).
   rewrite ea in e'. discriminate e'.
Qed.

Lemma tau_idx_corr q R Ec Et ic it : tau_ienv_rel q R Ec Et -> tau_idx_certb q ic it = true ->
 forallb (fun t => tau_noR R t && tau_free tg (q + m + mt.(ind_npars)) t) it = true ->
 map (interp gt wt Et) it ≡ cs ++ map (interp gt wc Ec) ic.
Proof.
 intros rel cert ok. apply andb_prop in cert as [free e]. apply eqb_eq in e. subst it.
 rewrite map_app. rewrite forallb_app in ok. apply andb_prop in ok as [_ ok].
 refine (fequal2 (fun l1 l2 : list ZFSet => l1 ++ l2) _ _).
 - destruct rel as [_ [_ ht]]. apply (cap_args_interp gt wt Et cs m q cs_length). intros j bound.
   refine (trans (ht j) _). unfold tau_cap_env. destruct (Nat.ltb_spec j m); [reflexivity|lia].
 - rewrite map_map. apply ST.map_eqS. intros t hin.
   have fr := proj1 (forallb_forall _ _) free t hin.
   have okt := proj1 (forallb_forall _ _) ok (tau_spec q t) (in_map _ _ _ hin). apply andb_prop in okt as [noR tfree].
   exact (sym (trans (tau_ifixed_corr q R Ec Et t rel fr)
     (trans (tau_noR_interp g' wt R _ _ Et noR (tau_mix_rel q R Ec Et rel))
            (tau_free_interp gt tg mt caps ut v _ _ Et tfree)))).
Qed.

(** Run 137 (L6 item 8): the correspondence for a link [frec] of born
    fields; the τ-image link ([hfrec]) and the born link oracle [lok]
    ([hlok]).  [tau_icopies_corr] below is the instance at the τ-image link
    and [lok := fun _ _ _ _ => false]. *)
Section BLink.
Context (frec : nat -> list ZFSet -> ZFSet -> SProp)
 (hfrec : forall j Is X, X ≡ tau_img gt tg mt xpredT caps ut v Bs j Is -> frec j Is X)
 (lok : list term -> nat -> term -> term -> bool)
 (hlok : forall fd q R Ec Et tc tt j it, tau_ienv_rel q R Ec Et -> #|fd| = q -> tau_fd_inv fd Ec ->
    tau_field_okb tg mt (q + m) R tt = true ->
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_fixed ->
    classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt = ik_rec j it ->
    tau_free tg (q + cmd.(ind_npars)) tc = true -> lok fd q tc tt = true ->
    frec j (map (interp gt wt Et) it) (interp gt wc Ec tc)).

Lemma tau_ifield_corr_of_cert_l fd q R Ec Et tc tt : tau_ienv_rel q R Ec Et -> #|fd| = q -> tau_fd_inv fd Ec ->
 tau_ifield_certb_l lok fd q tc tt = true -> tau_field_okb tg mt (q + m) R tt = true ->
 bfield_corr gt kc cmd selc tg mt xpredT v uc ut copies m cs frec q Ec Et tc tt.
Proof.
 intros rel fl fi cert ok. unfold tau_ifield_certb_l in cert. apply orb_prop in cert as [cert|cert].
 2:{ unfold tau_blink_certb in cert. unfold bfield_corr.
     destruct (classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc) as [b ic| |] eqn:kindc;
       destruct (classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt) as [j it| |] eqn:kindt;
       try discriminate cert.
     apply andb_prop in cert as [free lk]. exact (hlok fd q R Ec Et tc tt j it rel fl fi ok kindc kindt free lk). }
 unfold tau_ifield_certb in cert. unfold bfield_corr.
 have central := tau_field_interp gt hgt tg mt caps nopi count pars ut v ut_length Bs Bs_length (q + m) R
   (tau_mix q Ec Et) Et tt ok (tau_ienv_shift q R Ec Et rel) (tau_mix_rel q R Ec Et rel).
 unfold tau_field_okb in ok. apply andb_prop in ok as [noR ok].
 destruct (classify_ifield kc selc _ _ q tc) as [b ic| |] eqn:kindc;
   destruct (classify_ifield tg xpredT _ _ (q + m) tt) as [j it| |] eqn:kindt; try discriminate cert.
 - apply andb_prop in cert as [e hi]. apply eqb_eq in e.
   split; [unfold icopy_rel; rewrite e Nat.eqb_refl; exact ttS|].
   destruct (classify_irec_spec _ _ _ _ _ _ _ _ kindt) as [ett _]. subst tt.
   apply (tau_idx_corr q R Ec Et ic it rel hi). apply forallb_forall. intros t hin.
   rewrite (tau_noR_ind R _ _ _ t noR (in_or_app _ _ _ (or_intror hin))).
   exact (proj1 (forallb_forall _ _) ok t hin).
 - apply andb_prop in cert as [free be]. apply hfrec.
   exact (trans (tau_ifixed_corr q R Ec Et tc rel free) (trans (tau_spec_beta fd q R Ec Et tc tt rel fl fi be) central)).
 - destruct central.
 - apply andb_prop in cert as [free be].
   exact (trans (tau_ifixed_corr q R Ec Et tc rel free) (trans (tau_spec_beta fd q R Ec Et tc tt rel fl fi be) central)).
Qed.

Lemma tau_ienv_rel_scons_l fd q R Ec Et tc tt a a' : tau_ienv_rel q R Ec Et -> tau_ifield_certb_l lok fd q tc tt = true ->
 tfield_link gt kc cmd selc tg mt xpredT v uc m q Ec tc tt a a' ->
 tau_ienv_rel (S q) (tau_bump (tau_field_recb tg mt (q + m) tt) R) (scons a' Ec) (scons a Et).
Proof.
 intros [ha [hc ht]] cert lk. split; [|split; [exact hc|exact ht]].
 intros [|i] bound hi; unfold tau_bump in hi; rewrite existsb_app in hi; apply orb_false_elim in hi as [h1 h2].
 - cbn. unfold tau_field_recb in h1. unfold tau_ifield_certb_l, tau_ifield_certb, tau_blink_certb in cert.
   unfold tfield_link, bfield_link in lk.
   destruct (classify_ifield kc selc _ _ q tc); destruct (classify_ifield tg xpredT _ _ (q + m) tt);
     cbn in h1, cert; try discriminate; exact (sndS lk).
 - cbn. rewrite existsb_eqb_map_S in h2. exact (ha i ltac:(lia) h2).
Qed.

Lemma tau_fd_inv_scons_l fd q R Ec Et tc tt a a' : tau_ienv_rel q R Ec Et -> tau_fd_inv fd Ec ->
 tau_ifield_certb_l lok fd q tc tt = true ->
 tfield_link gt kc cmd selc tg mt xpredT v uc m q Ec tc tt a a' ->
 tau_fd_inv (tau_fdom q tc :: fd) (scons a' Ec).
Proof.
 intros rel fi cert lk [|i] B hn hB; cbn in hn |- *; [|exact (fi i B hn hB)].
 injection hn as <-. unfold tau_fdom, mvp_fdom in hB |- *.
 destruct (no_ind_occ kc tc) eqn:hno; [|discriminate hB]. cbn [andb] in hB |- *.
 destruct (mvp_beta tg (tau_spec q tc)) eqn:hb; [discriminate hB|].
 unfold tfield_link, bfield_link in lk. unfold tau_ifield_certb_l, tau_ifield_certb, tau_blink_certb in cert.
 rewrite (no_ind_occ_fixed kc selc _ _ q tc hno) in lk, cert.
 have free : tau_free tg (q + cmd.(ind_npars)) tc = true.
 { apply orb_prop in cert as [c|c]; [exact (proj1 (andb_prop _ _ c))|].
   destruct (classify_ifield tg _ _ _ _ tt); try discriminate c. exact (proj1 (andb_prop _ _ c)). }
 have mem := transpS (fun X => a' ∈ X) (tau_ifixed_corr q R Ec Et tc rel free) (fstS lk).
 refine (transpS (fun X => a' ∈ X) _ mem).
 apply (interp_closed g' wt 0 (tau_spec q tc) _ _ _ (mvp_wfu_wfm 0 _ hB)). intros n0 b0. lia.
Qed.

Lemma tau_ifields_corr_of_cert_l Tc : forall Tt fd q R ic it Ec Et, tau_ienv_rel q R Ec Et ->
 #|fd| = q -> tau_fd_inv fd Ec ->
 tau_ifields_certb_l lok fd q Tc Tt ic it = true -> tau_fields_okb tg mt (q + m) R Tt it = true ->
 bfields_corr gt kc cmd selc tg mt xpredT v uc ut copies m cs frec q Tc Tt ic it Ec Et.
Proof.
 induction Tc as [|c Tc IH]; intros [|t Tt] fd q R ic it Ec Et rel fl fi cert ok; cbn in cert; try discriminate cert.
 - cbn in ok |- *. have e := tau_idx_corr q R Ec Et ic it rel cert ok.
   refine (transpS (fun l => skipn m l ≡ map (interp gt wc Ec) ic) (sym e) _).
   rewrite (skipn_app_exact cs _ m cs_length). reflexivity.
 - cbn in ok. apply andb_prop in cert as [fc rc]. apply andb_prop in ok as [fo ro]. cbn. split.
   + exact (tau_ifield_corr_of_cert_l fd q R Ec Et _ _ rel fl fi fc fo).
   + intros a a' lk.
     exact (IH Tt (tau_fdom q c.(decl_type) :: fd) (S q) _ ic it _ _ (tau_ienv_rel_scons_l fd q R Ec Et _ _ a a' rel fc lk)
       (f_equal S fl) (tau_fd_inv_scons_l fd q R Ec Et _ _ a a' rel fi fc lk) rc ro).
Qed.
(** *** Constructors *)
Lemma tau_fields_fixed_eq g sel u w (T : context) : Forall (fun d => tau_free tg 0 d.(decl_type) = true) T ->
 forall P q E vs vs', tau_fields g tg mt sel u w P q E T vs vs' -> vs' ≡ vs.
Proof.
 induction 1 as [|d T hd _ IH]; intros P q E vs vs' h.
 - destruct vs, vs'; cbn in h; [reflexivity|destruct h..].
 - destruct vs as [|a vs], vs' as [|a' vs']; cbn in h; [destruct h..|].
   destruct h as [hf hr]. unfold tau_field in hf. rewrite (tau_free_fixed tg sel _ _ q 0 _ hd) in hf.
   destruct hf as [_ e]. exact (fequal2 (fun (x : ZFSet) (l : list ZFSet) => x :: l) e (IH _ _ _ _ _ hr)).
Qed.

Lemma tau_fields_fixed_refl g u w (T : context) : Forall (fun d => tau_free tg 0 d.(decl_type) = true) T ->
 forall P q E vs, #|vs| = #|T| ->
 (forall p d, nth_error T p = Some d -> nth p vs ∅ ∈ interp g (subst_instance_valuation u w) junk d.(decl_type)) ->
 tau_fields g tg mt xpredT u w P q E T vs vs.
Proof.
 induction 1 as [|d T hd _ IH]; intros P q E [|a vs] len fit; try discriminate len; cbn; [exact ttS|].
 split.
 - unfold tau_field. rewrite (tau_free_fixed tg xpredT _ _ q 0 _ hd). split; [|reflexivity].
   assert (e : interp g (subst_instance_valuation u w) junk d.(decl_type) ≡ interp g (subst_instance_valuation u w) E d.(decl_type)).
   { apply (interp_closed g _ 0 _ junk E _ hd). intros n0 b0. lia. }
   exact (transpS (fun X => a ∈ X) e (fit 0 d eq_refl)).
 - apply IH; [now injection len|]. intros p d' hp. exact (fit (S p) d' hp).
Qed.

Lemma tau_ifields_cert_indices_l Tc : forall Tt fd q ic it, tau_ifields_certb_l lok fd q Tc Tt ic it = true ->
 it = mvp_cap_args m (q + #|Tc|) ++ map (tau_spec (q + #|Tc|)) ic.
Proof.
 induction Tc as [|c Tc IH]; intros [|t Tt] fd q ic it cert; cbn in cert; try discriminate cert.
 - apply andb_prop in cert as [_ e]. apply eqb_eq in e. cbn. now rewrite Nat.add_0_r.
 - apply andb_prop in cert as [_ r]. cbn. rewrite -Nat.add_succ_comm. exact (IH _ _ _ _ _ r).
Qed.

Lemma tau_cap_indices_interp ct d (values : list ZFSet) :
 Forall (fun d => d.(decl_body) = None) (List.rev ct.(cstr_args)) -> #|ct.(cstr_args)| = m + d ->
 #|values| = #|ct.(cstr_args)| ->
 map (interp gt wt (tenv gt wt (ctel ct) (penv gt wt mt Bs) values)) (mvp_cap_args m d) ≡ firstn m values.
Proof.
 intros nolet len vlen. unfold ctel.
 apply cap_args_interp; [rewrite firstn_length; lia|].
 intros j bound.
 assert (b1 : #|values| = #|List.rev ct.(cstr_args)|) by now rewrite List.length_rev.
 assert (b2 : d + j < #|List.rev ct.(cstr_args)|) by (rewrite List.length_rev; lia).
 refine (trans (tenv_none_nth gt wt _ nolet _ values (d + j) b1 b2) _).
 rewrite rev_nth; [lia|]. rewrite rev_nth; [rewrite firstn_length; lia|]. rewrite firstn_length.
 replace (Init.Nat.min m #|values|) with m by lia. replace (#|values| - S (d + j)) with (m - S j) by lia.
 rewrite -{1}(firstn_skipn m values) app_nth1; [rewrite firstn_length; lia|]. reflexivity.
Qed.

Lemma tau_fields_okb_skip k : forall q (T : context) idx,
 Forall (fun d => tau_free tg 0 d.(decl_type) = true) (firstn k T) -> k <= #|T| ->
 tau_fields_okb tg mt q [] T idx = true -> tau_fields_okb tg mt (q + k) [] (skipn k T) idx = true.
Proof.
 induction k as [|k IH]; intros q T idx free len ok.
 - now rewrite Nat.add_0_r.
 - destruct T as [|d T]; [cbn in len; lia|]. cbn in len.
   change (firstn (S k) (d :: T)) with (d :: firstn k T) in free. inversion free as [|? ? hd free']; subst.
   change (tau_fields_okb tg mt q [] (d :: T) idx) with
     (tau_field_okb tg mt q [] d.(decl_type) &&
      tau_fields_okb tg mt (S q) (tau_bump (tau_field_recb tg mt q d.(decl_type)) []) T idx) in ok.
   apply andb_prop in ok as [_ ok]. unfold tau_field_recb in ok.
   rewrite (tau_free_fixed tg xpredT _ _ q 0 _ hd) in ok.
   change (skipn (S k) (d :: T)) with (skipn k T). rewrite -Nat.add_succ_comm. apply IH; [exact free'|lia|exact ok].
Qed.

Lemma tau_ictor_corr_of_cert_l cc ct : Forall (fun d => d.(decl_body) = None) (List.rev ct.(cstr_args)) ->
 tau_fields_okb tg mt 0 [] (List.rev ct.(cstr_args)) ct.(cstr_indices) = true ->
 tau_ictor_certb_l lok cc ct = true ->
 bctor_corr gt kc cmd selc tg mt xpredT v uc ut copies m Ks Bs cs frec cc ct.
Proof.
 intros nolet ok cert. unfold tau_ictor_certb_l in cert.
 apply andb_prop in cert as [cert fc]. apply andb_prop in cert as [eT len]. apply eqb_eq in eT. apply eqb_eq in len.
 unfold bctor_corr. set (T := firstn m (List.rev ct.(cstr_args))) in *.
 assert (Tlen : #|T| = m). { unfold T. rewrite firstn_length List.length_rev. lia. }
 assert (Tfree : Forall (fun d => tau_free tg 0 d.(decl_type) = true) T).
 { apply Forall_forall. intros d hin. apply (proj1 (forallb_forall _ _) capTs_free). rewrite -eT. now apply in_map. }
 assert (Tnolet : Forall (fun d => d.(decl_body) = None) T).
 { unfold T. apply Forall_firstn. exact nolet. }
 split; [|split; [|split]].
 - intros P vs vs' h. exact (tau_fields_fixed_eq gt xpredT ut v T Tfree P 0 _ vs vs' h).
 - intro P. apply (tau_fields_fixed_refl gt ut v T Tfree P 0 _ cs); [lia|].
   intros p d hp. apply cs_fit. rewrite -eT nth_error_map hp. reflexivity.
 - intros values vlen. apply eqS_nat in vlen. rewrite List.length_rev in vlen.
   have ei := tau_ifields_cert_indices_l _ _ _ _ _ _ fc. rewrite List.length_rev in ei. cbn in ei.
   unfold cindices. rewrite ei map_app (firstn_app_exact _ _ m); [now rewrite length_map cap_args_length|].
   exact (tau_cap_indices_interp ct _ values nolet len vlen).
 - refine (tau_ifields_corr_of_cert_l _ _ [] 0 [] _ _ _ _ _ eq_refl _ fc _).
   + split; [intros i bound; lia|split; [intro i; reflexivity|]].
     intro i. cbn. unfold tau_cap_env. destruct (Nat.ltb_spec i m) as [lt|ge].
     * assert (b1 : #|cs| = #|T|) by lia. assert (b2 : i < #|T|) by lia.
       exact (tenv_none_nth gt wt T Tnolet _ cs i b1 b2).
     * assert (e0 : tenv gt wt T (penv gt wt mt Bs) cs i ≡ tenv gt wt T (penv gt wt mt Bs) cs (#|T| + (i - m)))
         by (replace (#|T| + (i - m)) with i by lia; reflexivity).
       exact (trans e0 (tenv_shift gt wt T _ cs (i - m))).
   + intros [|i] B hn; discriminate hn.
   + apply (tau_fields_okb_skip m 0 _ _ Tfree); [rewrite List.length_rev; lia|exact ok].
Qed.

Lemma tau_ictors_corr_of_cert_l Cc : forall Ct,
 Forall (fun ct => Forall (fun d => d.(decl_body) = None) (List.rev ct.(cstr_args)) /\
   tau_fields_okb tg mt 0 [] (List.rev ct.(cstr_args)) ct.(cstr_indices) = true) Ct ->
 tau_ictors_certb_l lok Cc Ct = true -> bctors_corr gt kc cmd selc tg mt xpredT v uc ut copies m Ks Bs cs frec Cc Ct.
Proof.
 induction Cc as [|c Cc IH]; intros [|t Ct] hok cert; cbn in cert; try discriminate cert; cbn; [exact ttS|].
 apply andb_prop in cert as [c1 c2]. inversion hok as [|? ? [h1 h2] hr]; subst.
 split; [exact (tau_ictor_corr_of_cert_l c t h1 h2 c1)|exact (IH Ct hr c2)].
Qed.

(** The copies correspond to the container through the link [frec]. *)
Theorem tau_icopies_corr_l : tau_block_okb tg mt = true -> tau_icopies_certb_l lok = true ->
 bblocks_corr gt kc cmd selc tg mt xpredT v uc ut copies m Ks Bs cs frec.
Proof.
 intros okb cert b j hb. unfold tau_icopies_certb_l in cert.
 assert (hin : In b (seq 0 #|copies|)).
 { apply in_seq. split; [lia|]. cbn. apply nth_error_Some. congruence. }
 have hc := proj1 (forallb_forall _ _) cert b hin.
 cbn in hc. rewrite hb in hc. apply andb_prop in hc as [sb hc]. rewrite sb. cbn.
 destruct (nth_error cmd.(ind_bodies) b) as [bc|]; [|discriminate hc].
 destruct (nth_error mt.(ind_bodies) j) as [bt|] eqn:hj; [|discriminate hc].
 apply tau_ictors_corr_of_cert_l; [|exact hc].
 apply Forall_forall. intros ct hct. destruct (In_nth_error _ _ hct) as [k hk].
 split.
 - exact (proj2 (ibs_bodies _ _ sht j bt hj) k ct hk eq_refl).
 - unfold tau_block_okb in okb. apply andb_prop in okb as [_ okb].
   have h1 := proj1 (forallb_forall _ _) okb bt (nth_error_In _ _ hj). cbn in h1.
   exact (proj1 (forallb_forall _ _) h1 ct hct).
Qed.
End BLink.

(** The copies of a compiled block with captures correspond to the container. *)
Theorem tau_icopies_corr : tau_block_okb tg mt = true -> tau_icopies_certb = true ->
 tblocks_corr gt kc cmd selc tg mt xpredT v uc ut caps copies m Ks Bs cs.
Proof.
 intros okb cert.
 exact (tau_icopies_corr_l (fun j Is X => X ≡ tau_img gt tg mt xpredT caps ut v Bs j Is) (fun _ _ _ h => h)
   (fun _ _ _ _ => false) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => match diff_false_true h with end)
   okb (tau_icopies_certb_l_of _ cert)).
Qed.
End CopyCert.

End TauCorr.
End ModelNestedTauCorr.
