(** Run 166: the capture permutation layer of the born keys
    ([BornDen.born_kkey], [born_kcapTs], [born_bky_k], [born_lokt]):
    definitions over a proposed permutation [kpm] and the transport of
    the table-order facts to the permuted captures. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming PCUICClosed.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer.NestedMvpIContainerNpr.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.
From MetaRocq.SetModel Require Import ModelNestedTauSource NestedMvpShare NestedMvpBorn NestedMvpBornDenIn.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornDenIn.NestedMvpBornDen.
From MetaRocq.SetModel Require Import ModelNestedTauNewIndG.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2 NestedMvpBornDenIn ModelNestedBornTau ModelNestedBornCorrR ModelNestedBornSelf ModelNestedBetaInst ModelNestedBornDenMv.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBetaInst.ModelNestedNokBeta.
From MetaRocq.SetModel Require Import NestedMvpBornPerm.
From MetaRocq.PCUIC Require PCUICSigmaCalculus.

Module ModelNestedBornPermDen (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDenMv.ModelNestedBornDenMv Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.
Import TauSource.
Import BornTau.
Import BornCorrR.

Module BornPermDen.
Section BornPermDen.
Context {cf : checker_flags} (gt : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
  (v : valuation) (Bs : list ZFSet) (Tf : mvp_btab) (kpm : mvp_key -> option (list nat)).
Let w := subst_instance_valuation [] v.

(** Run 166: capture permutations.  [kpm] proposes a permutation of the
    captures of a key ([born_kperm] in a gate; [fun _ => None] gives the
    run 165 layer); it is used only when valid ([born_pokb]).  The key
    arguments are renamed ([born_rho]), the capture types permuted, the
    reducts of the earlier fields renamed ([born_pren]) and the target
    captures permuted ([born_pitx]).  The table layer ([born_okey],
    [born_ocapTs]) is the one the reducts are checked against. *)
Definition born_ppm (k : mvp_key) : option (list nat) :=
  match kpm k with Some pm => if born_pokb #|mvp_bcaps Tf k| pm then Some pm else None | None => None end.
Definition born_pkey (k : mvp_key) : list term :=
  match born_ppm k with Some pm => map (PCUICSigmaCalculus.rename (born_rho pm)) k.2 | None => k.2 end.
Definition born_pcapTs (k : mvp_key) : list term :=
  match born_ppm k with Some pm => map (fun p => nth p (map nb_type (mvp_bcaps Tf k)) (tRel 0)) pm
  | None => map nb_type (mvp_bcaps Tf k) end.
Definition born_pren (k : mvp_key) (q : nat) (t : term) : term :=
  match born_ppm k with Some pm => PCUICSigmaCalculus.rename (PCUICSigmaCalculus.shiftn q (born_rho pm)) t | None => t end.
Definition born_prens (k : mvp_key) (q : nat) (l : list term) : list term :=
  match born_ppm k with Some pm => map (PCUICSigmaCalculus.rename (PCUICSigmaCalculus.shiftn q (born_rho pm))) l | None => l end.
Definition born_pitx (k : mvp_key) (l : list term) : option (list term) :=
  match born_ppm k with Some pm => if #|pm| <=? #|l| then Some (born_permute (tRel 0) pm l) else None
  | None => Some l end.
(** The semantic side: the renaming of the capture variables, the
    captures read back in table order ([born_unp]) and forth
    ([born_repm]), the target environment read in table order. *)
Definition born_rf (k : mvp_key) : nat -> nat :=
  match born_ppm k with Some pm => born_rho pm | None => fun i => i end.
Definition born_unp (k : mvp_key) (cs : list ZFSet) : list ZFSet :=
  match born_ppm k with Some pm => map (fun i => nth (born_pinv pm i) cs ∅) (seq 0 #|pm|) | None => cs end.
Definition born_repm (k : mvp_key) (cs : list ZFSet) : list ZFSet :=
  match born_ppm k with Some pm => map (fun p => nth (nth p pm 0) cs ∅) (seq 0 #|pm|) | None => cs end.
Definition born_Et0 (k : mvp_key) (q : nat) (Et : nat -> ZFSet) : nat -> ZFSet :=
  fun i => Et (PCUICSigmaCalculus.shiftn q (born_rf k) i).

Lemma born_ppm_ok k pm : born_ppm k = Some pm -> born_pokb #|mvp_bcaps Tf k| pm = true.
Proof.
  rw /born_ppm. destruct (kpm k) as [p|]; [|discriminate].
  destruct (born_pokb _ p) eqn:h; [|discriminate]. intros e; injection e as <-. exact h.
Qed.

Lemma born_ppm_len k pm : born_ppm k = Some pm -> #|pm| = #|mvp_bcaps Tf k|.
Proof. intros h. by have [e _ _ _] := born_pokb_split _ _ (born_ppm_ok _ _ h). Qed.

Lemma born_pcapTs_length k : #|born_pcapTs k| = #|mvp_bcaps Tf k|.
Proof.
  rw /born_pcapTs. destruct (born_ppm k) as [pm|] eqn:h; rw length_map; [exact (born_ppm_len _ _ h)|reflexivity].
Qed.

Lemma born_shiftn_id q i : PCUICSigmaCalculus.shiftn q (fun i => i) i = i.
Proof. clear - i q. rw /PCUICSigmaCalculus.shiftn. destruct (Nat.ltb_spec i q); lia. Qed.

Lemma born_pren_interp g0 k q γ t :
  interp g0 w γ (born_pren k q t) ≡ interp g0 w (fun i => γ (PCUICSigmaCalculus.shiftn q (born_rf k) i)) t.
Proof.
  rw /born_pren /born_rf. destruct (born_ppm k) as [pm|].
  - exact (interp_rename g0 w _ t γ).
  - apply interp_ext. intros n. rw born_shiftn_id. exact (eqS_refl _).
Qed.

Lemma born_prens_map k q l : born_prens k q l = map (born_pren k q) l.
Proof. rw /born_prens /born_pren. destruct (born_ppm k); [reflexivity|by rw map_id]. Qed.

Lemma born_prens_interp g0 k q γ l :
  map (interp g0 w γ) (born_prens k q l) ≡ map (interp g0 w (born_Et0 k q γ)) l.
Proof.
  rw born_prens_map map_map. apply map_eqS. apply In_All. intros a _. constructor.
  exact (born_pren_interp g0 k q γ a).
Qed.

Lemma born_mix_rf q Ec Et f i : tau_mix q Ec (fun i => Et (PCUICSigmaCalculus.shiftn q f i)) i = tau_mix q Ec Et (PCUICSigmaCalculus.shiftn q f i).
Proof.
  clear - q f i.
  rw /tau_mix /PCUICSigmaCalculus.shiftn. destruct (Nat.ltb_spec i q) as [lt|ge]; cbn.
  - rw (proj2 (Nat.ltb_lt i q) lt). reflexivity.
  - rw (proj2 (Nat.ltb_ge (q + f (i - q)) q) ltac:(lia)). reflexivity.
Qed.

Lemma born_pitx_in k l l' x : born_pitx k l = Some l' -> In x l -> In x l'.
Proof.
  rw /born_pitx. destruct (born_ppm k) as [pm|] eqn:h; [|intros e; injection e as <-; exact (fun h => h)].
  destruct (Nat.leb_spec #|pm| #|l|) as [hle|]; [|discriminate]. intros e; injection e as <-.
  have ok := born_ppm_ok _ _ h. have [e _ _ _] := born_pokb_split _ _ ok.
  intros hx. apply (born_permute_in _ _ ok); [lia|exact hx].
Qed.

Lemma born_unp_length k cs : #|cs| = #|mvp_bcaps Tf k| -> #|born_unp k cs| = #|mvp_bcaps Tf k|.
Proof.
  rw /born_unp. destruct (born_ppm k) as [pm|] eqn:h; [|exact (fun h => h)]. intros _.
  rw length_map length_seq. exact (born_ppm_len _ _ h).
Qed.

Lemma born_repm_length k cs : #|cs| = #|mvp_bcaps Tf k| -> #|born_repm k cs| = #|mvp_bcaps Tf k|.
Proof.
  rw /born_repm. destruct (born_ppm k) as [pm|] eqn:h; [|exact (fun h => h)]. intros _.
  rw length_map length_seq. exact (born_ppm_len _ _ h).
Qed.

Lemma born_unp_repm k cs : #|cs| = #|mvp_bcaps Tf k| -> born_unp k (born_repm k cs) = cs.
Proof.
  rw /born_unp /born_repm. destruct (born_ppm k) as [pm|] eqn:h; [|reflexivity]. intros hl.
  have ok := born_ppm_ok _ _ h. rw (born_ppm_len _ _ h). exact (born_unperm_permute _ _ ok ∅ cs hl).
Qed.

Lemma born_cap_env_rf k cs : #|cs| = #|mvp_bcaps Tf k| -> forall i,
  tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs (born_rf k i) ≡
  tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (born_unp k cs) i.
Proof.
  intros hl i. rw /born_rf /born_unp. destruct (born_ppm k) as [pm|] eqn:h; [|exact (eqS_refl _)].
  have ok := born_ppm_ok _ _ h. rw (born_ppm_len _ _ h). rw /tau_cap_env.
  destruct (Nat.ltb_spec i #|mvp_bcaps Tf k|) as [lt|ge].
  - rw (proj2 (Nat.ltb_lt _ _) (born_rho_lt _ _ ok i lt)). rw (born_rho_nth _ _ ok ∅ cs i hl lt). exact (eqS_refl _).
  - rw (born_rho_ge _ _ ok i ge). rw (proj2 (Nat.ltb_ge _ _) ge). exact (eqS_refl _).
Qed.

Lemma born_fit_unp k cs : #|cs| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (born_pcapTs k) p = Some B -> nth p cs ∅ ∈ interp gt w junk B) ->
  forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p (born_unp k cs) ∅ ∈ interp gt w junk B.
Proof.
  rw /born_pcapTs /born_unp. destruct (born_ppm k) as [pm|] eqn:h; [|intros _; exact (fun h => h)].
  intros hl hf p B hp. have ok := born_ppm_ok _ _ h. have e := born_ppm_len _ _ h.
  have hpl : p < #|mvp_bcaps Tf k| by (apply nth_error_Some_length in hp; rw length_map in hp; exact hp).
  rw e born_nth_mseq; [exact hpl|].
  apply hf. have hi := born_pinv_lt _ _ ok p hpl.
  rw nth_error_map (nth_error_nth' pm 0 (n := born_pinv pm p)); [lia|]. cbn.
  rw (born_pm_pinv _ _ ok p hpl). rw (nth_error_nth _ _ _ hp). reflexivity.
Qed.

Lemma born_fit_repm k cs : #|cs| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p cs ∅ ∈ interp gt w junk B) ->
  forall p B, nth_error (born_pcapTs k) p = Some B -> nth p (born_repm k cs) ∅ ∈ interp gt w junk B.
Proof.
  rw /born_pcapTs /born_repm. destruct (born_ppm k) as [pm|] eqn:h; [|intros _; exact (fun h => h)].
  intros hl hf p B hp. have ok := born_ppm_ok _ _ h. have e := born_ppm_len _ _ h.
  have hpl : p < #|pm| by (apply nth_error_Some_length in hp; rw length_map in hp; exact hp).
  rw born_nth_mseq; [exact hpl|].
  have hq := born_pm_lt _ _ ok p ltac:(lia).
  apply hf. rw nth_error_map (nth_error_nth' pm 0 hpl) in hp. cbn in hp. injection hp as <-.
  apply nth_error_nth'. rw length_map. exact hq.
Qed.

Lemma born_pitx_interp g0 k l l' γ cs0 Is : born_pitx k l = Some l' -> #|cs0| = #|mvp_bcaps Tf k| ->
  map (interp g0 w γ) l ≡ cs0 ++ Is -> map (interp g0 w γ) l' ≡ born_repm k cs0 ++ Is.
Proof.
  rw /born_pitx /born_repm. destruct (born_ppm k) as [pm|] eqn:h; [|intros e; injection e as <-; intros _; exact (fun h => h)].
  destruct (#|pm| <=? #|l|); [|discriminate]. intros e; injection e as <-. intros hl e.
  have ok := born_ppm_ok _ _ h. rw (born_ppm_len _ _ h).
  rw born_permute_map. refine (trans (fequal (born_permute (interp g0 w γ (tRel 0)) pm) e) _).
  rw (born_permute_app _ _ ok _ ∅ cs0 Is hl). exact (eqS_refl _).
Qed.



Section Fam.
Context (K : Set) (kof : K -> mvp_key) (cmd : K -> mutual_inductive_body).
Definition born_gkey (k : K) : list term := born_pkey (kof k).
Definition born_gcapTs (k : K) : list term := born_pcapTs (kof k).
Definition born_gokey (k : K) : list term := (kof k).2.
Definition born_gocapTs (k : K) : list term := map nb_type (mvp_bcaps Tf (kof k)).
Lemma born_gcapTs_length k : #|born_gcapTs k| = #|mvp_bcaps Tf (kof k)|.
Proof. exact (born_pcapTs_length _). Qed.

Lemma born_gKf_unp kk cs : #|cs| = #|mvp_bcaps Tf (kof kk)| ->
  born_fam_Kf gt tg mt caps v [] Bs K born_gkey born_gcapTs kk cs ≡
  born_fam_Kf gt tg mt caps v [] Bs K born_gokey born_gocapTs kk (born_unp (kof kk) cs).
Proof.
  intros hl. rw /born_fam_Kf born_gcapTs_length /born_gocapTs length_map.
  have hc := born_cap_env_rf _ cs hl. move: hc.
  rw /born_gkey /born_pkey /born_gokey /born_rf. destruct (born_ppm (kof kk)) as [pm|] eqn:h.
  - intros hc. rw map_map. apply map_eqS. apply In_All. intros a _. constructor.
    refine (trans (interp_rename _ _ _ a _) _). apply interp_ext. exact hc.
  - intros _. rw /born_unp h. exact (eqS_refl _).
Qed.

Lemma born_gadm_unp kk cs : born_fam_adm gt v [] K born_gcapTs kk cs ->
  born_fam_adm gt v [] K born_gocapTs kk (born_unp (kof kk) cs).
Proof.
  intros ad. have hl := born_fam_adm_length gt v [] K born_gcapTs _ _ ad.
  have hf := born_fam_adm_fit gt v [] K born_gcapTs _ _ ad.
  rw born_gcapTs_length in hl. constructor.
  - rw /born_gocapTs length_map born_unp_length; [exact hl|]. exact (eqS_refl _).
  - exact (born_fit_unp _ cs hl hf).
Qed.

Lemma born_grel_unp kk cs q R Ec Et : #|cs| = #|mvp_bcaps Tf (kof kk)| ->
  tau_ienv_rel gt mt (cmd kk) v (kof kk).1.2 [] #|born_gcapTs kk|
    (born_fam_Kf gt tg mt caps v [] Bs K born_gkey born_gcapTs kk cs) Bs cs q R Ec Et ->
  tau_ienv_rel gt mt (cmd kk) v (kof kk).1.2 [] #|born_gocapTs kk|
    (born_fam_Kf gt tg mt caps v [] Bs K born_gokey born_gocapTs kk (born_unp (kof kk) cs)) Bs
    (born_unp (kof kk) cs) q R Ec (born_Et0 (kof kk) q Et).
Proof.
  intros hl [h1 [h2 h3]]. split; [|split].
  - intros i hi hr. rw /born_Et0 /PCUICSigmaCalculus.shiftn. destruct (Nat.ltb_spec i q); [exact (h1 i hi hr)|lia].
  - intros i. refine (trans (h2 i) _).
    exact (fequal (fun l => penv gt (subst_instance_valuation (kof kk).1.2 v) (cmd kk) l i) (born_gKf_unp kk cs hl)).
  - intros i. rw /born_Et0.
    have e : PCUICSigmaCalculus.shiftn q (born_rf (kof kk)) (q + i) = q + born_rf (kof kk) i.
    { rw /PCUICSigmaCalculus.shiftn. destruct (Nat.ltb_spec (q + i) q); [lia|]. f_equal. f_equal. lia. }
    rw e. refine (trans (h3 _) _). rw born_gcapTs_length /born_gocapTs length_map.
    exact (born_cap_env_rf _ cs hl i).
Qed.

End Fam.
End BornPermDen.
End BornPermDen.
End ModelNestedBornPermDen.
