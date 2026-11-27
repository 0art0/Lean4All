(* Distributed under the terms of the MIT license. *)
(** * Run 138 (L6, [hk_den]): the denotation of a key of the emitted block

    The emitted block reads its nested occurrences through
    [mvp_bixn_key_b] ([NestedMvpBornNu.v]), not through the plain
    [mvp_born_key].  Without moved arguments ([mvs = []]) the bixn key is
    the born key over reordered captures ([mvp_bix_order]); since the
    reordering keeps every occurrence capture ([mvp_bix_order_in]) the
    capture-generic core [BornTau.born_tau_key_den_cs]
    ([ModelNestedBornTau.v]) applies:
    - [born_tau_bixn_den]: the occurrence denotes the original container
      block at the key arguments over the captures, the captures fit.
    The section context is the one of [BornTau] (same names, same
    hypotheses).  Keys with moved arguments are out of scope (their
    binders are dependent, outside the closed capture fit of TContainer).
    Nothing here is used by a gate.  No axiom, no admitted statement. *)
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
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.
From MetaRocq.SetModel Require Import ModelNestedTauSource NestedMvpShare NestedMvpBorn NestedMvpBornDen NestedMvpBornDenIn.
From MetaRocq.SetModel Require Import ModelNestedTauNewIndG.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2 NestedMvpBornDenIn ModelNestedBornTau ModelNestedBornCorrR.

Module ModelNestedBornSelf (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornCorrR.ModelNestedBornCorrR Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.
Import TauSource.
Import BornTau.
Import BornCorrR.

(** Run 140 (T3): the self branch of the born key oracle (used by
    [BornDen.born_bky]) and its soundness, in a file of its own. *)
Module BornSelf.
Section BornSelf.
Context {cf : checker_flags} {hxf : mvp_hxf}.
Context (gt : genv) (hgt : genv_ok gt) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
  (sht : iblock_shape mt xpredT) (v : valuation) (Tf : mvp_btab).
Let g' := tau_target_genv_at gt tg mt caps.
Let w := subst_instance_valuation [] v.
Context (xokf : mvp_key -> list term -> term -> term -> term -> bool).
Context (Bs : list ZFSet) (Bsl : #|Bs| = mt.(ind_npars)).
Hypothesis hk_xok : forall k D X γ x A,
  (mvp_is_app X = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g' w junk B) ->
  xokf k D X x A = true -> interp g' w γ x ∈ interp g' w γ A.

(** Run 140 (T3, keys 39/40 of typing's top): the self branch of the key
    oracle.  The container field reads (after [rdf]) as the key's own
    container at the key's arguments with some captures replaced, e.g.
    [All2i A B R (S n) l l'] for the key [All2i A B R n]: a key argument
    that is a capture [tRel c] fixes the new value [born_sval c] of that
    capture; any other key argument is read unchanged and must not
    mention a replaced capture.  The new capture values are typed by the
    key oracle [xokf] (identical captures keep their values).  The key
    returned is [k] itself; [born_lok] accepts it through its self
    disjunct ([born_gselfb]). *)
Fixpoint born_sval (q c : nat) (ka ra : list term) : term :=
  match ka, ra with
  | a :: ka, r :: ra => if a == tRel c then r else born_sval q c ka ra
  | _, _ => tRel (q + c)
  end.

Definition born_sargp (m q : nat) (ka0 ra0 : list term) (a r : term) : bool :=
  match a with
  | tRel c => if c <? m then r == born_sval q c ka0 ra0 else r == tRel (q + c)
  | _ => (r == lift0 q a) && forallb (fun c => (born_sval q c ka0 ra0 == tRel (q + c)) || noccur_between c 1 a) (seq 0 m)
  end.

Definition born_scaps (m q : nat) (ka ra : list term) : list term :=
  List.rev (map (fun c => born_sval q c ka ra) (seq 0 m)).

(** A fixed application, so that the β oracle reads the domain list. *)
Definition born_sX : term := tApp (mkBindAnn nAnon Relevant) sProp sProp (tRel 0) (tRel 0) (tRel 0) (tRel 0).

Definition born_sfitb (k : mvp_key) (fd : list term) (q : nat) (ra : list term) : bool :=
  let kc := map nb_type (mvp_bcaps Tf k) in
  forallb (fun c => if born_sval q c k.2 ra == tRel (q + c) then true else
     match nth_error kc (#|kc| - 1 - c) with
     | Some B => if closedn 0 B then if tau_free tg 0 B then xokf k (fd ++ List.rev kc) born_sX (born_sval q c k.2 ra) B
                 else false else false
     | None => false
     end) (seq 0 #|kc|).

Definition born_sselfb (k : mvp_key) (fd : list term) (q : nat) (ind : inductive) (u : Instance.t) (args : list term) :
  option (nat * list term) :=
  let m := #|mvp_bcaps Tf k| in
  let n := #|k.2| in
  let ra := firstn n args in
  let itx := born_scaps m q k.2 ra ++ skipn n args in
  if (inductive_mind ind == k.1.1) && negb (k.1.1 == tg) && (u == k.1.2) && (#|ra| =? n) then
  if forallb2 (born_sargp m q k.2 ra) k.2 ra then
  if forallb (tau_free tg (q + m + mt.(ind_npars))) itx then
  if forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k)) then
  if born_sfitb k fd q ra then Some (inductive_ind ind, itx)
  else None else None else None else None else None.

Lemma born_scaps_length m q ka ra : #|born_scaps m q ka ra| = m.
Proof. by rewrite /born_scaps List.length_rev length_map length_seq. Qed.

Lemma born_scaps_rev_nth m q ka ra (f : term -> ZFSet) c : c < m ->
  nth c (List.rev (map f (born_scaps m q ka ra))) ∅ = f (born_sval q c ka ra).
Proof.
  intros hc. rewrite /born_scaps -map_rev List.rev_involutive map_map.
  rewrite (nth_indep _ ∅ (f (born_sval q 0 ka ra))); [by rewrite length_map length_seq|].
  rewrite (map_nth (fun c => f (born_sval q c ka ra))) seq_nth; [exact hc|]. reflexivity.
Qed.

Lemma born_scaps_in m q ka ra c : c < m -> In (born_sval q c ka ra) (born_scaps m q ka ra).
Proof.
  intros hc. rewrite /born_scaps. apply (proj1 (List.in_rev _ _)). apply (in_map (fun c => born_sval q c ka ra)). apply in_seq. lia.
Qed.

(** The self branch is sound: the container field reads as the key's own
    copy at the new capture values. *)
Lemma born_sself_den k cmdk Ks cs_k (fd : list term) q R Ec Et tc ind u args b' itx
  (cu : closedu_instance 0 k.1.2)
  (ut_length : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)|)
  (key_length : #|k.2| = cmdk.(ind_npars))
  (cs_length : #|cs_k| = #|mvp_bcaps Tf k|)
  (cs_fit : forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p cs_k ∅ ∈ interp gt w junk B)
  (Ks_key : forall i, i < cmdk.(ind_npars) -> penv gt (subst_instance_valuation k.1.2 v) cmdk Ks i ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs_k) (nth i (List.rev k.2) (tRel 0)))
  (rel : tau_ienv_rel gt mt cmdk v k.1.2 [] #|mvp_bcaps Tf k| Ks Bs cs_k q R Ec Et)
  (free : tau_free tg (q + cmdk.(ind_npars)) tc = true)
  (hb : born_sselfb k fd q ind u args = Some (b', itx))
  (hrd : interp g' w (tau_mix q Ec Et) (tau_spec k.1.2 k.2 q tc) ≡ interp g' w (tau_mix q Ec Et) (tInd ind u args))
  (fl : #|fd| = q)
  (hfd : tau_fd_inv gt tg mt caps v [] fd Ec)
  (hnoR : forallb (tau_noR R) itx = true) :
  exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
   ((#|cs'| ≡ #|mvp_bcaps Tf k|) ∧
    (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p cs' ∅ ∈ interp gt w junk B)) ∧
   (map (interp gt w Et) itx ≡ cs' ++ Is' ∧
    interp gt (subst_instance_valuation k.1.2 v) Ec tc ≡
    iblock_original gt k.1.1 b' k.1.2 v
      (map (interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs')) k.2) Is'))).
Proof.
  pose proof (tau_ifixed_corr gt hgt tg mt caps sht cmdk xpredT v k.1.2 [] cu ut_length #|mvp_bcaps Tf k| k.2
    (map nb_type (mvp_bcaps Tf k)) Ks Bs cs_k key_length (length_map _ _) cs_length Bsl Ks_key q R Ec Et tc rel free) as hfx.
  pose proof (tau_mix_rel gt mt cmdk v k.1.2 [] #|mvp_bcaps Tf k| Ks Bs cs_k q R Ec Et rel) as hmr.
  move: hb. rewrite /born_sselfb.
  destruct (forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k))) eqn:h4;
    [|cbv zeta; by repeat match goal with |- context [if ?b then _ else _] => destruct b end].
  pose proof (tau_dom_mem gt tg mt caps sht cmdk xpredT v k.1.2 [] ut_length #|mvp_bcaps Tf k| k.2
    (map nb_type (mvp_bcaps Tf k)) Ks Bs cs_k key_length (length_map _ _) cs_length Bsl h4 cs_fit
    fd q R Ec Et rel fl hfd) as hmem.
  cbv zeta.
  set (m := #|mvp_bcaps Tf k|) in *. set (n := #|k.2|). set (ra := firstn n args).
  set (sv := fun c => born_sval q c k.2 ra).
  destruct ((inductive_mind ind == k.1.1) && negb (k.1.1 == tg) && (u == k.1.2) && (#|ra| =? n)) eqn:h1;
    [|discriminate].
  destruct (forallb2 (born_sargp m q k.2 ra) k.2 ra) eqn:h2; [|discriminate].
  destruct (forallb (tau_free tg (q + m + mt.(ind_npars))) (born_scaps m q k.2 ra ++ skipn n args)) eqn:h3;
    [|discriminate].
  destruct (born_sfitb k fd q ra) eqn:h5; [|discriminate].
  intros [= <- <-].
  destruct (andb_prop _ _ h1) as [h1' _]. destruct (andb_prop _ _ h1') as [h1'' he].
  destruct (andb_prop _ _ h1'') as [hm hCt].
  move: hm. destruct (eqb_spec (inductive_mind ind) k.1.1) as [emind|]; [intros _|discriminate].
  move: he. destruct (eqb_spec u k.1.2) as [eu|]; [intros _|discriminate].
  apply negbTE in hCt.
  set (itx := born_scaps m q k.2 ra ++ skipn n args) in *.
  set (E := tau_mix q Ec Et) in *.
  assert (hconv : forall t, In t itx -> interp g' w E t ≡ interp gt w Et t).
  { intros t ht. refine (trans (tau_noR_interp g' w R t E Et (proj1 (forallb_forall _ _) hnoR t ht) hmr) _).
    exact (tau_free_interp gt tg mt caps [] v _ t Et (proj1 (forallb_forall _ _) h3 t ht)). }
  have hsvin : forall c, c < m -> In (sv c) itx.
  { intros c hc. apply in_or_app. left. exact (born_scaps_in m q k.2 ra c hc). }
  destruct rel as [_ [_ ht]].
  set (cs' := map (interp gt w Et) (born_scaps m q k.2 ra)).
  set (CE := tau_cap_env gt mt v [] m Bs cs').
  have hcsl : #|cs'| = m by rewrite /cs' length_map born_scaps_length.
  have hCE : forall c, c < m -> CE c = interp gt w Et (sv c).
  { intros c hc. rewrite /CE /tau_cap_env. destruct (Nat.ltb_spec c m); [|lia].
    exact (born_scaps_rev_nth m q k.2 ra (interp gt w Et) c hc). }
  have hCE2 : forall c, m <= c -> CE c = penv gt w mt Bs (c - m).
  { intros c hc. rewrite /CE /tau_cap_env. destruct (Nat.ltb_spec c m); [lia|reflexivity]. }
  assert (hEt2 : forall c, m <= c -> Et (q + c) ≡ penv gt w mt Bs (c - m)).
  { intros c hc. refine (trans (ht c) _). rewrite /tau_cap_env. destruct (Nat.ltb_spec c m); [lia|reflexivity]. }
  have hEq : forall i, E (q + i) = Et (q + i).
  { intros i. rewrite /E /tau_mix. destruct (Nat.ltb_spec (q + i) q); [lia|reflexivity]. }
  exists cs'. exists (map (interp gt w Et) (skipn n args)). split; [split|split].
  - rewrite hcsl. reflexivity.
  - intros p B hp.
    have hpm : p < m by (apply nth_error_Some_length in hp; rewrite length_map in hp; exact hp).
    set (c := m - 1 - p).
    have hcm : c < m by lia.
    have ep : nth p cs' ∅ = interp gt w Et (sv c).
    { rewrite -(hCE c hcm) /CE /tau_cap_env. destruct (Nat.ltb_spec c m); [|lia].
      rewrite rev_nth; [lia|]. rewrite hcsl. f_equal. lia. }
    rewrite ep.
    move: h5. rewrite /born_sfitb => /forallb_forall /(_ c) h5.
    have h5' := h5 ltac:(apply in_seq; rewrite length_map; lia).
    fold m in h5'. rewrite length_map in h5'. fold m in h5'.
    have epc : m - 1 - c = p by lia.
    move: h5'. destruct (eqb_spec (born_sval q c k.2 ra) (tRel (q + c))) as [es|es]; intros h5'.
    + rewrite /sv es. cbn [interp].
      refine (transpS (fun x => x ∈ interp gt w junk B) _ (cs_fit p B hp)).
      refine (sym (trans (ht c) _)). rewrite /tau_cap_env. destruct (Nat.ltb_spec c m); [|lia].
      rewrite rev_nth; [lia|]. rewrite cs_length. replace (m - S c) with p by lia. reflexivity.
    + rewrite epc hp in h5'.
      destruct (closedn 0 B) eqn:hcl; [|discriminate]. destruct (tau_free tg 0 B) eqn:hfB; [|discriminate].
      have hx := hk_xok k (fd ++ List.rev (map nb_type (mvp_bcaps Tf k))) born_sX E (sv c) B (fun _ => hmem) h5'.
      refine (transp2S (fun x y => x ∈ y) (hconv _ (hsvin c hcm)) _ hx).
      refine (trans (tau_free_interp gt tg mt caps [] v 0 B E hfB) _).
      exact (interp_closed gt w 0 B E junk _ hfB (fun n0 h0 => match Nat.nlt_0_r n0 h0 with end)).
  - rewrite map_app. reflexivity.
  - refine (trans hfx (trans hrd _)).
    destruct ind as [C b]. cbn in emind. subst C u.
    assert (e3u : forall ind l, g_ind gt ind k.1.2 w l ≡ g_ind gt ind k.1.2 v l).
    { intros ind l. destruct hgt as [_ [hi _]]. apply (hi ind k.1.2 k.1.2 w v l). split; [reflexivity|]. intros i.
      rewrite -subst_instance_universe_val'. f_equal.
      destruct (nth_in_or_default i k.1.2 Universe.zero) as [hui| ->]; [|apply closedu_subst_instance_universe; reflexivity].
      apply closedu_subst_instance_universe. move/forallb_forall: cu. now apply. }
    assert (hpair : forall a r, born_sargp m q k.2 ra a r = true -> interp g' w E r ≡ interp g' w CE a).
    { assert (hother : forall a r, (r == lift0 q a) &&
          forallb (fun c => (born_sval q c k.2 ra == tRel (q + c)) || noccur_between c 1 a) (seq 0 m) = true ->
          interp g' w E r ≡ interp g' w CE a).
      { intros a x hh. destruct (andb_prop _ _ hh) as [hr hf]. have ex : x = lift0 q a by apply (eqb_eq _ _ hr). rewrite ex.
        refine (trans (interp_lift0 g' w q a E) _).
        apply (interp_noccur g' w a (fun c => (c <? m) && negb (born_sval q c k.2 ra == tRel (q + c)))).
        - intros c. move/andP => [/Nat.ltb_lt hc hn]. move: hf => /forallb_forall /(_ c ltac:(apply in_seq; lia)).
          by rewrite (negbTE hn).
        - intros i hi. cbv beta. rewrite hEq. destruct (Nat.ltb_spec i m) as [lt|ge].
          + try rewrite (proj2 (Nat.ltb_lt i m) lt) in hi; cbn [andb] in hi. move/negbFE: hi. destruct (eqb_spec (born_sval q i k.2 ra) (tRel (q + i))) as [es|]; [intros _|discriminate].
            rewrite (hCE i lt) /sv es. reflexivity.
          + rewrite hCE2; [exact ge|]. exact (hEt2 i ge). }
      intros a r h. destruct a; try exact (hother _ _ h).
      match goal with h : born_sargp _ _ _ _ (tRel ?x) _ = true |- _ => rename x into c end.
      move: h. rewrite /born_sargp. destruct (Nat.ltb_spec c m) as [lt|ge].
      - destruct (eqb_spec r (born_sval q c k.2 ra)) as [->|]; [intros _|discriminate]. cbn [interp]. rewrite (hCE c lt). exact (hconv _ (hsvin c lt)).
      - destruct (eqb_spec r (tRel (q + c))) as [->|]; [intros _|discriminate]. cbn [interp]. rewrite hEq hCE2; [exact ge|]. exact (hEt2 c ge). }
    assert (aux : forall ka rb, forallb2 (born_sargp m q k.2 ra) ka rb = true ->
      map (interp g' w E) rb ≡ map (interp g' w CE) ka).
    { induction ka as [|a ka IH]; intros [|r rb] h; cbn in h |- *; try discriminate; try reflexivity.
      destruct (andb_prop _ _ h) as [h0 h'].
      exact (trans (fequal (fun x => x :: map (interp g' w E) rb) (hpair a r h0))
                   (fequal (fun l => interp g' w CE a :: l) (IH rb h'))). }
    have hsplit : args = ra ++ skipn n args by rewrite /ra firstn_skipn.
    cbn [interp]. unfold g' at 1, tau_target_genv_at. cbn [g_ind inductive_mind inductive_ind]. rewrite hCt.
    unfold iblock_original. refine (trans (e3u _ _) _).
    rewrite {1}hsplit map_app.
    refine (trans (fequal (fun l => g_ind gt (mkInd k.1.1 b) k.1.2 v (l ++ map (interp g' w E) (skipn n args)))
      (aux k.2 ra h2)) _).
    apply (fequal (fun l => g_ind gt (mkInd k.1.1 b) k.1.2 v (map (interp g' w CE) k.2 ++ l))).
    apply ST.map_eqS. intros a ha. apply hconv. apply in_or_app. right. exact ha.
Qed.

End BornSelf.
End BornSelf.
End ModelNestedBornSelf.
