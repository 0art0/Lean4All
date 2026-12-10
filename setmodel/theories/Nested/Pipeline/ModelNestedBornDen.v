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
Import MetaRocq.SetModel.Nested.NestedMvpIContainer.NestedMvpIContainerNpr.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.
From MetaRocq.SetModel Require Import ModelNestedTauSource NestedMvpShare NestedMvpBorn NestedMvpBornDenIn.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornDenIn.NestedMvpBornDen.
From MetaRocq.SetModel Require Import ModelNestedTauNewIndG.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2 NestedMvpBornDenIn ModelNestedBornTau ModelNestedBornCorrR ModelNestedBornSelf ModelNestedBetaInst ModelNestedBornDenMv.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBetaInst.ModelNestedNokBeta.
From MetaRocq.SetModel Require Import NestedMvpBornPerm ModelNestedBornPermDen.
From MetaRocq.PCUIC Require PCUICSigmaCalculus.

Module ModelNestedBornDen (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornPermDen.ModelNestedBornPermDen Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.
Import TauSource.
Import BornTau.
Import BornCorrR.

Module BornDen.
Import BornPermDen.

(** Run 138 (L6, [hk_den]): the key of the emitted block ([mvp_bixn_key_b])
    without moved arguments is the born key over reordered captures. *)
Lemma mvp_bix_order_in d ps cs i : In i cs -> In i (mvp_bix_order d ps cs).
Proof. exact (BornDenMv.mvp_bix_order_in d ps cs i). Qed.
Section NoMove.
Context (tg : kername) (cty : nat -> option nested_binder) (pars : context) (nr d : nat).
Lemma mvp_bixn_nomv_kept j ps : mvp_bixn_mvs_b tg cty pars nr d j ps = [] -> mvp_bixn_kept_b tg cty pars nr d j ps = ps.
Proof.
  induction ps as [|a ps IH] in j |- *; [done|]. cbn. destruct mvp_bixn_mvb_b; [discriminate|]. cbn.
  intros h. by rw (IH _ h).
Qed.
Lemma mvp_bixn_nomv_args cs r j ps : mvp_bixn_mvs_b tg cty pars nr d j ps = [] ->
  mvp_bixn_args_b tg cty pars nr d 0 cs r j ps = map (mvp_abstract cs d) ps.
Proof.
  induction ps as [|a ps IH] in j |- *; [done|]. cbn. destruct mvp_bixn_mvb_b; [discriminate|]. cbn.
  intros h. by rw lift0_id (IH _ h).
Qed.
Lemma mvp_bixn_nomv_binders u cs r j prev ps pars' ms : mvp_bixn_mvs_b tg cty pars nr d j ps = [] ->
  mvp_bixn_binders_b tg cty pars nr d u cs r j prev ps pars' = Some ms -> ms = [].
Proof.
  induction ps as [|a ps IH] in j, prev, pars' |- *; destruct pars' as [|dc pars']; cbn; try congruence.
  destruct mvp_bixn_mvb_b; [discriminate|]. cbn. exact (IH _ _ _).
Qed.
End NoMove.

(** The bixn normalisation as an instance of [mvp_born_norm_den_g]: the
    table insertion is [mvp_badd_key], the per-key statement assumes the key
    in the final table. *)
Lemma mvp_badd_key_ext k bs T : exists E, mvp_badd_key k bs T = T ++ E.
Proof. rw /mvp_badd_key. destruct existsb; [exists []; by rw app_nil_r|by eexists]. Qed.

Lemma mvp_badd_key_in k bs T : In k (mvp_bkeys (mvp_badd_key k bs T)).
Proof.
  rw /mvp_badd_key /mvp_bkeys. destruct existsb eqn:e.
  - apply existsb_exists in e as [[k0 c0] [hin he]]. apply eqb_eq in he. cbn in he. subst k0.
    exact (in_map fst T (k, c0) hin).
  - rw map_app. apply in_or_app. right. by left.
Qed.

Section BixnNormDen.
Context {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (tg : kername) (md : mutual_inductive_body).
Context {X : Type} (R : X -> X -> Prop) (Rrefl : forall x, R x x) (Rtrans : forall x y z, R x y -> R y z -> R x z).
Context (den : term -> X).
Context (hcong : forall ind u l l', Forall2 (fun a a' => R (den a) (den a')) l l' -> R (den (tInd ind u l)) (den (tInd ind u l'))).
Context (Tf : mvp_btab) (d : nat) (cty : nat -> option nested_binder).

Definition mvp_bixn_key_den_in : Prop :=
  forall ind u args ind' k' cs bs mvs c b0,
    mvp_bixn_key Σ tg d cty (tInd ind u args) = Some (ind', k', cs, bs, mvs) ->
    mvp_bcontainer Σ ind' = Some (c, b0) -> In k' (mvp_bkeys Tf) ->
    R (den (tInd ind u args)) (den (mvp_born_ref Σ tg md Tf d ind' k' (mvp_bix_idx cs mvs c args))).
Hypothesis hkey : mvp_bixn_key_den_in.

Theorem mvp_bixn_norm_den_in t : forall T, (exists E, Tf = (mvp_bixn_norm Σ tg md T d cty t).1 ++ E) ->
  R (den t) (den (mvp_bixn_norm Σ tg md T d cty t).2).
Proof.
  refine (mvp_born_norm_den_g Σ tg md R Rrefl Rtrans den hcong Tf d
    (fun ind u l => match mvp_bixn_key Σ tg d cty (tInd ind u l) with
      | Some (ind', k', cs, bs, mvs) => Some (ind', k', bs, fun c => mvp_bix_idx cs mvs c l)
      | None => None end)
    mvp_badd_key mvp_badd_key_ext (fun k _ T => In k (mvp_bkeys T)) mvp_badd_key_in
    (fun k bs T E h => ltac:(rw /mvp_bkeys map_app; exact (in_or_app _ _ _ (or_introl h)))) (fun k bs T h => h)
    (fun T => mvp_bixn_norm Σ tg md T d cty) _ _ _ t).
  - intros T t0 h. destruct t0; try reflexivity. by destruct (h _ _ _ eq_refl).
  - intros T ind u args. cbn [mvp_bixn_norm]. fold (mvp_born_gos (fun T => mvp_bixn_norm Σ tg md T d cty) T args).
    cbv zeta. destruct mvp_bixn_key as [[[[[ind' k'] cs] bs] mvs]|]; reflexivity.
  - intros ind u args ind' k' bs ix c b0 hk hbc hin.
    destruct mvp_bixn_key as [[[[[i1 k1] cs] bs1] mvs]|] eqn:hbk; [|discriminate].
    injection hk as -> -> -> <-. exact (hkey ind u args ind' k' cs bs mvs c b0 hbk hbc hin).
Qed.
End BixnNormDen.


Section BornDen.
Context {cf : checker_flags} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context {orc : NestedMvpInfer.mvp_orc}.
(** The model of the target block. *)
Context (Σt : global_env) {Σ0 : global_env} (wfr : wf Σ0) (heq0 : Σ0.(universes) = Σt.(universes))
  {hup : NestedMvpInfer.mvp_up_sound (global_constraints Σt)}
  (gt : genv) (hgt : genv_ok gt) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
  (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT) (blk : tau_block_okb tg mt = true)
  (modeled : realized_env_model Σt gt) (dt : declared_minductive Σt tg mt)
  φ (instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [])
  v (valid : satisfies v (global_ext_constraints (Σt, φ))).
(** The born block over the source declarations [Σ] at the final table [Tf]. *)
Context (Σ : global_declarations) (md : mutual_inductive_body) (Tf : mvp_btab)
  (hinst : (abstract_instance mt.(ind_universes) : Instance.t) = mvp_instance md)
  (hnp : mt.(ind_npars) = mvp_npars md)
  (hnd : NoDup (mvp_bkeys Tf)).
Let g' := tau_target_genv_at gt tg mt caps.
Let w := subst_instance_valuation [] v.

(** The target indices of the copies of a key of the table. *)
Definition mvp_bcopy_idx (k : mvp_key) (cmd : mutual_inductive_body) : list nat :=
  map (fun b => #|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys Tf) k + b)) (seq 0 #|cmd.(ind_bodies)|).

(** The per-key facts, for every key of the table with its container. *)
Context (xokf : mvp_key -> list term -> term -> term -> term -> bool)
  (nokf : mvp_key -> list term -> term -> term -> bool).
Context (Bs : list ZFSet) (Bsl : #|Bs| = mt.(ind_npars)) (fit : pars_fit gt mt w Bs).
Hypothesis hk_xok : forall k D X γ x A,
  (mvp_is_app X = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g' w junk B) ->
  xokf k D X x A = true -> interp g' w γ x ∈ interp g' w γ A.
Hypothesis hk_nok : forall k D γ t t',
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' w junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt w mt Bs i) ->
  nokf k D t t' = true -> interp g' w γ t ≡ interp g' w γ t'.
Hypothesis hk_decl : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  container_decl_z Σt k.1.1 cmd.
Hypothesis hk_cu : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd -> closedu_instance 0 k.1.2.
Hypothesis hk_inst : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  consistent_instance_ext (Σt, φ) cmd.(ind_universes) k.1.2.
Hypothesis hk_free : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k)) = true.
(** Run 145: extra per-key argument predicate [Pk] (see [BornPk]). *)
Context (Pk : mvp_key -> Instance.t -> term -> context_decl -> Prop).
Hypothesis hk_pnb : forall k, BornPk.born_pk_nb (Pk k).
Hypothesis hk_pm : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  BornPk.born_pk_ok gt tg mt caps v [] Bs #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) (Pk k).
Hypothesis hk_args : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
    BornPk.born_kargs Σt tg mt φ #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) ue (Pk k) k.1.2 k.2 (List.rev cmd.(ind_params)).
Hypothesis hk_cert : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_bcopy_idx k cmd) #|mvp_bcaps Tf k| k.2
    (map nb_type (mvp_bcaps Tf k)) (xokf k) (nokf k) = true.
Hypothesis hk_caps : forall k cmd b j, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  nth_error (mvp_bcopy_idx k cmd) b = Some j -> caps j = #|mvp_bcaps Tf k|.

Section LocalEnv.
(** The local environment. *)
Context (d : nat) (cty : nat -> option nested_binder) (E : nat -> ZFSet).
Hypothesis hγ : forall i, E (d + i) ≡ penv gt w mt Bs i.
Hypothesis hcty : forall i b p, cty i = Some b -> E i ∈ interp gt w junk (lift0 p b.(nb_type)).


(** Run 138 (L6, [hk_den]): the same reading for the key of the emitted
    block ([mvp_bixn_key_b], [mvp_ftk] on) when no argument moves. *)
Lemma born_tau_bixn_den ind u args ind' k' cs bs c b0 :
  mvp_bixn_key_b Σ tg d cty (tInd ind u args) = Some (ind', k', cs, bs, []) ->
  mvp_bcontainer Σ ind' = Some (c, b0) -> In k' (mvp_bkeys Tf) ->
  #|map E (List.rev cs)| = #|bs| /\
  (forall p B, nth_error (map nb_type bs) p = Some B -> Box (nth p (map E (List.rev cs)) ∅ ∈ interp gt w junk B)) /\
  Box (interp g' w E (tInd ind u args) ≡
    iblock_original gt ind'.(inductive_mind) ind'.(inductive_ind) k'.1.2 v
      (map (interp g' w (tau_cap_env gt mt v [] #|bs| Bs (map E (List.rev cs)))) k'.2)
      (map (interp g' w E) (skipn c.(ind_npars) args))).
Proof.
  intros hbk hbc hinp. move: hbk. rw /mvp_bixn_key_b.
  destruct (eqb_spec ind.(inductive_mind) tg) as [_|hCt']; [discriminate|].
  destruct (mvp_bcontainer Σ ind) as [[c1 b1]|] eqn:hbc1; [|discriminate].
  have hnpa : forall l, mvp_ind_npars Σ ind l = ind_npars c1.
  { intros l.
    exact (mvp_bcontainer_npars _ _ _ _ _ hbc1). }
  have hocc : forall l, firstn (ind_npars c1) l = firstn (ind_npars c1) args -> forall i,
    i < d /\ (exists a, In a (firstn (ind_npars c1) args) /\ noccur_between i 1 a = false) ->
    In i (mvp_occ_captures Σ d (tInd ind u l)).
  { intros l hl i hi. apply (proj2 (mvp_occ_captures_spec Σ d ind u l i)).
    by rw hnpa hl. }
  have hbkey : forall i1 k1 cs0 bs0, mvp_born_key Σ tg d cty (tInd ind u args) = Some (i1, k1, cs0, bs0) ->
    i1 = ind /\ cs0 = mvp_occ_captures Σ d (tInd ind u args) /\ mvp_born_binders cty 0 (List.rev cs0) = Some bs0.
  { intros i1 k1 cs0 bs0. rw /mvp_born_key.
    destruct (eqb_spec ind.(inductive_mind) tg) as [|_]; [contradiction|]. rw hbc1.
    destruct (_ && _ && _ && _); [|discriminate].
    destruct mvp_born_binders as [bs1|] eqn:hbb; [|discriminate].
    intros e. injection e as <- _ <- <-. fold (mvp_occ_captures_old Σ d (tInd ind u args)) in hbb |- *.
    fold (mvp_occ_captures Σ d (tInd ind u args)) in hbb |- *. done. }
  have hfin : forall cs1 bs1, mvp_born_binders cty 0 (List.rev cs1) = Some bs1 ->
    (forall i, In i (mvp_occ_captures Σ d (tInd ind u args)) -> In i cs1) ->
    ind' = ind -> k' = (ind.(inductive_mind), u, map (mvp_abstract cs1 d) (firstn (ind_npars c1) args)) ->
    cs = cs1 -> bs = bs1 -> (#|map E (List.rev cs)| = #|bs| /\
  (forall p B, nth_error (map nb_type bs) p = Some B -> Box (nth p (map E (List.rev cs)) ∅ ∈ interp gt w junk B)) /\
  Box (interp g' w E (tInd ind u args) ≡
    iblock_original gt ind'.(inductive_mind) ind'.(inductive_ind) k'.1.2 v
      (map (interp g' w (tau_cap_env gt mt v [] #|bs| Bs (map E (List.rev cs)))) k'.2)
      (map (interp g' w E) (skipn c.(ind_npars) args)))).
  { intros cs1 bs1 hbb hsub -> -> -> ->. rw hbc1 in hbc. injection hbc as -> ->.
    exact (born_tau_key_den_cs Σt gt tg mt caps modeled v Σ md Tf hnp Bs Bsl hk_cu d cty E hγ hcty ind u args cs1 bs1 c _ hCt' hbc1 hbb
      (fun i hi => hsub i (hocc args eq_refl i hi)) hinp). }
  have hborn : forall cs0 bs0 i1 k1, mvp_born_key Σ tg d cty (tInd ind u args) = Some (i1, k1, cs0, bs0) ->
    ((if #|cs0| <=? 1 then Some (i1, k1, cs0, bs0, @nil term)
     else match mvp_born_binders cty 0 (List.rev (mvp_bix_order d (firstn (ind_npars c1) args) cs0)) with
          | Some bs2 => Some (i1, (inductive_mind ind, u, map (mvp_abstract (mvp_bix_order d (firstn (ind_npars c1) args) cs0) d)
                         (firstn (ind_npars c1) args)), mvp_bix_order d (firstn (ind_npars c1) args) cs0, bs2, @nil term)
          | None => None end) : option (inductive * mvp_key * list nat * list nested_binder * list term)) = Some (ind', k', cs, bs, []) -> (#|map E (List.rev cs)| = #|bs| /\
  (forall p B, nth_error (map nb_type bs) p = Some B -> Box (nth p (map E (List.rev cs)) ∅ ∈ interp gt w junk B)) /\
  Box (interp g' w E (tInd ind u args) ≡
    iblock_original gt ind'.(inductive_mind) ind'.(inductive_ind) k'.1.2 v
      (map (interp g' w (tau_cap_env gt mt v [] #|bs| Bs (map E (List.rev cs)))) k'.2)
      (map (interp g' w E) (skipn c.(ind_npars) args)))).
  { intros cs0 bs0 i1 k1 hbk. destruct (hbkey _ _ _ _ hbk) as (-> & -> & hbb0). destruct (_ <=? _).
    - intros e. injection e as <- <- <- <-. rw hbc1 in hbc. injection hbc as -> ->.
      exact (born_tau_key_den Σt gt tg mt caps modeled v Σ md Tf hnp Bs Bsl hk_cu d cty E hγ hcty ind u args ind k1 _ bs0 c _ hbk hbc1 hinp).
    - destruct (mvp_born_binders cty 0 (List.rev (mvp_bix_order d (firstn (ind_npars c1) args) (mvp_occ_captures Σ d (tInd ind u args))))) as [bs2|] eqn:hbb; [|discriminate]. intros e. injection e as <- <- <- <-.
      exact (hfin _ _ hbb (mvp_bix_order_in _ _ _) eq_refl eq_refl eq_refl eq_refl). }
  destruct (forallb _ _ && (ind_npars_rec c1 =? ind_npars c1)) eqn:h1.
  { rw /mvp_bix_key. destruct (eqb_spec ind.(inductive_mind) tg) as [|_]; [contradiction|]. rw hbc1.
    move/andP: h1 => [h1 _]. rw h1.
    case hbk : (mvp_born_key Σ tg d cty (tInd ind u args)) => [[[[i1 k1] cs0] bs0]|]; [|discriminate]. exact (hborn _ _ _ _ hbk). }
  destruct (forallb _ (combine _ _) && _) eqn:h2.
  { case hbk : (mvp_born_key Σ tg d cty (tInd ind u args)) => [[[[i1 k1] cs0] bs0]|]; [|discriminate]. exact (hborn _ _ _ _ hbk). }
  clear hborn hbkey h1 h2.
  destruct (_ && _ && _ && _) eqn:h3; [|discriminate].
  destruct mvp_born_binders as [bs2|] eqn:hbb; [|discriminate].
  destruct mvp_bixn_binders_b as [ms|] eqn:hms; [|discriminate].
  destruct (forallb (fun nb => no_ind_occ tg nb.(nb_type)) ms); [|discriminate]. intros e. injection e as <- <- <- <- hmv.
  have ems := mvp_bixn_nomv_binders _ _ _ _ _ _ _ _ _ _ _ _ _ hmv hms. subst ms.
  rw app_nil_r in hfin |- *.
  rw hmv in hinp hfin |- *. cbn [length] in hfin. cbn [length].
  rw mvp_bixn_nomv_args // in hinp. rw mvp_bixn_nomv_args // in hfin. rw mvp_bixn_nomv_args //.
  rw mvp_bixn_nomv_kept // firstn_skipn in hbb. rw mvp_bixn_nomv_kept // firstn_skipn in hfin.
  rw mvp_bixn_nomv_kept // firstn_skipn.
  exact (hfin _ _ hbb (fun i hi => mvp_bix_order_in _ _ _ i hi) eq_refl eq_refl eq_refl eq_refl).
Qed.
End LocalEnv.

(** The key read off a container-fixed field [tc] at depth [q] of a copy of
    [k]: the bixn key of [tau_spec k q tc] over the captures of [k] (the
    earlier fields are not capturable), when no argument moves, the key is
    a table entry over its container, and the target indices do not read
    the earlier fields and avoid the target. *)
Lemma forallb2_nb_type l l' : forallb2 (fun b b' : nested_binder => b.(nb_type) == b'.(nb_type)) l l' ->
  map nb_type l = map nb_type l'.
Proof. exact (BornDenMv.forallb2_nb_type l l'). Qed.

Definition born_bcty (kc : list nested_binder) (q i : nat) : option nested_binder :=
  if i <? q then None else if #|kc| <=? i - q then None else
  match nth_error kc (#|kc| - 1 - (i - q)) with
  | Some b => if closedn 0 b.(nb_type) then
      Some {| nb_name := b.(nb_name); nb_sort := b.(nb_sort); nb_type := mvp_lower (#|kc| - 1 - (i - q)) b.(nb_type) |}
    else None
  | None => None
  end.

(** The reduct read off the container field ([rdf], e.g. the emitter's
    [mvp_born_red_b2]; [tau_spec] itself is an instance) and the capture
    types of the earlier fields ([born_cfy], matching [mvp_born_capty]; [None] is an
    instance).  The soundness of [rdf] is assumed where the key is used
    ([born_bky_den] premise [hrd]). *)
Context (rdf : mvp_key -> nat -> term -> term).

(** Capture types of the earlier fields, read off the field domains [fd]
    (closed, target-free entries; probe 138j: these agree with the
    emitter's [mvp_born_capty] on convSpec0). *)
Definition born_cfy (fd : list term) (i : nat) : option nested_binder :=
  match nth_error fd i with
  | Some X => if mvp_wfu 0 X then if tau_free tg 0 X then
      Some {| nb_name := {| binder_name := nAnon; binder_relevance := Relevant |}; nb_sort := sProp; nb_type := X |}
      else None else None
  | None => None
  end.

Definition born_cty (k : mvp_key) (fd : list term) (q i : nat) : option nested_binder :=
  if i <? q then born_cfy fd i else born_bcty (mvp_bcaps Tf k) q i.

(** Run 180 (key 31 of [typing]): the closed delta lookup of the target
    environment (simple bodies free of the target only, instantiated), the
    context arm reading the target at the parameters of the context
    ([born_ar]), the type comparison by closed development ([mvp_dteq])
    and the final comparison up to the model-ignored syntax or an
    instance change of an inductive with checked parameters ([born_fin]). *)
Fixpoint born_simpleb (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => if born_simpleb A then born_simpleb B else false
  | tLambda _ _ _ A B b => if born_simpleb A then if born_simpleb B then born_simpleb b else false else false
  | tLetIn _ _ b B u T => if born_simpleb b then if born_simpleb B then if born_simpleb u then born_simpleb T
                          else false else false else false
  | tApp _ _ _ A B f x => if born_simpleb A then if born_simpleb B then if born_simpleb f then born_simpleb x
                          else false else false else false
  | tInd _ _ l => forallb born_simpleb l
  | tConstruct _ _ _ l => forallb born_simpleb l
  | tUp _ _ a => born_simpleb a
  | tUpA _ _ a => born_simpleb a
  | tRel _ | tSort _ | tConst _ _ => true
  | _ => false
  end.

Definition born_dl (c : kername) (u : Instance.t) : option term :=
  match lookup_global (declarations Σt) c with
  | Some (ConstantDecl cb) =>
    match cb.(cst_body) with
    | Some b => if born_simpleb (subst_instance u b) then
                if tau_free tg 0 (subst_instance u b) then Some (subst_instance u b) else None else None
    | None => None
    end
  | _ => None
  end.

Definition born_ar (D : list term) (ind : inductive) (u : Instance.t) (args : list term) (s : sort) : bool :=
  if ind.(inductive_mind) == tg then
  if u == (abstract_instance mt.(ind_universes) : Instance.t) then
  if firstn mt.(ind_npars) args == container_args mt.(ind_npars) #|D| then
  match nth_error mt.(ind_bodies) ind.(inductive_ind) with
  | Some b => if Sort.is_propositional b.(ind_sort) then false else BornBz.mo_sk born_memo b.(ind_sort) s
  | None => false
  end else false else false else false.

Abbreviation born_memo4 := (born_memogw (BornBz.mvp_dteq born_dl 4) born_ar (fun _ _ _ => None)).

Definition born_fin (xk : list term -> term -> term -> term -> bool) (D : list term) (a b : term) : bool :=
  if BornBz.mvp_bzeq D a b then true else
  if BornBz.mvp_dnorm a == BornBz.mvp_dnorm b then true else
  let aeq := fun l l' => map BornBz.mvp_dnorm l == map BornBz.mvp_dnorm l' in
  let xok := BornBz.mvp_memn born_memo4 xk 2 D in
  let ue := Some (global_levels Σt.(universes)) in
  let rest := filter (fun kd => negb (kd.1 == tg)) (declarations Σt) in
  if born_icmpw false aeq xok ue rest a b then born_icmpw false aeq xok ue rest b a else false.

(** Run 204 (C2b, ctors 14/15 of the convSpec0 copies): [born_fin]
    (frozen, tried first), then the instance comparison whose arguments
    are compared by [born_fin] (a nested inductive argument with another
    instance) and whose universe instances may differ when the variance
    check holds ([vsel := true], [born_varb]). *)
Definition born_fin2 (xk : list term -> term -> term -> term -> bool) (D : list term) (a b : term) : bool :=
  if born_fin xk D a b then true else
  let aeq := fun l l' => forallb2 (born_fin xk D) l l' in
  let xok := BornBz.mvp_memn born_memo4 xk 2 D in
  let ue := Some (global_levels Σt.(universes)) in
  let rest := filter (fun kd => negb (kd.1 == tg)) (declarations Σt) in
  if born_icmpw true aeq xok ue rest a b then born_icmpw true aeq xok ue rest b a else false.

Lemma born_lookup_in (l : global_declarations) c d : lookup_global l c = Some d -> In (c, d) l.
Proof.
  induction l as [|[c' d'] l IH]; cbn; [intros h; discriminate h|].
  destruct (eqb_spec c c') as [<-|_]; [intros h; injection h as <-; left; reflexivity|].
  intros h; right; exact (IH h).
Qed.

Lemma born_dl_sound c u b γ : born_dl c u = Some b -> interp g' w γ (tConst c u) ≡ interp g' w γ b.
Proof.
  rw /born_dl. destruct (lookup_global (declarations Σt) c) as [[cb|]|] eqn:hl; try (intros h; discriminate h).
  destruct (cst_body cb) as [b0|] eqn:hb; [|intros h; discriminate h].
  destruct (born_simpleb _); [|intros h; discriminate h].
  destruct (tau_free tg 0 (subst_instance u b0)) eqn:hf; [|intros h; discriminate h].
  intros h; injection h as <-.
  destruct (rm_body _ _ modeled c cb b0 u w γ (born_lookup_in _ _ _ hl) hb) as [e].
  refine (trans e _). exact (sym (interp_genv g' gt w 0 _ γ _ hf (tau_target_genv_at_agree gt tg mt caps))).
Qed.

(** Run 182 (T1): the conversion oracle of the per-key copy certificates,
    the key oracle [nokf] with the closed type comparison of run 180
    ([mvp_dteq born_dl 4]) as a lazy fallback; it closes the fixed fields
    whose specification ([aname]) is reached from the translated field
    ([binder_annot (up name)]) by closed development. *)
Definition born_nokx (k : mvp_key) (D : list term) (t t' : term) : bool :=
  if nokf k D t t' then true else BornBz.mvp_dteq born_dl 4 t t'.

Lemma born_nokx_sound k D γ t t' :
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' w junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt w mt Bs i) ->
  born_nokx k D t t' = true -> interp g' w γ t ≡ interp g' w γ t'.
Proof.
  intros hD hp. rw /born_nokx. destruct (nokf k D t t') eqn:hn.
  - intros _. exact (hk_nok k D γ t t' hD hp hn).
  - exact (BornBz.mvp_dteq_sound g' w junk born_dl born_dl_sound 4 t t' γ).
Qed.

Lemma born_ar_sound (ut_length : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)|)
  D γ ind u args s : (forall i, γ (#|D| + i) ≡ penv gt w mt Bs i) -> born_ar D ind u args s = true ->
  interp g' w γ (tInd ind u args) ∈ interp_sort w s.
Proof.
  intros hpe. rw /born_ar.
  destruct (eqb_spec ind.(inductive_mind) tg) as [et|_]; [|intros h; discriminate h].
  destruct (eqb_spec u (abstract_instance mt.(ind_universes))) as [->|_]; [|intros h; discriminate h].
  destruct (eqb_spec (firstn mt.(ind_npars) args) (container_args mt.(ind_npars) #|D|)) as [ea|_];
    [|intros h; discriminate h].
  destruct (nth_error mt.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:eb; [|intros h; discriminate h].
  destruct (Sort.is_propositional body.(ind_sort)) eqn:ep; [intros h; discriminate h|]. intros hsk.
  destruct ind as [mind j]. cbn in et, eb, ea. subst mind.
  rw -(firstn_skipn mt.(ind_npars) args) ea.
  have e1 := tau_rec_interp gt hgt tg mt caps nopi (ibs_count _ _ sht) (ibs_parameters _ _ sht) [] v ut_length Bs Bsl
    #|D| γ j (skipn mt.(ind_npars) args) hpe.
  have sm := TauSource.tau_img_small Σt gt modeled tg mt xpredT sht dt φ [] instt v valid caps nopi wfr heq0
    Bs (map (interp g' w γ) (skipn mt.(ind_npars) args)) j body Bsl eq_refl eb fit.
  refine (born_memo_sk Σt hup φ v valid _ _ _ _ _ _ hsk _).
  refine (transpS (fun S => S ∈ _) (sym e1) _).
  move: sm. rw /interp_sort /lvl. destruct (Sort.to_csort _ body.(ind_sort)) eqn:ec; [| |exact (fun h => h)].
  all: destruct body.(ind_sort); cbn in ep, ec; try discriminate ep; discriminate ec.
Qed.

(** The invariant of the run 180 development: the closed entries of the
    context are inhabited and the values beyond it are the parameters. *)
Definition born_M (D : list term) (γ : nat -> ZFSet) : SProp :=
  BornBz.bz_mem g' w junk D γ ∧ (forall i, γ (#|D| + i) ≡ penv gt w mt Bs i).

Lemma born_M_cons D γ A a : born_M D γ -> a ∈ interp g' w γ A -> born_M (A :: D) (scons a γ).
Proof. intros [m h] ha. exact (mkAndS (BornBz.bz_mem_cons g' w junk D γ A a m ha) (fun i => h i)). Qed.

Lemma born_M_fill D γ a : born_M D γ -> born_M (tRel 0 :: D) (scons a γ).
Proof. intros [m h]. exact (mkAndS (BornBz.bz_mem_fill g' w junk D γ a m) (fun i => h i)). Qed.

Lemma born_M_look D γ i B : born_M D γ -> nth_error D i = Some B -> mvp_wfu 0 B = true ->
  γ i ∈ interp g' w junk B.
Proof. intros [m _] e wB. exact (m i B e wB). Qed.

Section Memo4.
Hypothesis ut_length : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)|.
Context (xk : list term -> term -> term -> term -> bool)
  (hx : forall D γ X x A, (mvp_is_app X = true -> born_M D γ) ->
     xk D X x A = true -> interp g' w γ x ∈ interp g' w γ A).

Lemma born_memo4_xkm n D γ X x A : (mvp_is_app X = true -> born_M D γ) ->
  BornBz.mvp_xkm born_memo4 n xk D X x A = true -> interp g' w γ x ∈ interp g' w γ A.
Proof.
  refine (BornBz.mvp_xkm_sound g' w junk born_memo4 born_M born_M_cons born_M_look
    (born_memo_sk Σt hup φ v valid _ _ _)
    (born_memo_teqw v g' junk _ (BornBz.mvp_dteq_sound g' w junk born_dl born_dl_sound 4) _ _)
    (born_memo_deqw v g' _ (BornBz.mvp_dteq_sound g' w junk born_dl born_dl_sound 4) _ _)
    _ (fun D γ ind u args s m e => born_ar_sound ut_length D γ ind u args s (sndS m) e) n xk hx D γ X x A).
  intros ind u args Ts s0 γ0 e. discriminate e.
Qed.

Lemma born_memo4_memn n D γ x A : born_M D γ ->
  BornBz.mvp_memn born_memo4 xk n D x A = true -> interp g' w γ x ∈ interp g' w γ A.
Proof.
  refine (BornBz.mvp_memn_sound g' w junk born_memo4 born_M born_M_cons born_M_look
    (born_memo_sk Σt hup φ v valid _ _ _)
    (born_memo_teqw v g' junk _ (BornBz.mvp_dteq_sound g' w junk born_dl born_dl_sound 4) _ _)
    (born_memo_deqw v g' _ (BornBz.mvp_dteq_sound g' w junk born_dl born_dl_sound 4) _ _)
    _ (fun D γ ind u args s m e => born_ar_sound ut_length D γ ind u args s (sndS m) e) xk hx n D γ x A).
  intros ind u args Ts s0 γ0 e. discriminate e.
Qed.

Lemma born_rest_lookup (l : global_declarations) c d :
  lookup_global (filter (fun kd => negb (kd.1 == tg)) l) c = Some d -> (c == tg) = false.
Proof.
  induction l as [|[c' d'] l IH]; cbn; [intros h; discriminate h|].
  destruct (eqb_spec c' tg) as [->|ne]; cbn; [exact IH|].
  destruct (eqb_spec c c') as [->|_]; [|exact IH].
  intros _. destruct (eqb_spec c' tg); [contradiction|reflexivity].
Qed.

Lemma born_map_dnorm γ l : map (interp g' w γ) (map BornBz.mvp_dnorm l) ≡ map (interp g' w γ) l.
Proof.
  induction l as [|a l IH]; cbn; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (BornBz.interp_dnorm g' w a γ) IH).
Qed.

Lemma born_fin_sound D γ a b : born_M D γ -> born_fin xk D a b = true -> interp g' w γ a ≡ interp g' w γ b.
Proof.
  intros m. rw /born_fin.
  destruct (BornBz.mvp_bzeq D a b) eqn:e0.
  { intros _. eapply BornBz.mvp_bzeq_sound. exact e0. }
  destruct (eqb_spec (BornBz.mvp_dnorm a) (BornBz.mvp_dnorm b)) as [ed|_].
  { intros _. refine (trans (sym (BornBz.interp_dnorm g' w a γ)) _). rw ed. exact (BornBz.interp_dnorm g' w b γ). }
  cbv zeta.
  destruct (born_icmpw false _ _ _ _ a b) eqn:h1; [|intros h; discriminate h]. intros h2.
  assert (hue : mvp_ue_ok (Some (global_levels Σt.(universes))) (global_levels Σt.(universes))).
  { cbn. intros x hx0. exact hx0. }
  assert (hrest : forall kd, In kd (filter (fun kd => negb (kd.1 == tg)) (declarations Σt)) -> In kd (declarations Σt)).
  { intros kd hk. apply filter_In in hk. exact (proj1 hk). }
  assert (hgi : forall Ii u w0 l, isSome (lookup_global (filter (fun kd => negb (kd.1 == tg)) (declarations Σt))
      Ii.(inductive_mind)) -> g'.(g_ind) Ii u w0 l ≡ gt.(g_ind) Ii u w0 l).
  { intros Ii u w0 l hs.
    destruct (lookup_global _ Ii.(inductive_mind)) as [d|] eqn:hl; [|discriminate hs].
    unfold g', tau_target_genv_at. cbn [g_ind]. rw (born_rest_lookup _ _ _ hl). reflexivity. }
  assert (haeq : forall l l', (map BornBz.mvp_dnorm l == map BornBz.mvp_dnorm l') = true ->
    map (interp g' w γ) l ≡ map (interp g' w γ) l').
  { intros l l' e. apply eqb_eq in e. refine (trans (sym (born_map_dnorm γ l)) _). rw e. exact (born_map_dnorm γ l'). }
  assert (hxs : forall a0 A0, BornBz.mvp_memn born_memo4 xk 2 D a0 A0 = true -> interp g' w γ a0 ∈ interp g' w γ A0).
  { intros a0 A0 h. exact (born_memo4_memn 2 D γ a0 A0 m h). }
  apply ZFext; intros X hX.
  - exact (born_icmpw_mem Σt hup gt modeled φ v valid _ hue _ hrest g' hgi γ false _ haeq _ hxs a b X h1 hX).
  - exact (born_icmpw_mem Σt hup gt modeled φ v valid _ hue _ hrest g' hgi γ false _ haeq _ hxs b a X h2 hX).
Qed.
Lemma born_fin2_sound D γ a b : born_M D γ -> born_fin2 xk D a b = true -> interp g' w γ a ≡ interp g' w γ b.
Proof.
  intros m. rw /born_fin2.
  destruct (born_fin xk D a b) eqn:e0.
  { intros _. exact (born_fin_sound D γ a b m e0). }
  cbv zeta.
  destruct (born_icmpw true _ _ _ _ a b) eqn:h1; [|intros h; discriminate h]. intros h2.
  assert (hue : mvp_ue_ok (Some (global_levels Σt.(universes))) (global_levels Σt.(universes))).
  { cbn. intros x hx0. exact hx0. }
  assert (hrest : forall kd, In kd (filter (fun kd => negb (kd.1 == tg)) (declarations Σt)) -> In kd (declarations Σt)).
  { intros kd hk. apply filter_In in hk. exact (proj1 hk). }
  assert (hgi : forall Ii u w0 l, isSome (lookup_global (filter (fun kd => negb (kd.1 == tg)) (declarations Σt))
      Ii.(inductive_mind)) -> g'.(g_ind) Ii u w0 l ≡ gt.(g_ind) Ii u w0 l).
  { intros Ii u w0 l hs.
    destruct (lookup_global _ Ii.(inductive_mind)) as [d|] eqn:hl; [|discriminate hs].
    unfold g', tau_target_genv_at. cbn [g_ind]. rw (born_rest_lookup _ _ _ hl). reflexivity. }
  assert (haeq : forall l l', forallb2 (born_fin xk D) l l' = true ->
    map (interp g' w γ) l ≡ map (interp g' w γ) l').
  { intros l. induction l as [|a0 l IH]; intros [|a1 l']; cbn; try discriminate; [reflexivity|].
    destruct (born_fin xk D a0 a1) eqn:ha; [|discriminate]. cbn. intros hl.
    exact (fequal2 (fun x y => x :: y) (born_fin_sound D γ a0 a1 m ha) (IH l' hl)). }
  assert (hxs : forall a0 A0, BornBz.mvp_memn born_memo4 xk 2 D a0 A0 = true -> interp g' w γ a0 ∈ interp g' w γ A0).
  { intros a0 A0 h. exact (born_memo4_memn 2 D γ a0 A0 m h). }
  apply ZFext; intros X hX.
  - exact (born_icmpw_mem Σt hup gt modeled φ v valid _ hue _ hrest g' hgi γ true _ haeq _ hxs a b X h1 hX).
  - exact (born_icmpw_mem Σt hup gt modeled φ v valid _ hue _ hrest g' hgi γ true _ haeq _ hxs b a X h2 hX).
Qed.
End Memo4.

(** Run 139 (T3, [hk_rd]): the decidable reading of the soundness of
    the reduct, the disjunction of [tau_spec_beta] at [tt := rdf k q tc]
    with the oracles of the key ([xokf], [nokf]); [born_hk_rd_alt]. *)
Definition born_rdalt_r159 (k : mvp_key) (fd : list term) (q : nat) (tc : term) : bool :=
  let D := fd ++ List.rev (map nb_type (mvp_bcaps Tf k)) in
  let ts := tau_spec k.1.2 k.2 q tc in
  let tt := rdf k q tc in
  (tt == ts) || (mvp_beta_okb (mvp_wfu 0) (xokf k D ts) D ts && (Some tt == mvp_beta tg ts)) ||
  nokf k D ts tt || (tt == NestedMvpIContainer.mvp_strip_up ts) ||
  mvp_betahdc (xokf k) D ts tt || mvp_betahd2c (xokf k) D ts tt.

(** Run 160 (C2a): the arity lift at the head of the field dropped
    before the β-step ([mvp_betahduc]), as a lazy last disjunct. *)
Definition born_rdalt (k : mvp_key) (fd : list term) (q : nat) (tc : term) : bool :=
  if born_rdalt_r159 k fd q tc then true
  else if mvp_betahduc (xokf k) (fd ++ List.rev (map nb_type (mvp_bcaps Tf k))) (tau_spec k.1.2 k.2 q tc) (rdf k q tc)
  then true
  (* run 163: β/ζ development under binders on both sides ([BornBz.mvp_bzcmp], key 16) *)
  else if BornBz.mvp_bzcmp (xokf k) (fd ++ List.rev (map nb_type (mvp_bcaps Tf k))) (tau_spec k.1.2 k.2 q tc) (rdf k q tc)
  then true
  (* run 177: the development under [tUpA] guarded by two sound membership rounds ([born_memo]) *)
  else if BornBz.mvp_bzcmpg true (BornBz.mvp_xkm born_memo 2 (xokf k))
         (fd ++ List.rev (map nb_type (mvp_bcaps Tf k))) (tau_spec k.1.2 k.2 q tc) (rdf k q tc)
  then true
  (* run 180: four rounds with the closed delta lookup, the context arm on the
     target and the final comparison up to the model-ignored syntax ([born_fin], key 31) *)
  else BornBz.mvp_bzcmpw (born_fin (xokf k)) born_dl 4 true (BornBz.mvp_xkm born_memo4 2 (xokf k))
         (fd ++ List.rev (map nb_type (mvp_bcaps Tf k))) (tau_spec k.1.2 k.2 q tc) (rdf k q tc).

Lemma born_rdalt_of_r159 k fd q tc : born_rdalt_r159 k fd q tc = true -> born_rdalt k fd q tc = true.
Proof. rw /born_rdalt. by move=> ->. Qed.

(** Run 139: the key oracle reads the field only where [rdok] holds
    ([fun _ _ _ _ => true] is the run 138 oracle, [born_rdalt] the
    decidable one); [hk_rd] is assumed only there. *)
Context (rdok : mvp_key -> list term -> nat -> term -> bool).

(** Run 172 (decision (a), [bky:tfmiss] of convSpec0 keys 15/19): two
    capture types are identified when they are equal (the old reading) or,
    both closed and free of the target, when the conversion oracle [nokf]
    relates them (δ-folded capture types such as [mfixpoint X term]
    against [list (def term)]); sound by [hk_nok] ([born_capeqb_den]). *)
Definition born_capeqb_r203 (k : mvp_key) (b b' : nested_binder) : bool :=
  if b.(nb_type) == b'.(nb_type) then true
  else if mvp_wfu 0 b.(nb_type) && mvp_wfu 0 b'.(nb_type) && tau_free tg 0 b.(nb_type) && tau_free tg 0 b'.(nb_type)
  then nokf k [] b'.(nb_type) b.(nb_type) else false.

(** Run 204 (C2b, ctors 14/15 of the convSpec0 copies): the run 172
    identification ([born_capeqb_r203], frozen), then, both types closed
    and free of the target, the δβ-developed comparison of the born route
    ([mvp_bzcmpw] at [born_fin2]): the δ-folded [mfixpoint X term] whose
    development differs from [list (def X term)] by the universe
    instances of [list] and [def]; sound by [born_fin2_sound]. *)
Definition born_capeqb (k : mvp_key) (b b' : nested_binder) : bool :=
  if born_capeqb_r203 k b b' then true
  else if mvp_wfu 0 b.(nb_type) && mvp_wfu 0 b'.(nb_type) && tau_free tg 0 b.(nb_type) && tau_free tg 0 b'.(nb_type)
  then BornBz.mvp_bzcmpw (born_fin2 (xokf k)) born_dl 4 true (BornBz.mvp_xkm born_memo4 2 (xokf k)) [] b'.(nb_type) b.(nb_type)
  else false.

Definition born_bky0 (k : mvp_key) (fd : list term) (q : nat) (tc : term) : option (mvp_key * nat * list term) :=
  let kc := mvp_bcaps Tf k in
  if rdok k fd q tc then
  match rdf k q tc with
  | tInd ind u args =>
    match mvp_bixn_key_b Σ tg (q + #|kc|) (born_cty k fd q) (tInd ind u args) with
    | Some (ind', k', cs, bs, []) =>
      match mvp_bcontainer Σ ind' with
      | Some (c, _) =>
        let itx := mvp_bix_idx cs [] c args in
        if existsb (fun p => if p.1 == k' then forallb2 (born_capeqb k) p.2 bs else false) Tf then
        if k'.1.1 == ind'.(inductive_mind) then
        if forallb (tau_free tg (q + #|kc| + mt.(ind_npars))) (skipn c.(ind_npars) args) then
          Some (k', ind'.(inductive_ind), itx)
        else None else None else None
      | None => None
      end
    | _ => None
    end
  | _ => None
  end
  else None.

(** Run 140 (T3, keys 39/40 of typing's top): the self branch of the key
    oracle, [BornSelf.born_sselfb] (ModelNestedBornSelf.v), after [rdf]. *)
Definition born_bself (k : mvp_key) (fd : list term) (q : nat) (tc : term) : option (mvp_key * nat * list term) :=
  if rdok k fd q tc then
  match rdf k q tc with
  | tInd ind u args =>
    match BornSelf.born_sselfb tg mt Tf xokf k fd q ind u args with
    | Some (b, itx) => Some (k, b, itx)
    | None => None
    end
  | _ => None
  end
  else None.

(** Run 163 (keys 9/10): the table reading when arguments move. *)
Definition born_bkym (k : mvp_key) (fd : list term) (q : nat) (tc : term) : option (mvp_key * nat * list term) :=
  if rdok k fd q tc then BornDenMv.born_bky0m tg mt Σ Tf xokf k fd q (born_cty k fd q) (rdf k q tc) else None.

(** The key oracle: the table reading [born_bky0], else (run 163) the
    moved-argument reading [born_bkym], else the self branch. *)
Definition born_bky (k : mvp_key) (fd : list term) (q : nat) (tc : term) : option (mvp_key * nat * list term) :=
  match born_bky0 k fd q tc with
  | Some r => Some r
  | None =>
    match born_bkym k fd q tc with
    | Some r => Some r
    | None => born_bself k fd q tc
    end
  end.

Lemma born_bky_rdok k fd q tc r : born_bky k fd q tc = Some r -> rdok k fd q tc = true.
Proof.
  intros h. destruct (rdok k fd q tc) eqn:e; [reflexivity|].
  move: h. rw /born_bky /born_bky0 /born_bkym /born_bself e. discriminate.
Qed.

(** Run 163: the field environment of a copy at depth [q] reads the
    parameters after the captures and fits the capture types. *)
Lemma born_cty_env k cmdk Ks cs_k (fd : list term) q R Ec Et
  (ut_length : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)|)
  (key_length : #|k.2| = cmdk.(ind_npars))
  (cs_length : #|cs_k| = #|mvp_bcaps Tf k|)
  (cs_fit : forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p cs_k ∅ ∈ interp gt w junk B)
  (rel : tau_ienv_rel gt mt cmdk v k.1.2 [] #|mvp_bcaps Tf k| Ks Bs cs_k q R Ec Et)
  (hfd : tau_fd_inv gt tg mt caps v [] fd Ec) :
  (forall i, tau_mix q Ec Et (q + #|mvp_bcaps Tf k| + i) ≡ penv gt w mt Bs i) ∧
  (forall i b p, born_cty k fd q i = Some b -> tau_mix q Ec Et i ∈ interp gt w junk (lift0 p b.(nb_type))).
Proof.
  set (kc := mvp_bcaps Tf k) in *. set (E := tau_mix q Ec Et).
  assert (ht : forall i, Et (q + i) ≡ tau_cap_env gt mt v [] #|kc| Bs cs_k i).
  { intros i. destruct rel as [_ [_ h]]. exact (h i). }
  assert (hγ : forall i, E (q + #|kc| + i) ≡ penv gt w mt Bs i).
  { intros i. unfold E, tau_mix. destruct (Nat.ltb_spec (q + #|kc| + i) q); [lia|].
    exact (tau_ienv_shift gt tg mt sht cmdk xpredT v k.1.2 [] ut_length #|kc| k.2 (map nb_type kc) Ks Bs cs_k
      key_length (length_map _ _) cs_length Bsl q R Ec Et rel i). }
  assert (hcty : forall i b p, born_cty k fd q i = Some b -> E i ∈ interp gt w junk (lift0 p b.(nb_type))).
  { intros i b p. rw /born_cty /born_bcty -/kc. destruct (Nat.ltb_spec i q) as [lt|].
    { rw /born_cfy. destruct (nth_error fd i) as [X|] eqn:hX; [|discriminate].
      destruct (mvp_wfu 0 X) eqn:hw; [|discriminate]. destruct (tau_free tg 0 X) eqn:hfX; [|discriminate].
      intros e; injection e as <-. cbn [nb_type]. rw lift_closed; [exact (mvp_wfu_closed _ _ hw)|].
      have h0 := hfd i X hX hw. have h := transpS (fun x => Ec i ∈ x) (tau_free_interp gt tg mt caps [] v 0 X junk hfX) h0.
      assert (e1 : Ec i ≡ E i).
      { unfold E, tau_mix. destruct (Nat.ltb_spec i q); [reflexivity|lia]. }
      exact (transpS (fun x => x ∈ _) e1 h). }
    destruct (Nat.leb_spec #|kc| (i - q)); [discriminate|].
    destruct (nth_error kc (#|kc| - 1 - (i - q))) as [b1|] eqn:hn; [|discriminate].
    destruct (closedn 0 (nb_type b1)) eqn:hcl; [|discriminate]. intros e; injection e as <-. cbn [nb_type].
    rw /mvp_lower subst_closedn // lift_closed //.
    assert (e1 : E i ≡ nth (#|cs_k| - S (i - q)) cs_k ∅).
    { unfold E, tau_mix. destruct (Nat.ltb_spec i q); [lia|].
      replace (Et i) with (Et (q + (i - q))) by (f_equal; lia). refine (trans (ht (i - q)) _). unfold tau_cap_env.
      destruct (Nat.ltb_spec (i - q) #|kc|); [|lia]. rw rev_nth; [lia|]. reflexivity. }
    refine (transpS (fun x => x ∈ interp gt w junk (nb_type b1)) (sym e1) _).
    apply cs_fit. rw nth_error_map. replace (#|cs_k| - S (i - q)) with (#|kc| - 1 - (i - q)) by lia.
    by rw hn. }
  split; [exact hγ|exact hcty].
Qed.

(** Run 172: identified capture types have the same denotation. *)
Lemma born_capeqb_r203_den k b b' : born_capeqb_r203 k b b' = true ->
  interp gt w junk b.(nb_type) ≡ interp gt w junk b'.(nb_type).
Proof.
  rw /born_capeqb_r203. destruct (eqb_spec (nb_type b) (nb_type b')) as [e|_].
  { move=> _. rw e. reflexivity. }
  destruct (mvp_wfu 0 (nb_type b)) eqn:w1; [|discriminate].
  destruct (mvp_wfu 0 (nb_type b')) eqn:w2; [|discriminate].
  destruct (tau_free tg 0 (nb_type b)) eqn:f1; [|discriminate].
  destruct (tau_free tg 0 (nb_type b')) eqn:f2; [|discriminate].
  intros h.
  assert (e : interp g' w (penv gt w mt Bs) (nb_type b') ≡ interp g' w (penv gt w mt Bs) (nb_type b)).
  { apply (hk_nok k []); [| |exact h].
    - intros i B hB. destruct i; discriminate hB.
    - intros i. reflexivity. }
  have c1 := interp_closed g' w 0 (nb_type b) junk (penv gt w mt Bs) _ (mvp_wfu_wfm 0 _ w1) (fun n hn => match Nat.nlt_0_r n hn with end).
  have c2 := interp_closed g' w 0 (nb_type b') junk (penv gt w mt Bs) _ (mvp_wfu_wfm 0 _ w2) (fun n hn => match Nat.nlt_0_r n hn with end).
  refine (trans (sym (tau_free_interp gt tg mt caps [] v 0 _ junk f1)) _).
  refine (trans c1 (trans (sym e) (trans (sym c2) _))).
  exact (tau_free_interp gt tg mt caps [] v 0 _ junk f2).
Qed.

Lemma born_capeqb_den (ut_length : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)|) k b b' :
  born_capeqb k b b' = true ->
  interp gt w junk b.(nb_type) ≡ interp gt w junk b'.(nb_type).
Proof.
  rw /born_capeqb. destruct (born_capeqb_r203 k b b') eqn:e0.
  { intros _. exact (born_capeqb_r203_den k b b' e0). }
  destruct (mvp_wfu 0 (nb_type b)) eqn:w1; [|discriminate].
  destruct (mvp_wfu 0 (nb_type b')) eqn:w2; [|discriminate].
  destruct (tau_free tg 0 (nb_type b)) eqn:f1; [|discriminate].
  destruct (tau_free tg 0 (nb_type b')) eqn:f2; [|discriminate].
  cbn. intros h.
  assert (hxk : forall D0 γ0 X x A, (mvp_is_app X = true -> born_M D0 γ0) ->
    xokf k D0 X x A = true -> interp g' w γ0 x ∈ interp g' w γ0 A).
  { intros D0 γ0 X x A hm hx. exact (hk_xok k D0 X γ0 x A (fun ha => fstS (hm ha)) hx). }
  assert (m0 : born_M [] (penv gt w mt Bs)).
  { split; [|intros i; reflexivity]. intros i B e. destruct i; discriminate e. }
  assert (e : interp g' w (penv gt w mt Bs) (nb_type b') ≡ interp g' w (penv gt w mt Bs) (nb_type b)).
  { refine (BornBz.mvp_bzcmpw_sound g' w born_M born_M_cons born_M_fill _
      (born_memo4_xkm ut_length _ hxk 2) born_dl born_dl_sound _ 4 true _ _ _ _ m0 _ h).
    intros a0 b0 e1. exact (born_fin2_sound ut_length _ hxk _ _ a0 b0 m0 e1). }
  have c1 := interp_closed g' w 0 (nb_type b) junk (penv gt w mt Bs) _ (mvp_wfu_wfm 0 _ w1) (fun n hn => match Nat.nlt_0_r n hn with end).
  have c2 := interp_closed g' w 0 (nb_type b') junk (penv gt w mt Bs) _ (mvp_wfu_wfm 0 _ w2) (fun n hn => match Nat.nlt_0_r n hn with end).
  refine (trans (sym (tau_free_interp gt tg mt caps [] v 0 _ junk f1)) _).
  refine (trans c1 (trans (sym e) (trans (sym c2) _))).
  exact (tau_free_interp gt tg mt caps [] v 0 _ junk f2).
Qed.

(** The capture types of two binder lists identified pointwise. *)
Lemma born_capeqb_len k bs1 bs : forallb2 (born_capeqb k) bs1 bs = true -> #|bs1| = #|bs|.
Proof.
  revert bs. induction bs1 as [|b1 bs1 IH]; intros [|b bs]; cbn; try discriminate; [reflexivity|].
  move=> /andP [_ hl]. rw (IH bs hl). reflexivity.
Qed.

Lemma born_capeqb_fit (ut_length : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)|) k bs1 bs (cs : list ZFSet) : forallb2 (born_capeqb k) bs1 bs = true ->
  (forall p B, nth_error (map nb_type bs) p = Some B -> nth p cs ∅ ∈ interp gt w junk B) ->
  forall p B, nth_error (map nb_type bs1) p = Some B -> nth p cs ∅ ∈ interp gt w junk B.
Proof.
  revert bs cs. induction bs1 as [|b1 bs1 IH]; intros [|b bs] cs; cbn; try discriminate.
  { intros _ _ p B hp. destruct p; discriminate. }
  intros h hf p. apply andb_prop in h as [hb hl]. destruct p as [|p]; intros B hp.
  - injection hp as <-. have h0 := hf 0 (nb_type b) eq_refl. cbn in h0.
    exact (transpS (fun x => _ ∈ x) (sym (born_capeqb_den ut_length k b1 b hb)) h0).
  - have hcs : forall q, nth (S q) cs ∅ = nth q (List.tl cs) ∅.
    { intros q. destruct cs; [destruct q; reflexivity|reflexivity]. }
    rw hcs. apply (IH bs (List.tl cs) hl); [|exact hp]. intros q B' hq. rw -hcs. exact (hf (S q) B' hq).
Qed.

(** Run 138 (L6, [hk_den]): the key read off a container-fixed field
    denotes the original block of that key at the expected target
    indices, the capture values fitting its capture types. *)
Lemma born_bky0_den k cmdk Ks cs_k (fd : list term) q R Ec Et tc k' b' itx
  (cu : closedu_instance 0 k.1.2)
  (ut_length : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)|)
  (key_length : #|k.2| = cmdk.(ind_npars))
  (cs_length : #|cs_k| = #|mvp_bcaps Tf k|)
  (cs_fit : forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p cs_k ∅ ∈ interp gt w junk B)
  (Ks_key : forall i, i < cmdk.(ind_npars) -> penv gt (subst_instance_valuation k.1.2 v) cmdk Ks i ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs_k) (nth i (List.rev k.2) (tRel 0)))
  (rel : tau_ienv_rel gt mt cmdk v k.1.2 [] #|mvp_bcaps Tf k| Ks Bs cs_k q R Ec Et)
  (free : tau_free tg (q + cmdk.(ind_npars)) tc = true)
  (hb : born_bky0 k fd q tc = Some (k', b', itx))
  (hrd : interp g' w (tau_mix q Ec Et) (tau_spec k.1.2 k.2 q tc) ≡ interp g' w (tau_mix q Ec Et) (rdf k q tc))
  (hfd : tau_fd_inv gt tg mt caps v [] fd Ec)
  (hnoR : forall g0 a, In a itx -> interp g0 w (tau_mix q Ec Et) a ≡ interp g0 w Et a) :
  exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
   ((#|cs'| ≡ #|mvp_bcaps Tf k'|) ∧
    (forall p B, nth_error (map nb_type (mvp_bcaps Tf k')) p = Some B -> nth p cs' ∅ ∈ interp gt w junk B)) ∧
   (map (interp gt w Et) itx ≡ cs' ++ Is' ∧
    interp gt (subst_instance_valuation k.1.2 v) Ec tc ≡
    iblock_original gt k'.1.1 b' k'.1.2 v
      (map (interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k'| Bs cs')) k'.2) Is'))).
Proof.
  pose proof (tau_ifixed_corr gt hgt tg mt caps sht cmdk xpredT v k.1.2 [] cu ut_length #|mvp_bcaps Tf k| k.2
    (map nb_type (mvp_bcaps Tf k)) Ks Bs cs_k key_length (length_map _ _) cs_length Bsl Ks_key q R Ec Et tc rel free) as hfx.
  move: hb. rw /born_bky0.
  set (kc := mvp_bcaps Tf k) in *.
  destruct (rdok k fd q tc); [|discriminate].
  destruct (rdf k q tc) eqn:hsp; try discriminate.
  match type of hsp with _ = tInd ?i ?x ?y => rename i into ind; rename x into u; rename y into args end.
  destruct (mvp_bixn_key_b Σ tg (q + #|kc|) (born_cty k fd q) (tInd ind u args)) as [[[[[ind' k0] cs] bs] mvs]|] eqn:hbk;
    [|discriminate].
  destruct mvs; [|discriminate].
  destruct (mvp_bcontainer Σ ind') as [[c b0]|] eqn:hbc; [|discriminate].
  destruct (existsb _ Tf) eqn:hin; [|discriminate].
  destruct (eqb_spec k0.1.1 ind'.(inductive_mind)) as [ek|]; [|discriminate].
  destruct (forallb (tau_free tg _) _) eqn:hfr; [|discriminate].
  intros e; injection e as <- <- <-.
  apply existsb_exists in hin as [[k1 bs1] [hin1 h2]]. cbn in h2.
  destruct (eqb_spec k1 k0) as [->|]; [|discriminate]. rename h2 into e2.
  have hin' : In k0 (mvp_bkeys Tf) := in_map fst _ _ hin1.
  have ebc : mvp_bcaps Tf k0 = bs1 := mvp_bcaps_nodup Tf k0 bs1 hnd hin1.
  set (E := tau_mix q Ec Et).
  destruct (born_cty_env k cmdk Ks cs_k fd q R Ec Et ut_length key_length cs_length cs_fit rel hfd) as [hγ hcty].
  destruct (born_tau_bixn_den (q + #|kc|) (born_cty k fd q) E hγ hcty ind u args ind' k0 cs bs c b0 hbk hbc hin')
    as [hl [hfit [heq]]].
  exists (map E (List.rev cs)). exists (map (interp g' w E) (skipn c.(ind_npars) args)).
  have elen := born_capeqb_len k bs1 bs e2.
  rw ebc elen ek. split; [split|split].
  - rw hl. reflexivity.
  - apply (born_capeqb_fit ut_length k bs1 bs _ e2). intros p B hp. destruct (hfit p B hp) as [h]. exact h.
  - assert (e1 : map (interp gt w Et) (mvp_bix_idx cs [] c args) ≡ map (interp gt w E) (mvp_bix_idx cs [] c args)).
    { apply map_eqS. apply In_All. intros a ha. constructor. apply sym, (hnoR gt a ha). }
    refine (trans e1 _). rw /mvp_bix_idx /= map_app map_map. cbn [interp]. apply fequal.
    apply map_eqS. apply forallb_All in hfr. eapply All_impl; [exact hfr|]. intros a ha. constructor.
    exact (sym (tau_free_interp gt tg mt caps [] v _ a E ha)).
  - refine (trans hfx (trans hrd _)). exact heq.
Qed.


(** The key oracle is sound (table reading or self branch). *)
Lemma born_bky_den k cmdk Ks cs_k (fd : list term) q R Ec Et tc k' b' itx
  (cu : closedu_instance 0 k.1.2)
  (ut_length : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)|)
  (key_length : #|k.2| = cmdk.(ind_npars))
  (cs_length : #|cs_k| = #|mvp_bcaps Tf k|)
  (cs_fit : forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p cs_k ∅ ∈ interp gt w junk B)
  (Ks_key : forall i, i < cmdk.(ind_npars) -> penv gt (subst_instance_valuation k.1.2 v) cmdk Ks i ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs_k) (nth i (List.rev k.2) (tRel 0)))
  (rel : tau_ienv_rel gt mt cmdk v k.1.2 [] #|mvp_bcaps Tf k| Ks Bs cs_k q R Ec Et)
  (free : tau_free tg (q + cmdk.(ind_npars)) tc = true)
  (hb : born_bky k fd q tc = Some (k', b', itx))
  (hrd : interp g' w (tau_mix q Ec Et) (tau_spec k.1.2 k.2 q tc) ≡ interp g' w (tau_mix q Ec Et) (rdf k q tc))
  (fl : #|fd| = q)
  (hfd : tau_fd_inv gt tg mt caps v [] fd Ec)
  (hnoR : forall g0 a, In a itx -> interp g0 w (tau_mix q Ec Et) a ≡ interp g0 w Et a) :
  exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
   ((#|cs'| ≡ #|mvp_bcaps Tf k'|) ∧
    (forall p B, nth_error (map nb_type (mvp_bcaps Tf k')) p = Some B -> nth p cs' ∅ ∈ interp gt w junk B)) ∧
   (map (interp gt w Et) itx ≡ cs' ++ Is' ∧
    interp gt (subst_instance_valuation k.1.2 v) Ec tc ≡
    iblock_original gt k'.1.1 b' k'.1.2 v
      (map (interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k'| Bs cs')) k'.2) Is'))).
Proof.
  move: hb. rw /born_bky. destruct (born_bky0 k fd q tc) as [r|] eqn:h0.
  - intros [= ->]. exact (born_bky0_den k cmdk Ks cs_k fd q R Ec Et tc k' b' itx cu ut_length key_length cs_length
      cs_fit Ks_key rel free h0 hrd hfd hnoR).
  - destruct (born_bkym k fd q tc) as [r|] eqn:hm.
    { intros [= ->]. move: hm. rw /born_bkym. destruct (rdok k fd q tc); [|discriminate]. intros hm.
      pose proof (tau_ifixed_corr gt hgt tg mt caps sht cmdk xpredT v k.1.2 [] cu ut_length #|mvp_bcaps Tf k| k.2
        (map nb_type (mvp_bcaps Tf k)) Ks Bs cs_k key_length (length_map _ _) cs_length Bsl Ks_key q R Ec Et tc rel free)
        as hfx.
      destruct (born_cty_env k cmdk Ks cs_k fd q R Ec Et ut_length key_length cs_length cs_fit rel hfd) as [hγ hcty].
      assert (hmem : forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k)) = true -> forall i B,
          nth_error (fd ++ List.rev (map nb_type (mvp_bcaps Tf k))) i = Some B -> mvp_wfu 0 B = true ->
          tau_mix q Ec Et i ∈ interp g' w junk B).
      { intros h4. exact (tau_dom_mem gt tg mt caps sht cmdk xpredT v k.1.2 [] ut_length #|mvp_bcaps Tf k| k.2
          (map nb_type (mvp_bcaps Tf k)) Ks Bs cs_k key_length (length_map _ _) cs_length Bsl h4 cs_fit
          fd q R Ec Et rel fl hfd). }
      destruct (BornDenMv.born_bky0m_den Σt gt tg mt caps modeled v Σ md Tf hnp hnd xokf Bs Bsl hk_xok hk_cu
        k fd q (born_cty k fd q) (tau_mix q Ec Et) (rdf k q tc) k' b' itx hγ hcty hmem hm) as [cs' [Is' [hfit [hix heq]]]].
      exists cs'. exists Is'. split; [exact hfit|split].
      - refine (trans _ hix). apply map_eqS. apply In_All. intros a ha. constructor. apply sym, (hnoR gt a ha).
      - exact (trans hfx (trans hrd heq)). }
    rw /born_bself. destruct (rdok k fd q tc); [|discriminate].
    destruct (rdf k q tc) eqn:hsp; try discriminate.
    match type of hsp with _ = tInd ?i ?x ?y => rename i into ind; rename x into u; rename y into args end.
    destruct (BornSelf.born_sselfb tg mt Tf xokf k fd q ind u args) as [[b0 itx0]|] eqn:hs; [|discriminate].
    intros [= <- <- <-]. try rw hsp in hrd.
    exact (BornSelf.born_sself_den gt hgt tg mt caps sht v Tf xokf Bs Bsl hk_xok k cmdk Ks cs_k fd q R Ec Et tc ind u args
      b0 itx0 cu ut_length key_length cs_length cs_fit Ks_key rel free hs hrd fl hfd hnoR).
Qed.


(** The born key family as an abstract key layer [K] of [RankedLink]:
    keys of [Tf] cut out by a boolean, the key oracle [born_bky_k]
    read off [born_bky], and [hk_den] for it ([born_hk_den]) from
    per-key facts. *)
Section BornLink.
(** [born_K] has to live in [Set]; keys are therefore named by their
    position in [mvp_bkeys Tf] ([dk] is never read). *)
Context (dk : mvp_key) (kpm : mvp_key -> option (list nat)).
Definition born_K : Set := sig (fun i : nat => (i <? #|mvp_bkeys Tf|) = true).
Definition born_key_of (k : born_K) : mvp_key := nth (proj1_sig k) (mvp_bkeys Tf) dk.

Lemma born_key_of_in k : In (born_key_of k) (mvp_bkeys Tf).
Proof. apply nth_In. destruct k as [i h]. cbn. by apply Nat.ltb_lt. Qed.
(** Key equality, decided on positions (run 139, for the self links). *)
Definition born_keqb (k k' : born_K) : bool := proj1_sig k =? proj1_sig k'.
Lemma born_keqb_spec k k' : born_keqb k k' = true -> k = k'.
Proof.
  destruct k as [i h], k' as [i' h']. rw /born_keqb /=. move/Nat.eqb_eq => e. subst i'.
  by rw (Eqdep_dec.UIP_dec Bool.bool_dec h h').
Qed.
Context (cmd : born_K -> mutual_inductive_body) (selc : born_K -> nat -> bool) (copies : born_K -> list nat)
  (rk : born_K -> nat)
  (closed_uc : forall k, closedu_instance 0 (born_key_of k).1.2)
  (hk_pasm : forall k, assumption_context (cmd k).(ind_params))
  (hk_count : forall k, #|(cmd k).(ind_params)| = (cmd k).(ind_npars))
  (hk_key_length : forall k, #|(born_key_of k).2| = (cmd k).(ind_npars))
  (ut_length : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)|).
(** Run 166: capture permutations ([BornPermDen]); the born key layer
    over the proposed permutation [kpm]. *)
Definition born_kkey (k : born_K) : list term := (born_pkey Tf kpm) (born_key_of k).
Definition born_kcapTs (k : born_K) : list term := (born_pcapTs Tf kpm) (born_key_of k).
Definition born_okey (k : born_K) : list term := (born_key_of k).2.
Definition born_ocapTs (k : born_K) : list term := map nb_type (mvp_bcaps Tf (born_key_of k)).

Lemma born_kcapTs_length k : #|born_kcapTs k| = #|mvp_bcaps Tf (born_key_of k)|.
Proof. exact ((born_pcapTs_length Tf kpm) _). Qed.

Lemma born_kkey_length k : #|born_kkey k| = (cmd k).(ind_npars).
Proof.
  rw /born_kkey /born_pkey. destruct ((born_ppm Tf kpm) _); [rw length_map|]; exact (hk_key_length k).
Qed.

Lemma born_Kf_unp kk cs : #|cs| = #|mvp_bcaps Tf (born_key_of kk)| ->
  born_fam_Kf gt tg mt caps v [] Bs born_K born_kkey born_kcapTs kk cs ≡
  born_fam_Kf gt tg mt caps v [] Bs born_K born_okey born_ocapTs kk ((born_unp Tf kpm) (born_key_of kk) cs).
Proof. exact (born_gKf_unp gt tg mt caps v Bs Tf kpm born_K born_key_of kk cs). Qed.

Lemma born_adm_unp kk cs : born_fam_adm gt v [] born_K born_kcapTs kk cs ->
  born_fam_adm gt v [] born_K born_ocapTs kk ((born_unp Tf kpm) (born_key_of kk) cs).
Proof. exact (born_gadm_unp gt caps v Tf kpm born_K born_key_of kk cs). Qed.

Lemma born_rel_unp kk cs q R Ec Et : #|cs| = #|mvp_bcaps Tf (born_key_of kk)| ->
  tau_ienv_rel gt mt (cmd kk) v (born_key_of kk).1.2 [] #|born_kcapTs kk|
    (born_fam_Kf gt tg mt caps v [] Bs born_K born_kkey born_kcapTs kk cs) Bs cs q R Ec Et ->
  tau_ienv_rel gt mt (cmd kk) v (born_key_of kk).1.2 [] #|born_ocapTs kk|
    (born_fam_Kf gt tg mt caps v [] Bs born_K born_okey born_ocapTs kk ((born_unp Tf kpm) (born_key_of kk) cs)) Bs
    ((born_unp Tf kpm) (born_key_of kk) cs) q R Ec ((born_Et0 Tf kpm) (born_key_of kk) q Et).
Proof. exact (born_grel_unp gt tg mt caps v Bs Tf kpm born_K born_key_of cmd kk cs q R Ec Et). Qed.

Fixpoint born_kidx (k' : mvp_key) (l : list mvp_key) (n : nat) : option nat :=
  match l with [] => None | k :: l => if k == k' then Some n else born_kidx k' l (S n) end.

Lemma born_kidx_spec k' l n j : born_kidx k' l n = Some j -> n <= j /\ j < n + #|l| /\ nth (j - n) l dk = k'.
Proof.
  induction l as [|k l IH] in n |- *; cbn; [discriminate|].
  destruct (eqb_spec k k') as [<-|]; [intros e; injection e as <-; split; [lia|split; [lia|by rw Nat.sub_diag]]|].
  intros h. destruct (IH _ h) as [h1 [h2 h3]]. split; [lia|split; [lia|]]. by replace (j - n) with (S (j - S n)) by lia.
Qed.

Definition born_kopt (j : nat) : option born_K :=
  (if j <? #|mvp_bkeys Tf| as b return (j <? #|mvp_bkeys Tf|) = b -> option born_K
   then fun h => Some (@exist nat (fun i => (i <? #|mvp_bkeys Tf|) = true) j h) else fun _ => None) eq_refl.

Lemma born_kopt_spec j k : born_kopt j = Some k -> proj1_sig k = j.
Proof.
  unfold born_kopt. generalize (@eq_refl bool (j <? #|mvp_bkeys Tf|)).
  generalize (j <? #|mvp_bkeys Tf|) at 2 3. intros [] h; [intros e; injection e as <-; reflexivity|discriminate].
Qed.

Definition born_bky_k (k : born_K) (fd : list term) (q : nat) (tc : term) : option (born_K * nat * list term) :=
  match born_bky (born_key_of k) fd q tc with
  | Some (k', b', itx) =>
    match born_kidx k' (mvp_bkeys Tf) 0 with
    | Some j =>
      match born_kopt j with
      | Some k0 => option_map (fun itx' => (k0, b', itx')) ((born_pitx Tf kpm) (born_key_of k0) ((born_prens Tf kpm) (born_key_of k) q itx))
      | None => None
      end
    | None => None
    end
  | None => None
  end.

Lemma born_bky_k_spec k fd q tc k' b' itx : born_bky_k k fd q tc = Some (k', b', itx) ->
  exists itx0, born_bky (born_key_of k) fd q tc = Some (born_key_of k', b', itx0) /\
    (born_pitx Tf kpm) (born_key_of k') ((born_prens Tf kpm) (born_key_of k) q itx0) = Some itx.
Proof.
  rw /born_bky_k. destruct (born_bky (born_key_of k) fd q tc) as [[[k1 b1] it1]|]; [|discriminate].
  destruct (born_kidx k1 (mvp_bkeys Tf) 0) as [j|] eqn:hj; [|discriminate].
  destruct (born_kopt j) as [k0|] eqn:ho; [|discriminate].
  destruct ((born_pitx Tf kpm) (born_key_of k0) ((born_prens Tf kpm) (born_key_of k) q it1)) as [it2|] eqn:hp; [|discriminate].
  cbn. intros e; injection e as <- <- <-. destruct (born_kidx_spec _ _ _ _ hj) as [_ [_ h]].
  rw Nat.sub_0_r in h. exists it1. split; [|exact hp].
  by rw /born_key_of (born_kopt_spec _ _ ho) h.
Qed.

(** Soundness of the reduct and of the earlier-field capture types, under
    the premises of [hk_den] (named hypotheses of the layer), in the
    table order of the captures. *)
Hypothesis hk_rd : forall (k : born_K) cs, born_fam_adm gt v [] born_K born_ocapTs k cs ->
  forall (fd : list term) q R Ec Et tc,
  tau_ienv_rel gt mt (cmd k) v (born_key_of k).1.2 [] #|born_ocapTs k|
    (born_fam_Kf gt tg mt caps v [] Bs born_K born_okey born_ocapTs k cs) Bs cs q R Ec Et -> #|fd| = q ->
  tau_fd_inv gt tg mt caps v [] fd Ec ->
  classify_ifield (born_key_of k).1.1 (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q tc = ik_fixed ->
  tau_free tg (q + (cmd k).(ind_npars)) tc = true -> rdok (born_key_of k) fd q tc = true ->
  interp g' w (tau_mix q Ec Et) (tau_spec (born_key_of k).1.2 (born_key_of k).2 q tc) ≡
  interp g' w (tau_mix q Ec Et) (rdf (born_key_of k) q tc).

(** The renamed reducts at the permuted environment are the reducts at
    the environment read in table order. *)
Lemma born_mix_pren g0 k q R Ec Et a : tau_env_rel R (tau_mix q Ec Et) Et -> tau_noR R ((born_pren Tf kpm) k q a) = true ->
  interp g0 w (tau_mix q Ec ((born_Et0 Tf kpm) k q Et)) a ≡ interp g0 w ((born_Et0 Tf kpm) k q Et) a.
Proof.
  intros mr hn.
  refine (trans (interp_ext g0 w a _ (fun i => tau_mix q Ec Et (PCUICSigmaCalculus.shiftn q ((born_rf Tf kpm) k) i)) _) _).
  { intros n. rw /born_Et0 born_mix_rf. exact (eqS_refl _). }
  refine (trans (sym ((born_pren_interp v Tf kpm) g0 k q _ a)) _).
  refine (trans (tau_noR_interp g0 w R _ _ _ hn mr) _).
  exact ((born_pren_interp v Tf kpm) g0 k q Et a).
Qed.

Lemma born_hk_den : forall (k : born_K) cs,
  born_fam_adm gt v [] born_K born_kcapTs k cs ->
  forall (fd : list term) q R Ec Et tc k' b' itx,
  tau_ienv_rel gt mt (cmd k) v (born_key_of k).1.2 [] #|born_kcapTs k|
    (born_fam_Kf gt tg mt caps v [] Bs born_K born_kkey born_kcapTs k cs) Bs cs q R Ec Et -> #|fd| = q ->
  tau_fd_inv gt tg mt caps v [] fd Ec ->
  classify_ifield (born_key_of k).1.1 (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q tc = ik_fixed ->
  tau_free tg (q + (cmd k).(ind_npars)) tc = true -> born_bky_k k fd q tc = Some (k', b', itx) ->
  forallb (tau_noR R) itx = true ->
  exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
    born_fam_adm gt v [] born_K born_kcapTs k' cs' ∧ (map (interp gt w Et) itx ≡ cs' ++ Is' ∧
    interp gt (subst_instance_valuation (born_key_of k).1.2 v) Ec tc ≡
    iblock_original gt (born_key_of k').1.1 b' (born_key_of k').1.2 v
      (born_fam_Kf gt tg mt caps v [] Bs born_K born_kkey born_kcapTs k' cs') Is'))).
Proof.
  intros k cs ad fd q R Ec Et tc k' b' itx rel fl fi kc0 free hb hnoR.
  destruct (born_bky_k_spec _ _ _ _ _ _ _ hb) as [itx0 [hb' hpx]].
  have hl := born_fam_adm_length gt v [] born_K born_kcapTs _ _ ad. rw born_kcapTs_length in hl.
  have ad0 := born_adm_unp k cs ad.
  have rel0 := born_rel_unp k cs q R Ec Et hl rel.
  have mr := tau_mix_rel gt mt (cmd k) v (born_key_of k).1.2 [] _ _ Bs cs q R Ec Et rel.
  have hrd := hk_rd k _ ad0 fd q R Ec _ tc rel0 fl fi kc0 free (born_bky_rdok _ _ _ _ _ hb').
  have hl0 := born_fam_adm_length gt v [] born_K born_ocapTs _ _ ad0.
  have hf0 := born_fam_adm_fit gt v [] born_K born_ocapTs _ _ ad0.
  have hK0 := born_fam_Kf_key gt tg mt caps v [] Bs born_K born_okey born_ocapTs cmd (fun k => (born_key_of k).1.2) k
    ((born_unp Tf kpm) (born_key_of k) cs) (hk_pasm k) (hk_count k) (hk_key_length k).
  rw /born_ocapTs length_map in rel0 hl0 hK0.
  assert (hnoR0 : forall g0 a, In a itx0 -> interp g0 w (tau_mix q Ec ((born_Et0 Tf kpm) (born_key_of k) q Et)) a ≡
    interp g0 w ((born_Et0 Tf kpm) (born_key_of k) q Et) a).
  { intros g0 a ha. apply (born_mix_pren g0 _ q R Ec Et a mr).
    have hn := proj1 (forallb_forall _ _) hnoR. apply hn. apply ((born_pitx_in Tf kpm) _ _ _ _ hpx).
    rw (born_prens_map Tf kpm). exact (in_map _ _ _ ha). }
  destruct (born_bky_den (born_key_of k) (cmd k) _ _ fd q R Ec _ tc (born_key_of k') b' itx0 (closed_uc k) ut_length
    (hk_key_length k) hl0 hf0 hK0 rel0 free hb' hrd fl fi hnoR0) as [cs0' [Is' [[l' f'] [eI eX]]]].
  have hl' := eqS_nat _ _ l'.
  exists ((born_repm Tf kpm) (born_key_of k') cs0'). exists Is'. split; [split|split].
  - rw born_kcapTs_length (born_repm_length Tf kpm); [exact hl'|]. exact (eqS_refl _).
  - exact ((born_fit_repm gt caps v Tf kpm) _ _ hl' f').
  - exact ((born_pitx_interp v Tf kpm) gt _ _ _ Et cs0' Is' hpx hl' (trans ((born_prens_interp v Tf kpm) gt _ q Et itx0) eI)).
  - refine (trans eX _).
    have e := born_Kf_unp k' ((born_repm Tf kpm) (born_key_of k') cs0') ((born_repm_length Tf kpm) _ _ hl').
    rw (born_unp_repm Tf kpm) in e; [exact hl'|].
    refine (fequal (fun l => iblock_original gt (born_key_of k').1.1 b' (born_key_of k').1.2 v l Is') _).
    refine (trans _ (sym e)). rw /born_fam_Kf /born_ocapTs length_map. exact (eqS_refl _).
Qed.
(** [born_lok] of [RankedLink] on the born key layer is sound. *)
Definition born_lok_sound_k :=
  born_lok_sound gt tg mt caps v [] Bs born_K (fun k => (born_key_of k).1.1) cmd selc (fun k => (born_key_of k).1.2)
    copies (fun k => #|born_kcapTs k|) (born_fam_Kf gt tg mt caps v [] Bs born_K born_kkey born_kcapTs)
    (born_fam_adm gt v [] born_K born_kcapTs) rk born_bky_k born_keqb born_keqb_spec born_hk_den.
(** L6a on the born key layer: the copies of every key of the table
    realise its original block, from the per-key facts of [BornTau] and
    the ranked-link certificate of each key. *)
(** Run 144: the born link extended by a target-image arm: a fixed
    container field whose checked reduct is literally the target field
    [tt] (a reference to a target body) is read through the τ-image
    ([blink_r], second case).  Run 166: the reduct is renamed to the
    permuted captures ([(born_pren Tf kpm)]). *)
Definition born_lokt (k : born_K) (fd : list term) (q : nat) (tc tt : term) : bool :=
  if born_lok tg mt born_K (fun k => (born_key_of k).1.1) cmd selc copies (fun k => #|born_kcapTs k|) rk born_bky_k born_keqb k fd q tc tt
  then true
  else if rdok (born_key_of k) fd q tc then (born_pren Tf kpm) (born_key_of k) q (rdf (born_key_of k) q tc) == tt else false.

Lemma born_lokt_sound k cs : born_fam_adm gt v [] born_K born_kcapTs k cs ->
  forall fd q R Ec Et tc tt j it,
  tau_ienv_rel gt mt (cmd k) v (born_key_of k).1.2 [] #|born_kcapTs k|
    (born_fam_Kf gt tg mt caps v [] Bs born_K born_kkey born_kcapTs k cs) Bs cs q R Ec Et -> #|fd| = q ->
  tau_fd_inv gt tg mt caps v [] fd Ec ->
  tau_field_okb tg mt (q + #|born_kcapTs k|) R tt = true ->
  classify_ifield (born_key_of k).1.1 (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q tc = ik_fixed ->
  classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + #|born_kcapTs k|) tt = ik_rec j it ->
  tau_free tg (q + (cmd k).(ind_npars)) tc = true -> born_lokt k fd q tc tt = true ->
  BornRealBwd.blink_r gt tg mt xpredT v [] caps Bs born_K (fun k => (born_key_of k).1.1) cmd selc (fun k => (born_key_of k).1.2)
    copies (fun k => #|born_kcapTs k|) (born_fam_Kf gt tg mt caps v [] Bs born_K born_kkey born_kcapTs)
    (born_fam_adm gt v [] born_K born_kcapTs) rk k (rk k) j (map (interp gt w Et) it)
    (interp gt (subst_instance_valuation (born_key_of k).1.2 v) Ec tc).
Proof.
  intros ad fd q R Ec Et tc tt j it rel fl fi ok kc0 kt0 free.
  rw /born_lokt.
  destruct (born_lok tg mt born_K (fun k => (born_key_of k).1.1) cmd selc copies (fun k => #|born_kcapTs k|) rk born_bky_k born_keqb k fd q tc tt) eqn:h0.
  { intros _. exact (born_lok_sound_k k cs ad fd q R Ec Et tc tt j it rel fl fi ok kc0 kt0 free h0). }
  destruct (rdok (born_key_of k) fd q tc) eqn:hra; [|discriminate].
  destruct (eqb_spec ((born_pren Tf kpm) (born_key_of k) q (rdf (born_key_of k) q tc)) tt) as [ert|]; [intros _|discriminate].
  have hl := born_fam_adm_length gt v [] born_K born_kcapTs _ _ ad. rw born_kcapTs_length in hl.
  have ad0 := born_adm_unp k cs ad.
  have rel0 := born_rel_unp k cs q R Ec Et hl rel.
  have hrd := hk_rd k _ ad0 fd q R Ec _ tc rel0 fl fi kc0 free hra.
  have hl0 := born_fam_adm_length gt v [] born_K born_ocapTs _ _ ad0.
  have hK0 := born_fam_Kf_key gt tg mt caps v [] Bs born_K born_okey born_ocapTs cmd (fun k => (born_key_of k).1.2) k
    ((born_unp Tf kpm) (born_key_of k) cs) (hk_pasm k) (hk_count k) (hk_key_length k).
  have hK := born_fam_Kf_key gt tg mt caps v [] Bs born_K born_kkey born_kcapTs cmd (fun k => (born_key_of k).1.2) k cs
    (hk_pasm k) (hk_count k) (born_kkey_length k).
  rw /born_ocapTs length_map in rel0 hl0 hK0.
  rw born_kcapTs_length in rel hK.
  right. left. split; [exact ttS|].
  refine (trans (tau_ifixed_corr gt hgt tg mt caps sht (cmd k) (selc k) v (born_key_of k).1.2 [] (closed_uc k) ut_length
    #|mvp_bcaps Tf (born_key_of k)| (born_key_of k).2 (map nb_type (mvp_bcaps Tf (born_key_of k))) _ Bs _ (hk_key_length k) (length_map _ _) hl0 Bsl hK0 q R Ec _ tc rel0 free) _).
  refine (trans hrd _).
  refine (trans (interp_ext g' w _ _ (fun i => tau_mix q Ec Et (PCUICSigmaCalculus.shiftn q ((born_rf Tf kpm) (born_key_of k)) i)) _) _).
  { intros n. rw /born_Et0 born_mix_rf. exact (eqS_refl _). }
  refine (trans (sym ((born_pren_interp v Tf kpm) g' (born_key_of k) q _ _)) _).
  rw ert.
  have e3 := tau_field_interp gt hgt tg mt caps nopi (ibs_count _ _ sht) (ibs_parameters _ _ sht) [] v ut_length Bs Bsl
    (q + #|born_kcapTs k|) R (tau_mix q Ec Et) Et tt ok.
  rw kt0 in e3. apply e3.
  - intros i. rw born_kcapTs_length.
    exact (tau_ienv_shift gt tg mt sht (cmd k) (selc k) v (born_key_of k).1.2 [] ut_length #|mvp_bcaps Tf (born_key_of k)|
      (born_kkey k) (born_kcapTs k) _ Bs cs (born_kkey_length k) (born_kcapTs_length k) hl Bsl q R Ec Et rel i).
  - exact (tau_mix_rel gt mt (cmd k) v (born_key_of k).1.2 [] _ _ Bs cs q R Ec Et rel).
Qed.

Section BornReal.
Hypothesis hk_cont : forall k, mvp_container Σ (born_key_of k) = Some (cmd k).
Hypothesis hk_copies : forall k, copies k = mvp_bcopy_idx (born_key_of k) (cmd k).
Hypothesis hk_shape : forall k, iblock_shape (cmd k) (selc k).
Hypothesis hk_certl : forall k,
  tau_icopies_certb_l tg mt (born_key_of k).1.1 (cmd k) (selc k) (born_key_of k).1.2 (copies k)
    #|born_kcapTs k| (born_kkey k) (born_kcapTs k) (fun D X x A => xokf (born_key_of k) D X x A)
    (fun D t t' => born_nokx (born_key_of k) D t t')
    (born_lokt k) = true.

(** Run 139 (T3): [hk_rd] at [rdok := born_rdalt], from [tau_spec_beta]
    and the soundness of the key oracles. *)
Lemma born_hk_rd_alt : forall (k : born_K) cs, born_fam_adm gt v [] born_K born_ocapTs k cs ->
  forall (fd : list term) q R Ec Et tc,
  tau_ienv_rel gt mt (cmd k) v (born_key_of k).1.2 [] #|born_ocapTs k|
    (born_fam_Kf gt tg mt caps v [] Bs born_K born_okey born_ocapTs k cs) Bs cs q R Ec Et -> #|fd| = q ->
  tau_fd_inv gt tg mt caps v [] fd Ec ->
  born_rdalt (born_key_of k) fd q tc = true ->
  interp g' w (tau_mix q Ec Et) (tau_spec (born_key_of k).1.2 (born_key_of k).2 q tc) ≡
  interp g' w (tau_mix q Ec Et) (rdf (born_key_of k) q tc).
Proof.
  intros k cs ad fd q R Ec Et tc rel fl fi h.
  move: h. rw /born_rdalt.
  destruct (born_rdalt_r159 _ _ _ _) eqn:h0; last first.
  1:{ (* run 160: the arity lift at the head dropped ([mvp_betahduc]); run 163: [BornBz.mvp_bzcmp] *)
    intros hu.
    have hfr := hk_free _ _ (born_key_of_in k) (hk_cont k).
    have hl := born_fam_adm_length gt v [] born_K born_ocapTs _ _ ad.
    rw /born_ocapTs length_map in rel hl.
    have mem := tau_dom_mem gt tg mt caps sht (cmd k) xpredT v (born_key_of k).1.2 []
      ut_length #|mvp_bcaps Tf (born_key_of k)| (born_key_of k).2
      (map nb_type (mvp_bcaps Tf (born_key_of k))) _ Bs cs (hk_key_length k) (length_map _ _) hl Bsl hfr
      (born_fam_adm_fit gt v [] born_K born_ocapTs _ _ ad) fd q R Ec Et rel fl fi.
    move: hu. destruct (mvp_betahduc _ _ _ _) eqn:hu; intros hz.
    - refine (mvp_betahduc_sound _ _ _ junk _ _ _ _ _ mem hu).
      intros X x A hx. refine (hk_xok (born_key_of k) _ _ _ x A (fun _ => mem) hx).
    - move: hz. destruct (BornBz.mvp_bzcmp _ _ _ _) eqn:hz; intros hz'.
      + refine (BornBz.mvp_bzcmp_sound g' w junk (xokf (born_key_of k)) _ _ _ _ _ mem hz).
        intros D0 γ0 X x A hm hx. exact (hk_xok (born_key_of k) D0 X γ0 x A hm hx).
      + move: hz'. destruct (BornBz.mvp_bzcmpg true _ _ _ _) eqn:hz2; intros hz3.
        * refine (BornBz.mvp_bzcmpg_sound g' w junk _ _ true _ _ _ _ mem hz2).
          refine (born_xkm_sound Σt hup φ v valid g' junk 2 (xokf (born_key_of k)) _).
          intros D0 γ0 X x A hm hx. exact (hk_xok (born_key_of k) D0 X γ0 x A hm hx).
        * (* run 180: the invariant [born_M] (closed entries, parameters beyond) *)
          assert (hpe : forall i, tau_mix q Ec Et (#|fd ++ List.rev (map nb_type (mvp_bcaps Tf (born_key_of k)))| + i)
            ≡ penv gt w mt Bs i).
          { intros i. rw length_app List.length_rev length_map fl. unfold tau_mix.
            destruct (Nat.ltb_spec (q + #|mvp_bcaps Tf (born_key_of k)| + i) q); [lia|].
            exact (tau_ienv_shift gt tg mt sht (cmd k) xpredT v (born_key_of k).1.2 [] ut_length
              #|mvp_bcaps Tf (born_key_of k)| (born_key_of k).2 (map nb_type (mvp_bcaps Tf (born_key_of k))) _ Bs cs
              (hk_key_length k) (length_map _ _) hl Bsl q R Ec Et rel i). }
          assert (hxk : forall D0 γ0 X x A, (mvp_is_app X = true -> born_M D0 γ0) ->
            xokf (born_key_of k) D0 X x A = true -> interp g' w γ0 x ∈ interp g' w γ0 A).
          { intros D0 γ0 X x A hm hx. exact (hk_xok (born_key_of k) D0 X γ0 x A (fun ha => fstS (hm ha)) hx). }
          refine (BornBz.mvp_bzcmpw_sound g' w born_M born_M_cons born_M_fill _
            (born_memo4_xkm ut_length _ hxk 2) born_dl born_dl_sound _ 4 true _ _ _ _ (mkAndS mem hpe) _ hz3).
          intros a b e. exact (born_fin_sound ut_length _ hxk _ _ a b (mkAndS mem hpe) e). }
  intros _. move: h0. rw /born_rdalt_r159.
  destruct (mvp_betahd2c _ _ _ _) eqn:hb2.
  1:{ (* run 144: the two-level β head ([mvp_betahd2c]) *)
    intros _.
    have hfr := hk_free _ _ (born_key_of_in k) (hk_cont k).
    have hl := born_fam_adm_length gt v [] born_K born_ocapTs _ _ ad.
    rw /born_ocapTs length_map in rel hl.
    have mem := tau_dom_mem gt tg mt caps sht (cmd k) xpredT v (born_key_of k).1.2 []
      ut_length #|mvp_bcaps Tf (born_key_of k)| (born_key_of k).2
      (map nb_type (mvp_bcaps Tf (born_key_of k))) _ Bs cs (hk_key_length k) (length_map _ _) hl Bsl hfr
      (born_fam_adm_fit gt v [] born_K born_ocapTs _ _ ad) fd q R Ec Et rel fl fi.
    refine (mvp_betahd2c_sound _ _ _ junk _ _ _ _ _ mem hb2).
    intros X x A hx. refine (hk_xok (born_key_of k) _ _ _ x A (fun _ => mem) hx). }
  rw orbF.
  destruct (mvp_betahdc _ _ _ _) eqn:hb; rw ?orbT ?orbF => h.
  1:{ (* run 143: the β-step at a container head ([mvp_betahdc], run 144) *)
    have hfr := hk_free _ _ (born_key_of_in k) (hk_cont k).
    have hl := born_fam_adm_length gt v [] born_K born_ocapTs _ _ ad.
    rw /born_ocapTs length_map in rel hl.
    have mem := tau_dom_mem gt tg mt caps sht (cmd k) xpredT v (born_key_of k).1.2 []
      ut_length #|mvp_bcaps Tf (born_key_of k)| (born_key_of k).2
      (map nb_type (mvp_bcaps Tf (born_key_of k))) _ Bs cs (hk_key_length k) (length_map _ _) hl Bsl hfr
      (born_fam_adm_fit gt v [] born_K born_ocapTs _ _ ad) fd q R Ec Et rel fl fi.
    refine (mvp_betahdc_sound _ _ _ junk _ _ _ _ _ mem hb).
    intros x A hx. refine (hk_xok (born_key_of k) _ _ _ x A (fun _ => mem) hx). }
  have hl := born_fam_adm_length gt v [] born_K born_ocapTs _ _ ad.
  have hf := born_fam_adm_fit gt v [] born_K born_ocapTs _ _ ad.
  have hfr := hk_free _ _ (born_key_of_in k) (hk_cont k).
  rw /born_ocapTs length_map in rel hl.
  exact (tau_spec_beta gt tg mt caps sht (cmd k) xpredT v (born_key_of k).1.2 []
    ut_length #|mvp_bcaps Tf (born_key_of k)| (born_key_of k).2
    (map nb_type (mvp_bcaps Tf (born_key_of k))) _ Bs cs (hk_key_length k) (length_map _ _) hl Bsl hfr hf
    (xokf (born_key_of k)) (hk_xok (born_key_of k)) (nokf (born_key_of k)) (hk_nok (born_key_of k))
    fd q R Ec Et tc (rdf (born_key_of k) q tc) rel fl fi h).
Qed.

Lemma born_kcapTs_free k : forallb (tau_free tg 0) (born_kcapTs k) = true.
Proof.
  have h := hk_free _ _ (born_key_of_in k) (hk_cont k). move: h.
  rw /born_kcapTs /born_pcapTs. destruct ((born_ppm Tf kpm) (born_key_of k)) as [pm|] eqn:hp; [|exact id].
  intros h. apply forallb_forall. intros x hx. apply in_map_iff in hx. destruct hx as [p [<- hpi]].
  apply (proj1 (forallb_forall _ _) h). apply nth_In.
  have ok := (born_ppm_ok Tf kpm) _ _ hp. have [_ hlt _ _] := born_pokb_split _ _ ok.
  rw length_map. exact (hlt p hpi).
Qed.

Theorem born_fam_realization_k k cs b j Is :
  born_fam_adm gt v [] born_K born_kcapTs k cs -> nth_error (copies k) b = Some j ->
  tau_img gt tg mt xpredT caps [] v Bs j (cs ++ Is) ≡
  iblock_original gt (born_key_of k).1.1 b (born_key_of k).1.2 v
    (born_fam_Kf gt tg mt caps v [] Bs born_K born_kkey born_kcapTs k cs) Is.
Proof.
  have hin := born_key_of_in.
  have hcaps : forall k0 b0 j0, nth_error (copies k0) b0 = Some j0 -> caps j0 = #|born_kcapTs k0|.
  { intros k0 b0 j0. rw hk_copies born_kcapTs_length. exact (hk_caps _ _ b0 j0 (hin k0) (hk_cont k0)). }
  assert (hfit : forall k0 cs0, born_fam_adm gt v [] born_K born_kcapTs k0 cs0 ->
    pars_fit gt (cmd k0) (subst_instance_valuation (born_key_of k0).1.2 v)
      (born_fam_Kf gt tg mt caps v [] Bs born_K born_kkey born_kcapTs k0 cs0)).
  { intros k0 cs0 ad. have hl := born_fam_adm_length gt v [] born_K born_kcapTs _ _ ad. rw born_kcapTs_length in hl.
    refine (transpS (fun l => pars_fit gt (cmd k0) (subst_instance_valuation (born_key_of k0).1.2 v) l)
      (sym (born_Kf_unp k0 cs0 hl)) _).
    refine (born_fam_Kf_fit Σt wfr heq0 gt hgt tg mt caps nopi sht modeled dt φ [] instt v valid Bs Bsl fit
      born_K cmd (fun k => (born_key_of k).1.2) closed_uc born_okey born_ocapTs hk_count
      (fun k => hk_free _ _ (hin k) (hk_cont k)) (fun k => Pk (born_key_of k)) (fun k => hk_pnb _) _ _
      k0 _ (born_adm_unp k0 cs0 ad)).
    - intros k1. rw /born_ocapTs length_map. exact (hk_pm _ _ (hin k1) (hk_cont k1)).
    - intros k1. rw /born_ocapTs length_map. exact (hk_args _ _ (hin k1) (hk_cont k1)). }
  refine (born_copy_realization_of_cert gt hgt tg mt caps nopi sht v [] (consistent_instance_length instt) Bs Bsl blk
    born_K (fun k => (born_key_of k).1.1) cmd selc (fun k => (born_key_of k).1.2) closed_uc copies
    (fun k => #|born_kcapTs k|) (born_fam_Kf gt tg mt caps v [] Bs born_K born_kkey born_kcapTs)
    (born_fam_adm gt v [] born_K born_kcapTs) rk born_kkey born_kcapTs
    (fun k => xokf (born_key_of k)) (fun k => born_nokx (born_key_of k)) born_lokt born_kkey_length (fun _ => eq_refl)
    (fun k cs ad => born_fam_adm_length gt v [] born_K born_kcapTs _ _ ad) born_kcapTs_free
    (fun k cs ad => born_fam_adm_fit gt v [] born_K born_kcapTs _ _ ad)
    (fun k cs _ => born_fam_Kf_key gt tg mt caps v [] Bs born_K born_kkey born_kcapTs cmd (fun k => (born_key_of k).1.2) k cs
       (hk_pasm k) (hk_count k) (born_kkey_length k))
    (fun k => hk_xok (born_key_of k)) (fun k => born_nokx_sound (born_key_of k)) hk_certl born_lokt_sound
    Σt modeled wfr heq0 dt φ valid instt fit hk_shape (fun k => hk_inst _ _ (hin k) (hk_cont k))
    (fun k => container_model_decl_z Σt gt modeled _ _ (hk_decl _ _ (hin k) (hk_cont k)) φ _ (hk_inst _ _ (hin k) (hk_cont k)) v valid)
    hcaps _ _ hfit k cs b j Is).
  - intros k0 cs0 ad0. rw (born_fam_adm_length gt v [] born_K born_kcapTs _ _ ad0). exact (eqS_refl _).
  - intros k0 cs0 _. rw /born_fam_Kf born_fam_Kf_length born_kkey_length. exact (eqS_refl _).
Qed.
End BornReal.

Lemma born_kopt_self k : born_kopt (proj1_sig k) = Some k.
Proof.
  destruct k as [i h]. cbn. unfold born_kopt.
  generalize (@eq_refl bool (i <? #|mvp_bkeys Tf|)).
  generalize (i <? #|mvp_bkeys Tf|) at 2 3. intros [] e.
  - by rw (Eqdep_dec.UIP_dec Bool.bool_dec e h).
  - exfalso. congruence.
Qed.
End BornLink.

(** Run 139 (T3): the per-key syntactic facts of [BornLink]/[BornReal]
    read off one decidable check of the table, the container of each key
    being the one of the environment and its copies the emitted ones. *)
Section BornKeysOk.
Context (dk : mvp_key) (kpm : mvp_key -> option (list nat)) (rk : born_K -> nat).
(** Run 198 (step 3, option O2): the containers of the keys are read
    through a table computed once per [born_keys_okb] call (the container is
    the guarded zeta image, whose computation is not repeated per lookup). *)
Definition born_ktab : list (option mutual_inductive_body) := map (mvp_container Σ) (mvp_bkeys Tf).
Definition born_kcmd_t (tab : list (option mutual_inductive_body)) (k : born_K) : mutual_inductive_body :=
  match nth (proj1_sig k) tab None with Some c => c | None => md end.
Definition born_kcmd (k : born_K) : mutual_inductive_body := born_kcmd_t born_ktab k.
Definition born_kcopies_t tab (k : born_K) : list nat := mvp_bcopy_idx (born_key_of dk k) (born_kcmd_t tab k).
Definition born_kcopies (k : born_K) : list nat := mvp_bcopy_idx (born_key_of dk k) (born_kcmd k).

Lemma born_kcmd_eq k : born_kcmd k = match mvp_container Σ (born_key_of dk k) with Some c => c | None => md end.
Proof.
  rw /born_kcmd /born_kcmd_t /born_ktab /born_key_of. destruct k as [i hi]. cbn [proj1_sig].
  rw (nth_indep _ None (mvp_container Σ dk)); [rw length_map; by apply Nat.ltb_lt|].
  rw map_nth. reflexivity.
Qed.

Definition born_key_okb_t tab (k : born_K) : bool :=
  match mvp_container Σ (born_key_of dk k) with
  | Some c =>
    if mvp_icontainer (mvp_npr_full c) then if #|(born_key_of dk k).2| =? c.(ind_npars) then
      tau_icopies_certb_l tg mt (born_key_of dk k).1.1 c xpredT (born_key_of dk k).1.2 (born_kcopies_t tab k)
        #|born_kcapTs dk kpm k| (born_kkey dk kpm k) (born_kcapTs dk kpm k) (fun D X x A => xokf (born_key_of dk k) D X x A)
        (fun D t t' => born_nokx (born_key_of dk k) D t t')
        (born_lokt dk kpm (born_kcmd_t tab) (fun _ => xpredT) (born_kcopies_t tab) rk k)
    else false else false
  | None => false
  end.

Definition born_key_okb (k : born_K) : bool := born_key_okb_t born_ktab k.

Lemma born_key_okb_unf k : born_key_okb k =
  match mvp_container Σ (born_key_of dk k) with
  | Some c =>
    if mvp_icontainer (mvp_npr_full c) then if #|(born_key_of dk k).2| =? c.(ind_npars) then
      tau_icopies_certb_l tg mt (born_key_of dk k).1.1 c xpredT (born_key_of dk k).1.2 (born_kcopies k)
        #|born_kcapTs dk kpm k| (born_kkey dk kpm k) (born_kcapTs dk kpm k) (fun D X x A => xokf (born_key_of dk k) D X x A)
        (fun D t t' => born_nokx (born_key_of dk k) D t t')
        (born_lokt dk kpm born_kcmd (fun _ => xpredT) born_kcopies rk k)
    else false else false
  | None => false
  end.
Proof. reflexivity. Qed.

Definition born_keys_okb : bool :=
  let tab := born_ktab in
  forallb (fun i => match born_kopt i with Some k => born_key_okb_t tab k | None => false end) (seq 0 #|mvp_bkeys Tf|).

Lemma born_keys_okb_spec : born_keys_okb = true -> forall k, born_key_okb k = true.
Proof.
  rw /born_keys_okb. cbv zeta. move/forallb_forall => h k.
  have hk := h (proj1_sig k). rw born_kopt_self in hk. apply hk, in_seq. clear hk h.
  destruct k as [i hi]. cbn. move: hi. move/Nat.ltb_lt. lia.
Qed.

Context (ut_length : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)|)
  (hokb : born_keys_okb = true)
  (hrdok : forall k fd q tc, rdok k fd q tc = true -> born_rdalt k fd q tc = true).

Lemma born_kok_cont k : mvp_container Σ (born_key_of dk k) = Some (born_kcmd k).
Proof.
  have h := born_keys_okb_spec hokb k. move: h. rw born_key_okb_unf born_kcmd_eq.
  by destruct (mvp_container Σ (born_key_of dk k)).
Qed.

Lemma born_kok_facts k : [/\ iblock_shape (born_kcmd k) xpredT, #|(born_key_of dk k).2| = (born_kcmd k).(ind_npars) &
  tau_icopies_certb_l tg mt (born_key_of dk k).1.1 (born_kcmd k) xpredT (born_key_of dk k).1.2 (born_kcopies k)
    #|born_kcapTs dk kpm k| (born_kkey dk kpm k) (born_kcapTs dk kpm k) (fun D X x A => xokf (born_key_of dk k) D X x A)
    (fun D t t' => born_nokx (born_key_of dk k) D t t')
    (born_lokt dk kpm born_kcmd (fun _ => xpredT) born_kcopies rk k) = true].
Proof.
  have h := born_keys_okb_spec hokb k. move: h. rw born_key_okb_unf (born_kok_cont k).
  destruct (mvp_icontainer (mvp_npr_full (born_kcmd k))) eqn:hc; [|discriminate].
  destruct (Nat.eqb_spec #|(born_key_of dk k).2| (born_kcmd k).(ind_npars)) as [e|]; [|discriminate].
  intros h. have [h1 h2 h3] := mvp_icontainer_iblock_shape (mvp_npr_full (born_kcmd k)) xpredT hc.
  split; [exact (Build_iblock_shape (born_kcmd k) xpredT h1 h2 h3)|exact e|exact h].
Qed.

Theorem born_fam_realization_kb k cs b j Is :
  born_fam_adm gt v [] born_K (born_kcapTs dk kpm) k cs -> nth_error (born_kcopies k) b = Some j ->
  tau_img gt tg mt xpredT caps [] v Bs j (cs ++ Is) ≡
  iblock_original gt (born_key_of dk k).1.1 b (born_key_of dk k).1.2 v
    (born_fam_Kf gt tg mt caps v [] Bs born_K (born_kkey dk kpm) (born_kcapTs dk kpm) k cs) Is.
Proof.
  have hin := born_key_of_in dk.
  have hsh : forall k, iblock_shape (born_kcmd k) xpredT := fun k => let (a, _, _) := born_kok_facts k in a.
  have hkl : forall k, #|(born_key_of dk k).2| = (born_kcmd k).(ind_npars) := fun k => let (_, a, _) := born_kok_facts k in a.
  have hpasm : forall k, assumption_context (born_kcmd k).(ind_params) := fun k => ibs_parameters _ _ (hsh k).
  have hcnt : forall k, #|(born_kcmd k).(ind_params)| = (born_kcmd k).(ind_npars) := fun k => ibs_count _ _ (hsh k).
  have hcu : forall k, closedu_instance 0 (born_key_of dk k).1.2 := fun k => hk_cu _ _ (hin k) (born_kok_cont k).
  refine (born_fam_realization_k dk kpm born_kcmd (fun _ => xpredT) born_kcopies rk hcu hpasm hcnt hkl ut_length
    _ born_kok_cont (fun _ => eq_refl) hsh (fun k => let (_, _, a) := born_kok_facts k in a) k cs b j Is).
  intros k0 cs0 ad fd q R Ec Et tc rel fl fi _ _ hr.
  exact (born_hk_rd_alt dk born_kcmd hkl ut_length born_kok_cont k0 cs0 ad fd q R Ec Et tc rel fl fi
    (hrdok _ _ _ _ hr)).
Qed.
End BornKeysOk.

End BornDen.
End BornDen.
End ModelNestedBornDen.
