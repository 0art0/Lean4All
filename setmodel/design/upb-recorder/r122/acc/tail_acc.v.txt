From MetaRocq.SetModel Require Import NestedMvpBornKb NestedMvpConvRup2.
From MetaRocq.SetModel Require Import NestedMvpXOracle NestedMvpBetaX NestedMvpXOracleS NestedMvpBornFields NestedMvpBornLeadGx2 NestedMvpBornL12 NestedMvpBornL15.

(** The born table of [typing] in mode kb (the translated environment in the
    KK layout, the pre-normalised block, the two field tables and the shared
    born data), computed once. *)
Definition PT := (global_declarations * kername * mutual_inductive_body * mvp_ftab * mvp_ftab2 * mvp_bshared * mutual_inductive_body)%type.

Definition acc_prep {orc : mvp_orc} (kb : bool) (_ : unit) :=
  let mk := mvp_mutualize_kk cs rest in
  let d' := mk.1 in
  let md' := mvp_kk_ren mk.2 kn md in
  let tg := mvp_target_name d' kn in
  match mvp_born_pre_env d' kn md' with
  | Some md2 =>
    let ks := mvp_env_consts d' in
    let ft := mvp_ngen_copy_ft_wln_ks_k kb true mvp_wl_default ks d' kn tg md2 in
    let ft2 := mvp_ngen_copy_ft2nfr4_ks_k (ft := ft) kb 8 true mvp_wl_default ks d' kn tg md2 in
    let b := mvp_bshare_bixk_n3 (ft := ft) (ft2 := ft2) true d' kn tg md2 in
    Some (d', tg, md2, ft, ft2, b, md')
  | None => None end.

(** An acceptance [acc] of the family [mvp_born_okb_gul..]
    (NestedMvpBornL12.v, NestedMvpBornL15.v) read on prepared data: the
    checks run under the certified table [orcu uo]. *)
Definition acc_ty := forall (orc : mvp_orc) (ft : mvp_ftab) (ft2 : mvp_ftab2) (d' : global_declarations) (tg : kername)
  (md2 md' : mutual_inductive_body) (b : mvp_bshared), bool.

Definition acc_of (acc : acc_ty) (P : option PT) : bool :=
  match P with
  | Some (d', tg, md2, ft, ft2, b, md') => acc (orcu uo) ft ft2 d' tg md2 md' b
  | None => false
  end.

Definition acc15b : acc_ty := fun o ft ft2 d' tg md2 md' b =>
  @mvp_born_okb_gul15b _ o ft ft2 _ true d' kn tg md2 (@acb15 o ft d' kn tg md2)
    (fun T => mvp_tab_levels_e d' md' md2 T) b.

Definition acc15 : acc_ty := fun o ft ft2 d' tg md2 md' b =>
  @mvp_born_okb_gul15 _ o ft ft2 _ true d' kn tg md2 (@acb15 o ft d' kn tg md2)
    (fun T => mvp_tab_levels_e d' md' md2 T) b.

(** The arm implies the acceptance, without evaluating anything. *)
Lemma acc15_of_15b P : acc_of acc15b P = true -> acc_of acc15 P = true.
Proof.
  destruct P as [[[[[[[d' tg] md2] ft] ft2] b] md']|]; [|discriminate].
  unfold acc_of, acc15b, acc15. intros h.
  exact (mvp_born_okb_gul15_of_gul15b _ _ _ _ _ _ _ _ h).
Qed.

(** The table is built under the all-true oracle [orc_f] (it is data: every
    check is run under the certified table). *)
Definition typing_acc15b : bool := acc_of acc15b (@acc_prep orc_f true tt).
Definition typing_acc15 : bool := acc_of acc15 (@acc_prep orc_f true tt).
