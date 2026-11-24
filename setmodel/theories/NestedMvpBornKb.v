(** * Run 120 (D118-1, option B): the born table that keeps type-valued arguments

    The mode flag [mvp_ftk] of the second field table selects the born key
    of [NestedMvpBornNu.v]: on, an argument at a parameter whose type is a
    sort is not moved, so no capture binder lives one universe above the
    container and the copy keeps the container's sort.

    Every check and every theorem downstream of [NestedMvpBornNu.v] is
    stated for an arbitrary second table [ft2], hence for both modes: the
    table is an input of the acceptance, which re-reads the keys (closure
    [mvp_bixk_closedb_n2], field checks) through the same key function.

    This file gives the untrusted generators of the two field tables in
    mode [kb] (the run 90/92/107 generators re-run their intermediate tables
    in the mode of the final one) and the table itself.  At [kb = false]
    they are the existing generators. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpInfer NestedMvpIContainer
  NestedMvpNorm NestedMvpNormGen NestedMvpShare NestedMvpBorn NestedMvpBornIxK NestedMvpBornChecks NestedMvpBornIx NestedMvpBornIxW NestedMvpNormGenCopy
  NestedMvpBornStrip NestedMvpBornStripC NestedMvpNormGenWl NestedMvpBornFix NestedMvpBetaChain NestedMvpNorm2
  NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu NestedMvpNormGen3 NestedMvpUpInd NestedMvpNormGen4.
Set Default Goal Selector "!".

(** The second table in mode [kb], same certificates. *)
Definition mvp_ft2_setk (kb : bool) (f : mvp_ftab2) : mvp_ftab2 := mvp_ft2_of_list_k kb (@mvp_ftl2 f).

Lemma mvp_ft2_setk_ftk kb f : @mvp_ftk (mvp_ft2_setk kb f) = kb.
Proof. reflexivity. Qed.
Lemma mvp_ft2_setk_ftl kb f : @mvp_ftl2 (mvp_ft2_setk kb f) = @mvp_ftl2 f.
Proof. reflexivity. Qed.
Lemma mvp_ft2_of_list_k_off l : mvp_ft2_of_list_k false l = mvp_ft2_of_list l.
Proof. reflexivity. Qed.

(** ** Untrusted generators in mode [kb] *)
Definition mvp_ngen_copy_ft_wln_ks_k {hxf : mvp_hxf} (kb sb : bool) (wl : list ident) (ks : list kername)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab :=
  let f0 := mvp_ft2_of_list_k kb [] in
  let T0 := mvp_btab_bixk_n3 (ft := mvp_ft_nil) (ft2 := f0) (orc := mvp_orc_none) sb Σ kn target md in
  let e1 := mvp_ngen_copy_ents_wl wl Σ target ks [] T0 in
  let T1 := mvp_btab_bixk_n3 (ft := mvp_ft_of_list e1) (ft2 := f0) (orc := mvp_orc_none) sb Σ kn target md in
  let e2 := List.app (mvp_ngen_copy_ents_wl wl Σ target ks (mvp_bkeys T0) T1) e1 in
  let T2 := mvp_btab_bixk_n3 (ft := mvp_ft_of_list e2) (ft2 := f0) (orc := mvp_orc_none) sb Σ kn target md in
  mvp_ft_of_list (List.app (mvp_ngen_copy_ents_wl wl Σ target ks (mvp_bkeys T0 ++ mvp_bkeys T1) T2) e2).

Definition mvp_ngen_copy_ft2n_ks_k {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (kb sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab2 :=
  let T0 := mvp_btab_bixk_n3 (ft2 := mvp_ft2_of_list_k kb []) sb Σ kn target md in
  let e1 := mvp_ngen2_ents wl Σ target ks T0 in
  let T1 := mvp_btab_bixk_n3 (ft2 := mvp_ft2_of_list_k kb e1) sb Σ kn target md in
  mvp_ft2_of_list_k kb (List.app (mvp_ngen2_ents wl Σ target ks T1) e1).

(** The run 107 fix-up rounds, keeping the mode of the table. *)
Fixpoint mvp_ft2f4_rounds_k {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (nr : nat) (sb : bool)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (f : mvp_ftab2) : mvp_ftab2 :=
  match nr with
  | 0 => f
  | S nr =>
    let T := mvp_btab_bixk_n3 (ft2 := f) sb Σ kn target md in
    match mvp_ngen2f4_ents (ft2 := f) Σ target ks T with
    | [] => f
    | z => mvp_ft2f4_rounds_k nr sb ks Σ kn target md (mvp_ft2_of_list_k (@mvp_ftk f) (List.app z (@mvp_ftl2 f)))
    end
  end.

Definition mvp_ngen_copy_ft2nfr4_ks_k {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (kb : bool) (nr : nat) (sb : bool)
  (wl : list ident) (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  : mvp_ftab2 :=
  mvp_ft2f4_rounds_k nr sb ks Σ kn target md (mvp_ngen_copy_ft2n_ks_k kb sb wl ks Σ kn target md).

(** At [kb = false] these are the existing generators. *)
Lemma mvp_ngen_copy_ft_wln_ks_k_off {hxf : mvp_hxf} sb wl ks Σ kn target md :
  mvp_ngen_copy_ft_wln_ks_k false sb wl ks Σ kn target md = mvp_ngen_copy_ft_wln_ks sb wl ks Σ kn target md.
Proof. reflexivity. Qed.

Lemma mvp_ngen_copy_ft2n_ks_k_off {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} sb wl ks Σ kn target md :
  mvp_ngen_copy_ft2n_ks_k false sb wl ks Σ kn target md = mvp_ngen_copy_ft2n_ks sb wl ks Σ kn target md.
Proof. reflexivity. Qed.

(** ** The born table in mode [kb] (generated field tables) *)
Definition mvp_bshare_bixk_n3_k {orc : mvp_orc} {hxf : mvp_hxf} (kb : bool) (nr : nat) (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let ft := mvp_ngen_copy_ft_wln_ks_k kb sb wl ks Σ kn target md in
  mvp_bshare_bixk_n3 (ft := ft) (ft2 := mvp_ngen_copy_ft2nfr4_ks_k (ft := ft) kb nr sb wl ks Σ kn target md)
    sb Σ kn target md.
