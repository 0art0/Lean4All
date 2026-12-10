(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStripC.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix MetaRocq.SetModel.Nested.NestedMvpBetaChain.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNorm2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen3 MetaRocq.SetModel.Nested.NestedMvpUpInd.
(** * Run 115 (D114-1): UNTRUSTED generator for annotation steps through
    [conv_up_Ind]

    The fix-up generator of run 93 ([NestedMvpNormGen3]) converts the
    annotations of a β-redex's lambda towards the node's by unfolding
    constants only.  On copies 33/43 of the real environment the lambda
    domain is [tUp S0 U' (tInd def u args)] while the node's domain is
    [tInd def u' args'] (a template inductive at the meet instance), so no
    certificate was produced and the redex stayed.  Here [mvp_n2upind]
    proposes the certificate [nc2_old (nc_upind mi)] (mask [mi] = the
    instance positions where [u] and [u'] differ), i.e. FAS [conv_up_Ind]
    pushing the outer lift into the inductive ([NestedMvpUpInd.mvp_nupind],
    replayed and proved sound by the existing [mvp_nred2]); it is offered
    only when the replay reaches the node's domain (possibly after the old
    unfolding).  [mvp_n2unf4] / [mvp_n2unfp4] / [mvp_n2dann4] /
    [mvp_n2fix4] / [mvp_ngen2f4_ents] / [mvp_ft2f4_rounds] /
    [mvp_ngen_copy_ft2nfr4_ks] are the run 93 texts with this extra arm.
    Nothing here is trusted: every entry is replayed by the certified
    [mvp_nred2], a wrong one just falls back.  [mvp_c6gen] is the same
    search used as the certificate proposer of the conversion oracle
    [NestedMvpConvCert.mvp_cv_d6]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpInfer NestedMvpIContainer
  NestedMvpNorm NestedMvpNormGen NestedMvpShare NestedMvpBorn NestedMvpBornIxK NestedMvpBornChecks NestedMvpBornIx NestedMvpBornIxW NestedMvpBornStrip NestedMvpBornStripC NestedMvpBornFix NestedMvpBetaChain NestedMvpNorm2
  NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu NestedMvpNormGen3 NestedMvpUpInd.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip.NestedMvpNormGenCopy MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.NestedMvpNormGenWl.
Set Default Goal Selector "!".

Definition mvp_n2mask (u u' : Instance.t) : list bool := map2 (fun x y => negb (x == y)) u u'.

Section Gen4.
Context (lk : kername -> option global_decl) {nfl : mvp_nfl} {orc : mvp_orc}.

(** The lift push [tUp _ _ (tInd i u args)] towards [tInd i u' args'],
    then the old unfolding if the push is not yet the target. *)
Definition mvp_n2upind (tgt a : term) : option mvp_nc2 :=
  match tgt, a with
  | tInd i _ _, tUp _ _ (tInd i' u _) =>
    if i == i' then
      match tgt with
      | tInd _ u' _ =>
        let mi := mvp_n2mask u u' in
        match mvp_nupind lk mi a with
        | Some r =>
          if r == tgt then Some (nc2_old (nc_upind mi)) else
          option_map (mvp_n2seq (nc2_old (nc_upind mi))) (mvp_n2unf lk tgt r)
        | None => None
        end
      | _ => None
      end
    else None
  | _, _ => None
  end.

Fixpoint mvp_n2unf4 (tgt a : term) {struct tgt} : option mvp_nc2 :=
  let cong (a : term) :=
    match tgt, a with
    | tUp s s' T, tUp s0 s0' A =>
      if (s == s0) && (s' == s0') then option_map (mvp_n2wrap nc2_up) (mvp_n2unf4 T A) else None
    | tProd _ _ _ T U, tProd _ _ _ A B =>
      match mvp_n2unf4 T A, mvp_n2unf4 U B with
      | Some c1, Some c2 => Some (mvp_n2seq (mvp_n2wrap nc2_pdom c1) (mvp_n2wrap nc2_cod c2))
      | _, _ => None
      end
    | tApp _ _ _ _ _ F X, tApp _ _ _ _ _ f x =>
      match mvp_n2unf4 F f, mvp_n2unf4 X x with
      | Some c1, Some c2 => Some (mvp_n2seq (mvp_n2wrap nc2_fun c1) (mvp_n2wrap nc2_arg c2))
      | _, _ => None
      end
    | tInd i u targs, tInd i' u' aargs =>
      let fix go n ts xs :=
        match ts, xs with
        | [], [] => Some mvp_n2id
        | T :: ts, x :: xs =>
          match mvp_n2unf4 T x, go (S n) ts xs with
          | Some c1, Some c2 => Some (mvp_n2seq (mvp_n2wrap (nc2_ind n) c1) c2)
          | _, _ => None
          end
        | _, _ => None
        end in
      if (i == i') && (u == u') then go 0 targs aargs else None
    | tInd _ _ _, tUp _ _ (tInd _ _ _) => mvp_n2upind tgt a
    | _, _ => None
    end in
  if a == tgt then Some mvp_n2id else
  match cong a with
  | Some c => Some c
  | None =>
    match a with
    | tConst _ _ =>
      match mvp_ndelta lk a with
      | Some r => if r == tgt then Some (nc2_old nc_delta) else option_map (mvp_n2seq (nc2_old nc_delta)) (cong r)
      | None => None
      end
    | _ => match tgt with tUp _ _ T => mvp_n2unf4 T a | _ => None end
    end
  end.

(** Run 93 (Q2): a tolerant variant.  The node's codomain and the
    lambda's may also differ by sort annotations (binder sorts, [tSort]
    levels), which [mvp_lrel] compares through the oracle, not
    syntactically; so here only the constants facing a non-constant of
    [tgt] are unfolded, other mismatches are left to [mvp_lrel]. *)
Fixpoint mvp_n2unfp4 (tgt a : term) {struct tgt} : mvp_nc2 :=
  let cong (a : term) :=
    match tgt, a with
    | tUp _ _ T, tUp _ _ A => mvp_n2wrap nc2_up (mvp_n2unfp4 T A)
    | tProd _ _ _ T U, tProd _ _ _ A B =>
      mvp_n2seq (mvp_n2wrap nc2_pdom (mvp_n2unfp4 T A)) (mvp_n2wrap nc2_cod (mvp_n2unfp4 U B))
    | tApp _ _ _ _ _ F X, tApp _ _ _ _ _ f x =>
      mvp_n2seq (mvp_n2wrap nc2_fun (mvp_n2unfp4 F f)) (mvp_n2wrap nc2_arg (mvp_n2unfp4 X x))
    | tInd i u targs, tInd i' u' aargs =>
      let fix go n ts xs :=
        match ts, xs with
        | T :: ts, x :: xs => mvp_n2seq (mvp_n2wrap (nc2_ind n) (mvp_n2unfp4 T x)) (go (S n) ts xs)
        | _, _ => mvp_n2id
        end in
      if i == i' then go 0 targs aargs else mvp_n2id
    | tInd _ _ _, tUp _ _ (tInd _ _ _) => match mvp_n2upind tgt a with Some c => c | None => mvp_n2id end
    | _, _ => mvp_n2id
    end in
  if a == tgt then mvp_n2id else
  match a, tgt with
  | tConst _ _, tConst _ _ => mvp_n2id
  | tConst _ _, _ =>
    match mvp_ndelta lk a with
    | Some r => mvp_n2seq (nc2_old nc_delta) (cong r)
    | None => mvp_n2id
    end
  | _, _ => cong a
  end.

(** The head redex of [r] (under lifts and applications), with its
    lambda annotations unfolded towards the node's, then β. *)
Fixpoint mvp_n2dann4 (r : term) : option mvp_nc2 :=
  match r with
  | tUp _ _ a => option_map nc2_up (mvp_n2dann4 a)
  | tApp na sA sB A B f a =>
    match f with
    | tLambda _ _ _ A' B' _ =>
      let ca := match mvp_n2unf4 A A' with Some c => c | None => mvp_n2unfp4 A A' end in
      let cb := match mvp_n2unf4 B B' with Some c => c | None => mvp_n2unfp4 B B' end in
      if mvp_n2isid ca && mvp_n2isid cb then None else
      Some (mvp_n2seq (mvp_n2wrap nc2_fun (mvp_n2seq (mvp_n2wrap nc2_ldom ca) (mvp_n2wrap nc2_lcod cb))) nc2_beta2)
    | _ => option_map nc2_fun (mvp_n2dann4 f)
    end
  | _ => None
  end.

(** The fix-up after a reduct: zeta (run 92) else the annotation step. *)
Definition mvp_n2fix4 (r : term) : option mvp_nc2 :=
  match mvp_n2zeta r with Some z => Some z | None => mvp_n2dann4 r end.
(** The conversion certificate proposer: [a] towards [tgt]. *)
Definition mvp_c6gen (tgt a : term) : mvp_nc2 :=
  match mvp_n2unf4 tgt a with Some c => c | None => mvp_n2unfp4 tgt a end.
End Gen4.

(** The fix-up entries for the fields of the keys of [T] (as
    [mvp_ngen2z_ents], with [mvp_n2fix4] and a progress check). *)
Definition mvp_ngen2f4_ents {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  (Σ : global_declarations) (target : kername) (ks : list kername) (T : mvp_btab) : list (term × mvp_nc2) :=
  let lk := lookup_global Σ in
  flat_map (fun k =>
   match mvp_container Σ k with
   | Some cmd => flat_map (fun b => flat_map (fun c =>
        let Tc := List.rev c.(cstr_args) in
        flat_map (fun p => let '(q, d) := p in
           let t := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
           if (match mvp_beta target t with Some _ => true | None => false end) then [] else
           let cb := match mvp_ft2cert t with Some c => c | None =>
                       nc2_old (match mvp_ftcert t with Some c => c | None => nc_id end) end in
           match mvp_nred2 lk (nfl := mvp_ft_nfl) cb t with
           | Some r =>
             match mvp_n2fix4 lk r with
             | Some z =>
               let c1 := nc2_seq cb z in
               match mvp_nred2 lk (nfl := mvp_ft_nfl) c1 t with
               | Some _ =>
                 let c2 := mvp_n2round lk (nfl := mvp_ft_nfl) target ks
                             (mvp_n2round lk (nfl := mvp_ft_nfl) target ks c1 t) t in
                 match mvp_nred2 lk (nfl := mvp_ft_nfl) c2 t with
                 | Some r2 => if r2 == r then [] else [(t, c2)]
                 | None => []
                 end
               | None => []
               end
             | None => []
             end
           | None => []
           end)
        (combine (seq 0 #|Tc|) Tc)) b.(ind_ctors)) cmd.(ind_bodies)
   | None => [] end) (mvp_bkeys T).

(** Iterated fix-up rounds ([nr] rounds, untrusted). *)
Fixpoint mvp_ft2f4_rounds {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (nr : nat) (sb : bool)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (f : mvp_ftab2) : mvp_ftab2 :=
  match nr with
  | 0 => f
  | S nr =>
    let T := mvp_btab_bixk_n3 (ft2 := f) sb Σ kn target md in
    match mvp_ngen2f4_ents (ft2 := f) Σ target ks T with
    | [] => f
    | z => mvp_ft2f4_rounds nr sb ks Σ kn target md (mvp_ft2_of_list (List.app z (@mvp_ftl2 f)))
    end
  end.

Definition mvp_ngen_copy_ft2nfr4_ks {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (nr : nat) (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ft2f4_rounds nr sb ks Σ kn target md (mvp_ngen_copy_ft2n_ks sb wl ks Σ kn target md).


Module NestedMvpBornKb.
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
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStripC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix MetaRocq.SetModel.Nested.NestedMvpBetaChain MetaRocq.SetModel.Nested.Pipeline.NestedMvpNorm2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen3 MetaRocq.SetModel.Nested.NestedMvpUpInd.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip.NestedMvpNormGenCopy MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.NestedMvpNormGenWl.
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
End NestedMvpBornKb.
