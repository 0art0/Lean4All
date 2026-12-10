(** * Run 92 (D91-1): an UNTRUSTED generator for the oracle β certificates

    Builds the second certificate table [mvp_ftab2] of [NestedMvpBornBeta2]:
    for every candidate fixed field of the born table (the run 90 whitelist
    filter), the run 90 certificate (if any) followed by rounds of
    (oracle β walk [mvp_ngen2], run 16 generator on the reduct).  Nothing
    here is trusted: every entry is replayed by the sound [mvp_nred2] in
    [mvp_hit_b2], and a wrong entry just falls back to the old reduct. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpInfer NestedMvpIContainer
  NestedMvpNorm NestedMvpNormGen NestedMvpShare NestedMvpBorn NestedMvpBornIxK NestedMvpBornChecks NestedMvpBornIx NestedMvpBornIxW NestedMvpBornStrip NestedMvpBornStripC NestedMvpBornFix NestedMvpBetaChain NestedMvpNorm2
  NestedMvpBornBeta2.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip.NestedMvpNormGenCopy MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.NestedMvpNormGenWl.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition mvp_n2id : mvp_nc2 := nc2_old nc_id.
Definition mvp_n2isid (c : mvp_nc2) : bool := match c with nc2_old nc_id => true | _ => false end.
Definition mvp_n2seq (c1 c2 : mvp_nc2) : mvp_nc2 :=
  if mvp_n2isid c1 then c2 else if mvp_n2isid c2 then c1 else nc2_seq c1 c2.

Section Gen2.
Context (lk : kername -> option global_decl) {nfl : mvp_nfl} {orc : mvp_orc}.

Definition mvp_n2wrap (k : mvp_nc2 -> mvp_nc2) (c : mvp_nc2) : mvp_nc2 :=
  if mvp_n2isid c then mvp_n2id else k c.

Definition mvp_n2ok (c : mvp_nc2) (t : term) : mvp_nc2 :=
  match mvp_nred2 lk c t with Some _ => c | None => mvp_n2id end.

(** Alignment of [a] with [tgt] by folds of monomorphic constants. *)
Fixpoint mvp_n2align (tgt : term) (a : term) {struct tgt} : option mvp_nc2 :=
  if a == tgt then Some mvp_n2id else
  match tgt, a with
  | tConst kc [], _ =>
    match mvp_nfold lk kc a with Some _ => Some (nc2_fold kc) | None => None end
  | tUp s s' T, tUp s0 s0' A =>
    if (s == s0) && (s' == s0') then option_map (mvp_n2wrap nc2_up) (mvp_n2align T A) else None
  | tApp _ _ _ _ _ F X, tApp _ _ _ _ _ f x =>
    match mvp_n2align F f, mvp_n2align X x with
    | Some c1, Some c2 => Some (mvp_n2seq (mvp_n2wrap nc2_fun c1) (mvp_n2wrap nc2_arg c2))
    | _, _ => None
    end
  | tInd i u targs, tInd i' u' aargs =>
    let fix go n ts xs :=
      match ts, xs with
      | [], [] => Some mvp_n2id
      | T :: ts, x :: xs =>
        match mvp_n2align T x, go (S n) ts xs with
        | Some c1, Some c2 => Some (mvp_n2seq (mvp_n2wrap (nc2_ind n) c1) c2)
        | _, _ => None
        end
      | _, _ => None
      end in
    if (i == i') && (u == u') then go 0 targs aargs else None
  | _, _ => None
  end.

(** ι after aligning the constructor's parameters with the predicate's. *)
Definition mvp_n2iota (t : term) : option mvp_nc2 :=
  match t with
  | tCase ci p (tConstruct i k u args) brs =>
    let fix go n ts xs :=
      match ts, xs with
      | T :: ts, x :: xs =>
        match mvp_n2align T x, go (S n) ts xs with
        | Some c1, Some c2 => Some (mvp_n2seq (mvp_n2wrap (nc2_cstr n) c1) c2)
        | _, _ => None
        end
      | _, _ => Some mvp_n2id
      end in
    match go 0 p.(pparams) args with
    | Some c =>
      let c' := mvp_n2seq (mvp_n2wrap nc2_scrut c) (nc2_old nc_iota) in
      match mvp_nred2 lk c' t with Some _ => Some c' | None => None end
    | None => None
    end
  | _ => None
  end.

(** One oracle β walk: congruence into the subterms, then a top β step. *)
Fixpoint mvp_ngen2 (t : term) : mvp_nc2 :=
  match t with
  | tApp na sA sB A B f a =>
    let c0 := mvp_n2ok (mvp_n2seq (mvp_n2wrap nc2_fun (mvp_ngen2 f)) (mvp_n2wrap nc2_arg (mvp_ngen2 a))) t in
    match mvp_nred2 lk c0 t with
    | Some t1 => match mvp_nbeta2 t1 with Some _ => mvp_n2seq c0 nc2_beta2 | None => c0 end
    | None => mvp_n2id
    end
  | tLambda _ _ _ _ _ b => mvp_n2wrap nc2_lam (mvp_ngen2 b)
  | tProd _ _ _ _ B => mvp_n2wrap nc2_cod (mvp_ngen2 B)
  | tUp _ _ A => mvp_n2wrap nc2_up (mvp_ngen2 A)
  | tCase _ _ c _ =>
    let c0 := mvp_n2ok (mvp_n2wrap nc2_scrut (mvp_ngen2 c)) t in
    match mvp_nred2 lk c0 t with
    | Some t1 => match mvp_n2iota t1 with Some ci => mvp_n2seq c0 ci | None => c0 end
    | None => mvp_n2id
    end
  | tInd _ _ args =>
    let fix go n args :=
      match args with
      | [] => mvp_n2id
      | a :: args => mvp_n2seq (mvp_n2wrap (nc2_ind n) (mvp_ngen2 a)) (go (S n) args)
      end in
    mvp_n2ok (go 0 args) t
  | _ => mvp_n2id
  end.

(** A round after [c]: the β walk on the reduct, then the run 16 generator. *)
Definition mvp_n2round (target : kername) (ks : list kername) (c : mvp_nc2) (t : term) : mvp_nc2 :=
  match mvp_nred2 lk c t with
  | None => c
  | Some r =>
    let c1 := mvp_n2seq c (mvp_ngen2 r) in
    match mvp_nred2 lk c1 t with
    | None => c
    | Some r1 =>
      let c2 := mvp_n2seq c1 (nc2_old (mvp_ngen_full lk (nfl := nfl) target ks r1)) in
      match mvp_nred2 lk c2 t with Some _ => c2 | None => c1 end
    end
  end.
End Gen2.

(** The entries for the candidate fields of the keys of [T], after the run 90
    certificates of [ft]. *)
Definition mvp_ngen2_ents {orc : mvp_orc} {ft : mvp_ftab} (wl : list ident) (Σ : global_declarations)
  (target : kername) (ks : list kername) (T : mvp_btab) : list (term × mvp_nc2) :=
  let lk := lookup_global Σ in
  flat_map (fun k =>
   match mvp_container Σ k with
   | Some cmd => flat_map (fun b => flat_map (fun c =>
        let Tc := List.rev c.(cstr_args) in
        flat_map (fun p => let '(q, d) := p in
           let t := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
           if (match mvp_beta target t with Some _ => true | None => false end) || negb (mvp_ncp_hdwl wl t)
           then [] else
           let c0 := nc2_old (match mvp_ftcert t with Some c => c | None => nc_id end) in
           let c := mvp_n2round lk (nfl := mvp_nfl_on) target ks
                      (mvp_n2round lk (nfl := mvp_nfl_on) target ks
                        (mvp_n2round lk (nfl := mvp_nfl_on) target ks c0 t) t) t in
           if mvp_nred2 lk (nfl := mvp_nfl_on) c t == mvp_nred2 lk (nfl := mvp_nfl_on) c0 t then [] else [(t, c)])
        (combine (seq 0 #|Tc|) Tc)) b.(ind_ctors)) cmd.(ind_bodies)
   | None => [] end) (mvp_bkeys T).

Definition mvp_ft2_of_list (l : list (term × mvp_nc2)) : mvp_ftab2 := {| mvp_ftl2 := l ; mvp_ftk := false |}.
(** The same table with the mode flag [kb] (run 120). *)
Definition mvp_ft2_of_list_k (kb : bool) (l : list (term × mvp_nc2)) : mvp_ftab2 := {| mvp_ftl2 := l ; mvp_ftk := kb |}.

(** Two rounds over the new born table (the first over the run 91 table). *)
Definition mvp_ngen_copy_ft2_ks {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab2 :=
  let T0 := mvp_btab_bixk_b3 (ft2 := mvp_ft2_nil) sb Σ kn target md in
  let e1 := mvp_ngen2_ents wl Σ target ks T0 in
  let T1 := mvp_btab_bixk_b3 (ft2 := mvp_ft2_of_list e1) sb Σ kn target md in
  mvp_ft2_of_list (List.app (mvp_ngen2_ents wl Σ target ks T1) e1).

(** The born compile at both generated tables. *)
Definition mvp_bshare_bixk_wlb_ks {orc : mvp_orc} {hxf : mvp_hxf} (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let ft := mvp_ngen_copy_ft_wl3_ks sb wl ks Σ kn target md in
  mvp_bshare_bixk_b3 (ft := ft) (ft2 := mvp_ngen_copy_ft2_ks (ft := ft) sb wl ks Σ kn target md) sb Σ kn target md.

Definition mvp_bshare_bixk_wlb {orc : mvp_orc} {hxf : mvp_hxf} (sb : bool) (wl : list ident)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  mvp_bshare_bixk_wlb_ks sb wl (mvp_env_consts Σ) Σ kn target md.
