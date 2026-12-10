(** * Run 93 (D92-1): UNTRUSTED generator for the annotation steps

    A β-redex [tApp na sA sB A B (tLambda na' s s2 A' B' b) a] whose lambda
    annotations [A'], [B'] differ from the node's [A], [B] by delta (e.g. the
    constant [context] against its unfolding [list context_decl]) is
    rejected by [mvp_nbeta2] (lifts only).  The certificates [nc2_ldom] /
    [nc2_lcod] / [nc2_pdom] of [NestedMvpNorm2] convert the lambda's
    annotations first (sound by [conv_Lambda] / [conv_Prod] in
    [mvp_nred2_sound]); here we only search for them: [mvp_n2unf tgt a]
    delta-unfolds the constants of [a] (structurally, at most once per
    position of [tgt]) until it is [tgt] up to outer lifts.  Every entry is
    replayed by the sound [mvp_nred2]; a wrong one just falls back. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpInfer NestedMvpIContainer
  NestedMvpNorm NestedMvpNormGen NestedMvpShare NestedMvpBorn NestedMvpBornIxK NestedMvpBornChecks NestedMvpBornIx NestedMvpBornIxW NestedMvpBornStrip NestedMvpBornStripC NestedMvpBornFix NestedMvpBetaChain NestedMvpNorm2
  NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip.NestedMvpNormGenCopy MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.NestedMvpNormGenWl.
Set Default Goal Selector "!".

Section Gen3.
Context (lk : kername -> option global_decl) {nfl : mvp_nfl} {orc : mvp_orc}.

(** Unfold constants of [a] towards [tgt]. *)
Fixpoint mvp_n2unf (tgt a : term) {struct tgt} : option mvp_nc2 :=
  let cong (a : term) :=
    match tgt, a with
    | tUp s s' T, tUp s0 s0' A =>
      if (s == s0) && (s' == s0') then option_map (mvp_n2wrap nc2_up) (mvp_n2unf T A) else None
    | tProd _ _ _ T U, tProd _ _ _ A B =>
      match mvp_n2unf T A, mvp_n2unf U B with
      | Some c1, Some c2 => Some (mvp_n2seq (mvp_n2wrap nc2_pdom c1) (mvp_n2wrap nc2_cod c2))
      | _, _ => None
      end
    | tApp _ _ _ _ _ F X, tApp _ _ _ _ _ f x =>
      match mvp_n2unf F f, mvp_n2unf X x with
      | Some c1, Some c2 => Some (mvp_n2seq (mvp_n2wrap nc2_fun c1) (mvp_n2wrap nc2_arg c2))
      | _, _ => None
      end
    | tInd i u targs, tInd i' u' aargs =>
      let fix go n ts xs :=
        match ts, xs with
        | [], [] => Some mvp_n2id
        | T :: ts, x :: xs =>
          match mvp_n2unf T x, go (S n) ts xs with
          | Some c1, Some c2 => Some (mvp_n2seq (mvp_n2wrap (nc2_ind n) c1) c2)
          | _, _ => None
          end
        | _, _ => None
        end in
      if (i == i') && (u == u') then go 0 targs aargs else None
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
    | _ => match tgt with tUp _ _ T => mvp_n2unf T a | _ => None end
    end
  end.

(** Run 93 (Q2): a tolerant variant.  The node's codomain and the
    lambda's may also differ by sort annotations (binder sorts, [tSort]
    levels), which [mvp_lrel] compares through the oracle, not
    syntactically; so here only the constants facing a non-constant of
    [tgt] are unfolded, other mismatches are left to [mvp_lrel]. *)
Fixpoint mvp_n2unfp (tgt a : term) {struct tgt} : mvp_nc2 :=
  let cong (a : term) :=
    match tgt, a with
    | tUp _ _ T, tUp _ _ A => mvp_n2wrap nc2_up (mvp_n2unfp T A)
    | tProd _ _ _ T U, tProd _ _ _ A B =>
      mvp_n2seq (mvp_n2wrap nc2_pdom (mvp_n2unfp T A)) (mvp_n2wrap nc2_cod (mvp_n2unfp U B))
    | tApp _ _ _ _ _ F X, tApp _ _ _ _ _ f x =>
      mvp_n2seq (mvp_n2wrap nc2_fun (mvp_n2unfp F f)) (mvp_n2wrap nc2_arg (mvp_n2unfp X x))
    | tInd i u targs, tInd i' u' aargs =>
      let fix go n ts xs :=
        match ts, xs with
        | T :: ts, x :: xs => mvp_n2seq (mvp_n2wrap (nc2_ind n) (mvp_n2unfp T x)) (go (S n) ts xs)
        | _, _ => mvp_n2id
        end in
      if i == i' then go 0 targs aargs else mvp_n2id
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
Fixpoint mvp_n2dann (r : term) : option mvp_nc2 :=
  match r with
  | tUp _ _ a => option_map nc2_up (mvp_n2dann a)
  | tApp na sA sB A B f a =>
    match f with
    | tLambda _ _ _ A' B' _ =>
      let ca := match mvp_n2unf A A' with Some c => c | None => mvp_n2unfp A A' end in
      let cb := match mvp_n2unf B B' with Some c => c | None => mvp_n2unfp B B' end in
      if mvp_n2isid ca && mvp_n2isid cb then None else
      Some (mvp_n2seq (mvp_n2wrap nc2_fun (mvp_n2seq (mvp_n2wrap nc2_ldom ca) (mvp_n2wrap nc2_lcod cb))) nc2_beta2)
    | _ => option_map nc2_fun (mvp_n2dann f)
    end
  | _ => None
  end.

(** The fix-up after a reduct: zeta (run 92) else the annotation step. *)
Definition mvp_n2fix (r : term) : option mvp_nc2 :=
  match mvp_n2zeta r with Some z => Some z | None => mvp_n2dann r end.
End Gen3.

(** The fix-up entries for the fields of the keys of [T] (as
    [mvp_ngen2z_ents], with [mvp_n2fix] and a progress check). *)
Definition mvp_ngen2f_ents {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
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
             match mvp_n2fix lk r with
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
Fixpoint mvp_ft2f_rounds {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (nr : nat) (sb : bool)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (f : mvp_ftab2) : mvp_ftab2 :=
  match nr with
  | 0 => f
  | S nr =>
    let T := mvp_btab_bixk_n3 (ft2 := f) sb Σ kn target md in
    match mvp_ngen2f_ents (ft2 := f) Σ target ks T with
    | [] => f
    | z => mvp_ft2f_rounds nr sb ks Σ kn target md (mvp_ft2_of_list (List.app z (@mvp_ftl2 f)))
    end
  end.

Definition mvp_ngen_copy_ft2nfr_ks {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (nr : nat) (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ft2f_rounds nr sb ks Σ kn target md (mvp_ngen_copy_ft2n_ks sb wl ks Σ kn target md).

Definition mvp_bshare_bixk_wlnf_ks {orc : mvp_orc} {hxf : mvp_hxf} (nr : nat) (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let ft := mvp_ngen_copy_ft_wln_ks sb wl ks Σ kn target md in
  mvp_bshare_bixk_n3 (ft := ft) (ft2 := mvp_ngen_copy_ft2nfr_ks (ft := ft) nr sb wl ks Σ kn target md) sb Σ kn target md.
