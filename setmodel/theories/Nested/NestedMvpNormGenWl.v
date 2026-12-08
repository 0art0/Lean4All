(** * Run 90 (decision D89-1: whitelist): certificate coverage of born copy fields

    Run 88 ([NestedMvpNormGenCopy]) generates certificates only for the
    key-specialised copy fields whose head is a λ: with every field the
    generator timed out on the real environment.  The remaining failing copy
    fields of the real environment have a constant head ([conv_branches],
    [is_irrelevant], [on_def_type], ...) whose unfolding ([nc_delta]) and the
    following β steps expose the recursive or container occurrence.

    This file widens the head filter to a decidable WHITELIST: a field gets
    a generated certificate when its head is a λ, an arity lift [tUpA], a match (all under lifts [tUp]), or a
    constant whose short name is in the list [wl].  The table is built over
    the switched born table of run 89 ([mvp_btab_bixk_s2]) in three explicit
    rounds (no iteration bound); a round only generates entries for the keys
    that the previous table did not have (the entries of a key depend only on
    the key and the environment).

    Like [NestedMvpNormGen] and [NestedMvpNormGenCopy], nothing here is
    trusted or proved: the table is replayed by the certified reducer
    [mvp_nred] inside [mvp_fix_red], and a wrong certificate fails its replay
    and leaves the field as before.  The born compile at the table is
    literally [mvp_bshare_bixk_s2] at [ft := mvp_ngen_copy_ft_wl ..]
    ([mvp_bshare_bixk_wl_eq]), so every lemma parametric in [ft] applies. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpNorm
  NestedMvpNormGen NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxK NestedMvpBornIxW
  NestedMvpNormGenCopy NestedMvpBornStrip NestedMvpBornStripC.

(** The default whitelist (the constant heads of the failing copy fields of
    the real environment, run 89 skeletons). *)
Definition mvp_wl_default : list ident :=
  ["conv_branches"; "is_irrelevant"; "on_def_type"; "on_def_body"; "on_obligation";
   (* run 90 additions (heads of the remaining failing fields) *)
   "is_relevant"; "conv_mfixpoint"; "conv_mfixpoint_up"; "conv_predicate"].

(** The head filter (under lifts): a λ, an arity lift, a match, or a
    whitelisted constant. *)
Fixpoint mvp_ncp_hdwl (wl : list ident) (t : term) : bool :=
  match t with
  | tUp _ _ a => mvp_ncp_hdwl wl a
  | _ => match mvp_head t with
    | tLambda _ _ _ _ _ _ | tUpA _ _ _ | tCase _ _ _ _ => true
    | tConst k _ => existsb (fun x => eqb x k.2) wl
    | _ => false
    end
  end.

(** The candidate entries for the fixed copy fields of the keys of [T] that
    are not in [old]. *)
Definition mvp_ngen_copy_ents_wl (wl : list ident) (Σ : global_declarations) (target : kername)
  (ks : list kername) (old : list mvp_key) (T : mvp_btab) : list (term × mvp_nc) :=
  flat_map (fun k => if existsb (fun k' => k == k') old then [] else
   match mvp_container Σ k with
   | Some cmd => flat_map (fun b => flat_map (fun c =>
        let Tc := List.rev c.(cstr_args) in
        flat_map (fun p => let '(q, d) := p in
           let t := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
           if (match mvp_beta target t with Some _ => true | None => false end) || negb (mvp_ncp_hdwl wl t)
           then [] else
           match mvp_ngen_full (lookup_global Σ) (nfl := mvp_nfl_on) target ks t with
           | nc_id => [] | cc => [(t, cc)] end)
        (combine (seq 0 #|Tc|) Tc)) b.(ind_ctors)) cmd.(ind_bodies)
   | None => [] end) (mvp_bkeys T).

(** The three rounds over the switched born table, with the constants [ks]
    the generator may unfold. *)
Definition mvp_ngen_copy_ft_wl_ks {hxf : mvp_hxf} (sb : bool) (wl : list ident) (ks : list kername)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab :=
  let T0 := mvp_btab_bixk_s2 (ft := mvp_ft_nil) sb Σ kn target md in
  let e1 := mvp_ngen_copy_ents_wl wl Σ target ks [] T0 in
  let T1 := mvp_btab_bixk_s2 (ft := mvp_ft_of_list e1) sb Σ kn target md in
  let e2 := List.app (mvp_ngen_copy_ents_wl wl Σ target ks (mvp_bkeys T0) T1) e1 in
  let T2 := mvp_btab_bixk_s2 (ft := mvp_ft_of_list e2) sb Σ kn target md in
  mvp_ft_of_list (List.app (mvp_ngen_copy_ents_wl wl Σ target ks (mvp_bkeys T0 ++ mvp_bkeys T1) T2) e2).

(** At every constant of the environment (newest first, as [mvp_ngen_full]
    expects). *)
Definition mvp_ngen_copy_ft_wl {hxf : mvp_hxf} (sb : bool) (wl : list ident)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab :=
  mvp_ngen_copy_ft_wl_ks sb wl (mvp_env_consts Σ) Σ kn target md.

(** The born compile (switched, run 89) at the whitelist table. *)
Definition mvp_bshare_bixk_wl {orc : mvp_orc} {hxf : mvp_hxf} (sb : bool) (wl : list ident)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  mvp_bshare_bixk_s2 (ft := mvp_ngen_copy_ft_wl sb wl Σ kn target md) sb Σ kn target md.

Lemma mvp_bshare_bixk_wl_eq {orc : mvp_orc} {hxf : mvp_hxf} sb wl Σ kn target md :
  mvp_bshare_bixk_wl sb wl Σ kn target md =
  @mvp_bshare_bixk_s2 orc hxf (mvp_ngen_copy_ft_wl sb wl Σ kn target md) sb Σ kn target md.
Proof. reflexivity. Qed.
