(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpNorm.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStripC.

Module NestedMvpNormGenWl.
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
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Import MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStripC.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip.NestedMvpNormGenCopy.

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
End NestedMvpNormGenWl.

(* ---- run 212: host file NestedMvpBornFix.v ---- *)
(** * Run 91 (decision D90-3): the born table walk iterated until the table stops growing

    The switched born walk of run 89 ([mvp_bixk_pass_s2]) walks the
    environment ONCE, newest first, and steps the keys of a container [c]
    only at the position of [c].  A key born later for a container that
    was already passed (on the real environment: a [sigT] key born while
    stepping a [sigT] key) is never stepped, so its copies are never
    created and the fields that refer to it point past the end of the copy
    list.

    This file restates the walk so that it returns the keys it did not
    step ([mvp_bixk_pass_s3]: its table is literally the old pass,
    [mvp_bixk_pass_s3_fst]) and iterates the pass on those keys
    ([mvp_bixk_iter_s3]) until the leftover is empty or a pass adds no
    entry.  The iteration is a structural recursion on a copy of the
    environment (one extra pass per declaration at most): there is no fuel
    parameter.  Sufficiency of the passes is not assumed anywhere: closure
    is the decidable check [mvp_bixk_closedb_s2] applied to the new table,
    which is the property the born theorems consume.

    The first pass is the old table ([mvp_btab_bixk_s3_eq]), the new table
    extends it ([mvp_btab_bixk_s3_ext]), and with an empty leftover the two
    tables coincide ([mvp_btab_bixk_s3_nil]).  The compile over the new
    table ([mvp_bshare_bixk_s3]) is the run 89 compile with only the table
    changed (the copy list is parametric in the table), and the whitelist
    certificate generator of run 90 is restated over the new table
    ([mvp_ngen_copy_ft_wl3_ks], untrusted, replayed by [mvp_nred]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpNorm
  NestedMvpNormGen NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIx NestedMvpBornIxK NestedMvpBornIxW
  NestedMvpBornStrip NestedMvpBornStripC.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip.NestedMvpNormGenCopy NestedMvpBornFix.NestedMvpNormGenWl.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** ** Table extension *)
Definition mvp_bext (T T' : mvp_btab) : Prop := exists l, T' = T ++ l.

Lemma mvp_bext_refl T : mvp_bext T T.
Proof. exists []. by rw app_nil_r. Qed.

Lemma mvp_bext_trans T1 T2 T3 : mvp_bext T1 T2 -> mvp_bext T2 T3 -> mvp_bext T1 T3.
Proof. move=> [l1 ->] [l2 ->]. exists (l1 ++ l2). by rw app_assoc. Qed.

Lemma mvp_badd_key_ext k bs T : mvp_bext T (mvp_badd_key k bs T).
Proof. rw /mvp_badd_key. destruct existsb; [apply mvp_bext_refl|by exists [(k, bs)]]. Qed.

Section Ext.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Lemma mvp_bixk_norm_ext d cty t : forall T, mvp_bext T (mvp_bixk_norm Σ target md T d cty t).1.
Proof.
  induction t using term_forall_list_ind; intros T0; cbn -[mvp_bix_key mvp_bcontainer mvp_badd_key mvp_born_ref]; try apply mvp_bext_refl.
  set go := fix go (T1 : mvp_btab) (l : list term) {struct l} : mvp_btab * list term := _.
  assert (hgo : forall l, All (fun t => forall T, mvp_bext T (mvp_bixk_norm Σ target md T d cty t).1) l ->
    forall T1, mvp_bext T1 (go T1 l).1).
  { induction 1 as [|a l ha hl IHl]; intros T1; [apply mvp_bext_refl|].
    cbn. eapply mvp_bext_trans; [apply ha|apply IHl]. }
  lazymatch goal with |- context [mvp_bix_key ?a ?b ?c ?d ?e] =>
    destruct (mvp_bix_key a b c d e) as [[[[[ind' k'] cs] bs] mvs]|]; [|exact (hgo _ X T0)] end.
  lazymatch goal with |- context [mvp_bcontainer ?a ?b] => destruct (mvp_bcontainer a b) as [[c ?]|]; [|apply mvp_bext_refl] end.
  cbn -[mvp_badd_key]. eapply mvp_bext_trans; [apply (hgo _ X T0)|apply mvp_badd_key_ext].
Qed.

Lemma mvp_bixk_norms_ext d cty l : forall T, mvp_bext T (mvp_bixk_norms Σ target md T d cty l).1.
Proof.
  induction l as [|a l IHl]; intros T; [apply mvp_bext_refl|].
  cbn. eapply mvp_bext_trans; [apply mvp_bixk_norm_ext|apply IHl].
Qed.

Lemma mvp_bixk_field_ext T d cty t r :
  mvp_bixk_field Σ target md T d cty t = Some r -> mvp_bext T r.1.1.1.
Proof.
  rw /mvp_bixk_field. destruct no_ind_occ => //. destruct t => //.
  destruct (_ == target) => //.
  lazymatch goal with |- context [mvp_bix_key ?a ?b ?c ?d ?e] =>
    destruct (mvp_bix_key a b c d e) as [[[[[ind' k'] cs] bs] mvs]|] => // end.
  lazymatch goal with |- context [mvp_bcontainer ?a ?b] => destruct (mvp_bcontainer a b) as [[c ?]|] => // end.
  move=> [<-] /=.
  eapply mvp_bext_trans; [apply mvp_bixk_norms_ext|apply mvp_badd_key_ext].
Qed.

Context (sb : bool).

Lemma mvp_bixk_fields_s2_ext C cmd k kc Tc q F : forall T,
  mvp_bext T (mvp_bixk_fields_s2 sb Σ target md T C cmd k kc Tc q F).
Proof.
  induction F as [|dc F IHF] in q |- *; intros T; [apply mvp_bext_refl|].
  cbn. eapply mvp_bext_trans; [|apply IHF].
  rw /mvp_bixk_at_s2. destruct mvp_classify; try apply mvp_bext_refl.
  destruct mvp_bixk_field eqn:e; [exact (mvp_bixk_field_ext _ _ _ _ _ e)|apply mvp_bext_refl].
Qed.

Lemma mvp_bixk_step_s2_ext T k : mvp_bext T (mvp_bixk_step_s2 sb Σ target md T k).
Proof.
  rw /mvp_bixk_step_s2. destruct mvp_container as [cmd|]; [|apply mvp_bext_refl].
  set kc := mvp_bcaps T k. clearbody kc.
  generalize (ind_bodies cmd). intros bs. revert T. induction bs as [|b bs IHb]; intros T; [apply mvp_bext_refl|].
  cbn. eapply mvp_bext_trans; [|apply IHb].
  generalize (ind_ctors b). intros cs. revert T. induction cs as [|c cs IHc]; intros T; [apply mvp_bext_refl|].
  cbn. eapply mvp_bext_trans; [|apply IHc]. apply mvp_bixk_fields_s2_ext.
Qed.

Lemma mvp_bixk_steps_s2_ext ks : forall T, mvp_bext T (fold_left (mvp_bixk_step_s2 sb Σ target md) ks T).
Proof.
  induction ks as [|k ks IH]; intros T; [apply mvp_bext_refl|].
  cbn. eapply mvp_bext_trans; [apply mvp_bixk_step_s2_ext|apply IH].
Qed.

Lemma mvp_bixk_pass_s2_ext Σr : forall T todo, mvp_bext T (mvp_bixk_pass_s2 sb Σ target md Σr T todo).
Proof.
  induction Σr as [|[c ?] Σr IH]; intros T todo; [apply mvp_bext_refl|].
  cbn. eapply mvp_bext_trans; [apply mvp_bixk_steps_s2_ext|apply IH].
Qed.
End Ext.

(** ** The pass returning its leftover, and the iteration *)
Section BornFix.
Context {hxf : mvp_hxf}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab}.

Fixpoint mvp_bixk_pass_s3 (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key)
  : mvp_btab * list mvp_key :=
  match Σr with
  | [] => (T, todo)
  | (c, _) :: Σr' =>
    let T' := fold_left (mvp_bixk_step_s2 sb Σ target md) (filter (fun k => k.1.1 == c) todo) T in
    mvp_bixk_pass_s3 Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.

Lemma mvp_bixk_pass_s3_fst Σr T todo :
  (mvp_bixk_pass_s3 Σr T todo).1 = mvp_bixk_pass_s2 sb Σ target md Σr T todo.
Proof. induction Σr as [|[c ?] Σr IH] in T, todo |- *; [reflexivity|]. cbn. apply IH. Qed.

(** One more pass on the leftover keys, while there are some and the
    table grows; the copy [Σc] of the environment is the measure. *)
Fixpoint mvp_bixk_iter_s3 (Σc : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σc, todo with
  | [], _ => T
  | _, [] => T
  | _ :: Σc', _ =>
    let r := mvp_bixk_pass_s3 Σ T todo in
    if #|r.1| =? #|T| then r.1 else mvp_bixk_iter_s3 Σc' r.1 r.2
  end.

Definition mvp_bixk_left_s3 : list mvp_key :=
  let T0 := mvp_btab_init Σ kn target md in (mvp_bixk_pass_s3 Σ T0 (mvp_bkeys T0)).2.

Definition mvp_btab_bixk_s3 : mvp_btab :=
  let T0 := mvp_btab_init Σ kn target md in
  let r := mvp_bixk_pass_s3 Σ T0 (mvp_bkeys T0) in
  mvp_bixk_iter_s3 Σ r.1 r.2.

Lemma mvp_bixk_iter_s3_ext Σc : forall T todo, mvp_bext T (mvp_bixk_iter_s3 Σc T todo).
Proof.
  induction Σc as [|? Σc IH]; intros T todo; [apply mvp_bext_refl|].
  destruct todo as [|k todo]; [apply mvp_bext_refl|]. cbn -[mvp_bixk_pass_s3].
  have h : mvp_bext T (mvp_bixk_pass_s3 Σ T (k :: todo)).1.
  { rw mvp_bixk_pass_s3_fst. apply mvp_bixk_pass_s2_ext. }
  destruct (_ =? _); [exact h|]. eapply mvp_bext_trans; [exact h|apply IH].
Qed.

(** The first pass is the run 89 table. *)
Lemma mvp_btab_bixk_s3_eq :
  mvp_btab_bixk_s3 = mvp_bixk_iter_s3 Σ (mvp_btab_bixk_s2 sb Σ kn target md) mvp_bixk_left_s3.
Proof. by rw /mvp_btab_bixk_s3 /mvp_btab_bixk_s2 /mvp_bixk_left_s3 mvp_bixk_pass_s3_fst. Qed.

(** The new table extends the run 89 table. *)
Lemma mvp_btab_bixk_s3_ext : mvp_bext (mvp_btab_bixk_s2 sb Σ kn target md) mvp_btab_bixk_s3.
Proof. rw mvp_btab_bixk_s3_eq. apply mvp_bixk_iter_s3_ext. Qed.

(** With no leftover key, the two tables coincide. *)
Lemma mvp_btab_bixk_s3_nil : mvp_bixk_left_s3 = [] -> mvp_btab_bixk_s3 = mvp_btab_bixk_s2 sb Σ kn target md.
Proof. move=> h. rw mvp_btab_bixk_s3_eq h. by destruct Σ. Qed.
End BornFix.

(** ** The compile over the iterated table *)
Definition mvp_bshare_bixk_s3 {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (sb : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let sh := mvp_share Σ kn target md in
  let T := mvp_btab_bixk_s3 sb Σ kn target md in
  let cps := mvp_copies_T_bixk_s2 sb Σ target md sh.(msh_ik) sh.(msh_keys) T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

Lemma mvp_bshare_bixk_s3_nil {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} sb Σ kn target md :
  mvp_bixk_left_s3 sb Σ kn target md = [] ->
  mvp_bshare_bixk_s3 sb Σ kn target md = mvp_bshare_bixk_s2 sb Σ kn target md.
Proof. move=> h. by rw /mvp_bshare_bixk_s3 mvp_btab_bixk_s3_nil. Qed.

(** ** The run 90 whitelist generator over the iterated table (UNTRUSTED) *)
Definition mvp_ngen_copy_ft_wl3_ks {hxf : mvp_hxf} (sb : bool) (wl : list ident) (ks : list kername)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab :=
  let T0 := mvp_btab_bixk_s3 (ft := mvp_ft_nil) sb Σ kn target md in
  let e1 := mvp_ngen_copy_ents_wl wl Σ target ks [] T0 in
  let T1 := mvp_btab_bixk_s3 (ft := mvp_ft_of_list e1) sb Σ kn target md in
  let e2 := List.app (mvp_ngen_copy_ents_wl wl Σ target ks (mvp_bkeys T0) T1) e1 in
  let T2 := mvp_btab_bixk_s3 (ft := mvp_ft_of_list e2) sb Σ kn target md in
  mvp_ft_of_list (List.app (mvp_ngen_copy_ents_wl wl Σ target ks (mvp_bkeys T0 ++ mvp_bkeys T1) T2) e2).

Definition mvp_ngen_copy_ft_wl3 {hxf : mvp_hxf} (sb : bool) (wl : list ident)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab :=
  mvp_ngen_copy_ft_wl3_ks sb wl (mvp_env_consts Σ) Σ kn target md.

Definition mvp_bshare_bixk_wl3 {orc : mvp_orc} {hxf : mvp_hxf} (sb : bool) (wl : list ident)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  mvp_bshare_bixk_s3 (ft := mvp_ngen_copy_ft_wl3 sb wl Σ kn target md) sb Σ kn target md.

Lemma mvp_bshare_bixk_wl3_eq {orc : mvp_orc} {hxf : mvp_hxf} sb wl Σ kn target md :
  mvp_bshare_bixk_wl3 sb wl Σ kn target md =
  @mvp_bshare_bixk_s3 orc hxf (mvp_ngen_copy_ft_wl3 sb wl Σ kn target md) sb Σ kn target md.
Proof. reflexivity. Qed.
