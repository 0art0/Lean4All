(** * Run 119 (D118-6): the born lead check over the run 63 walk at abstract checks

    The born lead check of a constructor ([mvp_born_leadb],
    NestedMvpBornChecks.v) reads the container lead check with the gate's
    instance check [mvp_lead_cvic (mvp_copy_cvy Σ) Σ] and the late fields
    with the strict checker.  Here both are parameters (NestedMvpLateG.v):
    [mvp_born_leadb_x lic lsc], [mvp_born_ctorsb_x lic lsc], the form read
    by the constructor typing (NestedMvpBornCtor.v, NestedMvpBornIdx.v,
    NestedMvpBornOld.v).  The former checks are the instances at the gate's
    checks, by conversion, and imply the abstract ones when the abstract
    checks accept what the gate's accept ([mvp_born_leadb_x_of],
    [mvp_born_ctorsb_x_of]).  The checks over a born walk and the n3
    conjunct of the acceptance are in NestedMvpBornLeadGx.v. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn
  NestedMvpBornChecks NestedMvpInfer NestedMvpCvLead NestedMvpLateG.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Section BornX.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Section Key.
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Definition mvp_born_leadb_x (bc : one_inductive_body) (c : constructor_body) : bool :=
  let gb := mvp_born_first Σ target md T C cmd k kc Tc 0 Tc in
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  alli (fun i d => (i <=? gb) || negb (mvp_born_betaf target k i d)) 0 Tc &&
  (if g <=? gb then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) &&
   alli (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf target k i d ||
      isSome (mvp_born_at Σ target md T C cmd k kc Tc i d.(decl_type)) ||
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc).

Lemma mvp_born_leadb_x_of (hli : mvp_lic_le Σ lic) (hls : mvp_lsc_le Σ lsc) bc c :
  mvp_born_leadb Σ target md T C cmd k kc Tc bc c -> mvp_born_leadb_x bc c.
Proof.
  rw /mvp_born_leadb /mvp_born_leadb_x. cbv zeta. move/andP => [-> h2]. cbn [andb].
  destruct (_ <=? _); [reflexivity|]. move/andP: h2 => [h3 h4]. apply/andP; split.
  - move/orP: h3 => [->|h3]; [reflexivity|]. apply/orP; right.
    exact (mvp_lead_ctorb_at_g_mono _ _ hli C cmd _ bc c h3).
  - refine (alli_impl _ _ _ _ _ h4). intros i d. cbv beta.
    move/orP => [/orP [->|h5]|h6]; [reflexivity| |].
    + by rw (mvp_late_fieldb_g_of Σ lsc hls cmd i d h5) !orbT.
    + by rw (mvp_late_field1b_g_of Σ lsc hls cmd _ _ i d h6) !orbT.
Qed.
End Key.

Definition mvp_born_ctorsb_x (keys : list mvp_key) (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in forallb (fun b => forallb (fun c =>
        let Tc := List.rev c.(cstr_args) in
        mvp_born_leadb_x T k.1.1 cmd k kc Tc b c &&
        (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb Σ target md T k.1.1 cmd k kc Tc) 0 Tc))
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (mvp_bkeys T).

Lemma mvp_born_ctorsb_x_of (hli : mvp_lic_le Σ lic) (hls : mvp_lsc_le Σ lsc) keys T :
  mvp_born_ctorsb Σ target md keys T -> mvp_born_ctorsb_x keys T.
Proof.
  rw /mvp_born_ctorsb /mvp_born_ctorsb_x. move/forallb_forall => h. apply forallb_forall => k hk.
  move: (h k hk). destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  move/forallb_forall => hb. apply forallb_forall => bc hbc. move: (hb bc hbc) => /forallb_forall hc.
  apply forallb_forall => c hcc. move: (hc c hcc) => /andP [h1 ->]. rw andbT.
  exact (mvp_born_leadb_x_of T k.1.1 cmd k _ _ hli hls bc c h1).
Qed.
End BornX.

