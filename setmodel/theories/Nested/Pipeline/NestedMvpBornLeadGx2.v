(* Distributed under the terms of the MIT license. *)
(** * Run 122 (T1): the born lead check over a born walk without its first conjunct

    Run 121 split the born lead check of the constructor typing
    ([mvp_born_leadb_x], NestedMvpBornLeadX.v) into its first conjunct "no
    β-field after the first born field" and the rest [mvp_born_leadb_x2]
    (NestedMvpBornFields.v); [born_ctor_typed_gb_mtb]
    (NestedMvpBornCtorB.v) reads the rest only.  This file gives the same
    split for the check over an abstract born walk
    ([mvp_born_leadb_gx], NestedMvpBornLeadGx.v), which is the form of
    the born acceptance:
    - [mvp_born_leadb_gx2 lic lsc]: [mvp_born_leadb_gx] without its first
      conjunct ([mvp_born_leadb_gx_eq], by conversion); implied by it
      ([mvp_born_leadb_gx2_of]); monotone in both checks
      ([mvp_born_leadb_gx2_mono]); over the run 63 walk it is
      [mvp_born_leadb_x2] ([mvp_born_leadb_gx2_old]);
    - [mvp_born_leadb_n3x2], [mvp_born_ctorsb_n3x2]: the n3 conjunct of the
      born acceptance, which tries the former test [mvp_born_leadb_n3x]
      first, lazily ([if old then true else new]);
      [mvp_born_ctorsb_n3x2_of] (old implies new),
      [mvp_born_ctorsb_n3x2_at] (inversion to the abstract check),
      [mvp_born_ctorsb_n3x2_mono].

    Nothing here is called by a gate. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpBornIx
  NestedMvpBornChecks NestedMvpBornIxK NestedMvpInfer NestedMvpBornBeta2 NestedMvpBornNu
  NestedMvpCvLead NestedMvpLateG NestedMvpBornChecksN3 NestedMvpBornLeadGx NestedMvpBornFields.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Local Abbreviation bres := (option (mvp_btab * inductive * mvp_key * list term)).

Section BornGX2.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (Σ : global_declarations) (target : kername).
Context (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (Tc : context).
Context (bat : nat -> term -> bres).

Definition mvp_born_leadb_gx2 (bc : one_inductive_body) (c : constructor_body) : bool :=
  let gb := mvp_born_first_g bat 0 Tc in
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  if g <=? gb then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) &&
   alli (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf target k i d ||
      isSome (bat i d.(decl_type)) ||
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc.

Lemma mvp_born_leadb_gx_eq bc c : mvp_born_leadb_gx lic lsc target C cmd k Tc bat bc c =
  alli (fun i d => (i <=? mvp_born_first_g bat 0 Tc) || negb (mvp_born_betaf target k i d)) 0 Tc &&
  mvp_born_leadb_gx2 bc c.
Proof. reflexivity. Qed.

Lemma mvp_born_leadb_gx2_of bc c : mvp_born_leadb_gx lic lsc target C cmd k Tc bat bc c -> mvp_born_leadb_gx2 bc c.
Proof. rw mvp_born_leadb_gx_eq. by move/andP => [_ h]. Qed.
End BornGX2.

Section BornGX2Facts.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Lemma mvp_born_leadb_gx2_mono (lic1 lic2 : context -> list term -> context -> bool)
  (lsc1 lsc2 : context -> term -> Sort.t -> bool)
  (hi : forall Γ ts Δ, lic1 Γ ts Δ -> lic2 Γ ts Δ) (hs : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s)
  target C cmd k Tc bat bc c :
  mvp_born_leadb_gx2 lic1 lsc1 target C cmd k Tc bat bc c -> mvp_born_leadb_gx2 lic2 lsc2 target C cmd k Tc bat bc c.
Proof.
  rw /mvp_born_leadb_gx2. cbv zeta.
  destruct (_ <=? _); [reflexivity|]. move/andP => [h3 h4]. apply/andP; split.
  - move/orP: h3 => [->|h3]; [reflexivity|]. apply/orP; right.
    exact (mvp_lead_ctorb_at_g_mono _ _ hi C cmd _ bc c h3).
  - refine (alli_impl _ _ _ _ _ h4). intros i d. cbv beta.
    move/orP => [/orP [->|h5]|h6]; [reflexivity| |].
    + by rw (mvp_late_fieldb_g_mono _ _ hs cmd i d h5) !orbT.
    + by rw (mvp_late_field1b_g_mono _ _ hs cmd _ _ i d h6) !orbT.
Qed.

(** Over the run 63 walk the check is the one read by the constructor
    typing [born_ctor_typed_gb_mtb]. *)
Lemma mvp_born_leadb_gx2_old lic lsc Σ target md T C cmd k kc Tc bc c :
  mvp_born_leadb_gx2 lic lsc target C cmd k Tc (mvp_born_at Σ target md T C cmd k kc Tc) bc c =
  mvp_born_leadb_x2 lic lsc Σ target md T C cmd k kc Tc bc c.
Proof. rw /mvp_born_leadb_gx2 /mvp_born_leadb_x2 mvp_born_first_g_old. reflexivity. Qed.
End BornGX2Facts.

(** ** The n3 conjunct of the born acceptance, the former test first *)
Section BornN3X2.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Definition mvp_born_leadb_n3x2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (bc : one_inductive_body) (c : constructor_body) : bool :=
  if mvp_born_leadb_n3x sb lic lsc Σ target md T C cmd k kc Tc bc c then true
  else mvp_born_leadb_gx2 lic lsc target C cmd k Tc (mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc) bc c.

Definition mvp_born_ctorsb_n3x2 (keys : list mvp_key) (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in forallb (fun b => forallb (fun c =>
        let Tc := List.rev c.(cstr_args) in
        mvp_born_leadb_n3x2 T k.1.1 cmd k kc Tc b c &&
        (existsb (fun k0 => k == k0) keys || alli (mvp_born_redcb_n3 sb Σ target md T k.1.1 cmd k kc Tc) 0 Tc))
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (mvp_bkeys T).

Lemma mvp_born_ctorsb_n3x2_of keys T : mvp_born_ctorsb_n3x sb lic lsc Σ target md keys T -> mvp_born_ctorsb_n3x2 keys T.
Proof.
  rw /mvp_born_ctorsb_n3x /mvp_born_ctorsb_n3x2. move/forallb_forall => h. apply forallb_forall => k hk.
  move: (h k hk). destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  move/forallb_forall => hb. apply forallb_forall => bc hbc. move: (hb bc hbc) => /forallb_forall hc.
  apply forallb_forall => c hcc. move: (hc c hcc) => /andP [h1 ->]. by rw /mvp_born_leadb_n3x2 h1.
Qed.

(** The lead and (new key) reduct checks of one constructor. *)
Lemma mvp_born_ctorsb_n3x2_at (hli : mvp_lic_le Σ lic) (hls : mvp_lsc_le Σ lsc) keys T k cmd bc c :
  mvp_born_ctorsb_n3x2 keys T -> In k (mvp_bkeys T) ->
  mvp_container Σ k = Some cmd -> In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  mvp_born_leadb_gx2 lic lsc target k.1.1 cmd k (List.rev c.(cstr_args))
    (mvp_bixk_at_n2 sb Σ target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args))) bc c /\
  (existsb (fun k0 => k == k0) keys = false ->
   alli (mvp_born_redcb_n3 sb Σ target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))).
Proof.
  rw /mvp_born_ctorsb_n3x2. move/forallb_forall => h hin hc hb hcc. move: (h k hin). rw hc.
  move/forallb_forall/(_ bc hb)/forallb_forall/(_ c hcc)/andP => [h1 h2]. split.
  - move: h1. rw /mvp_born_leadb_n3x2.
    destruct (mvp_born_leadb_n3x _ _ _ _ _ _ _ _ _ _ _ _ _ _) eqn:e; [|done].
    intros _. apply mvp_born_leadb_gx2_of.
    move: e. rw /mvp_born_leadb_n3x /mvp_born_leadb_n3.
    destruct (mvp_born_leadb_g _ _ _ _ _ _ _ _ _) eqn:e; [|done].
    intros _. exact (mvp_born_leadb_gx_of_g lic lsc Σ hli hls target _ cmd k _ _ bc c e).
  - intros hn. by rw hn in h2.
Qed.
End BornN3X2.

Section BornN3X2Mono.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

Lemma mvp_born_leadb_n3x2_mono sb (lic1 lic2 : context -> list term -> context -> bool)
  (lsc1 lsc2 : context -> term -> Sort.t -> bool)
  (hi : forall Γ ts Δ, lic1 Γ ts Δ -> lic2 Γ ts Δ) (hs : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s)
  Σ target md T C cmd k kc Tc bc c :
  mvp_born_leadb_n3x2 sb lic1 lsc1 Σ target md T C cmd k kc Tc bc c ->
  mvp_born_leadb_n3x2 sb lic2 lsc2 Σ target md T C cmd k kc Tc bc c.
Proof.
  rw /mvp_born_leadb_n3x2 /mvp_born_leadb_n3x.
  destruct (mvp_born_leadb_n3 sb Σ target md T C cmd k kc Tc bc c); [done|].
  destruct (mvp_born_leadb_gx lic1 lsc1 _ _ _ _ _ _ _ _) eqn:e1.
  - intros _. by rw (mvp_born_leadb_gx_mono _ _ _ _ hi hs target C cmd k Tc _ bc c e1).
  - intros h. have h2 := mvp_born_leadb_gx2_mono _ _ _ _ hi hs target C cmd k Tc _ bc c h.
    rw h2. by case: (mvp_born_leadb_gx _ _ _ _ _ _ _ _ _ _).
Qed.

Lemma mvp_born_ctorsb_n3x2_mono sb (lic1 lic2 : context -> list term -> context -> bool)
  (lsc1 lsc2 : context -> term -> Sort.t -> bool)
  (hi : forall Γ ts Δ, lic1 Γ ts Δ -> lic2 Γ ts Δ) (hs : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s)
  Σ target md keys T :
  mvp_born_ctorsb_n3x2 sb lic1 lsc1 Σ target md keys T -> mvp_born_ctorsb_n3x2 sb lic2 lsc2 Σ target md keys T.
Proof.
  rw /mvp_born_ctorsb_n3x2. move/forallb_forall => h. apply forallb_forall => k hk.
  move: (h k hk). destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  move/forallb_forall => hb. apply forallb_forall => bc hbc. move: (hb bc hbc) => /forallb_forall hc.
  apply forallb_forall => c hcc. move: (hc c hcc) => /andP [h1 ->]. rw andbT.
  exact (mvp_born_leadb_n3x2_mono sb _ _ _ _ hi hs Σ target md T _ cmd k _ _ bc c h1).
Qed.
End BornN3X2Mono.
