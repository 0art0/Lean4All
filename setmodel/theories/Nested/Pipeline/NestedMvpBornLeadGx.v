(** * Run 119 (D118-6): the born lead check over a born walk at abstract lead and late-field checks

    The born lead check of a constructor ([mvp_born_leadb],
    NestedMvpBornChecks.v; [mvp_born_leadb_g] over a born walk,
    NestedMvpBornChecksN3.v) reads the container lead check with the gate's
    instance check [mvp_lead_cvic (mvp_copy_cvy Σ) Σ] and the late fields
    with the strict checker.  Here both are parameters (NestedMvpLateG.v):
    - [mvp_born_leadb_gx lic lsc]: the check over a born walk; the former
      one is its instance at the gate's checks ([mvp_born_leadb_gx_g], by
      conversion); monotone in both ([mvp_born_leadb_gx_mono]);
    - over the run 63 walk it is [mvp_born_leadb_x] of
      NestedMvpBornLeadX.v, the form read by the constructor typing
      ([mvp_born_leadb_gx_old]);
    - [mvp_born_leadb_n3x], [mvp_born_ctorsb_n3x]: the n3 conjunct of the
      born acceptance, which tries the former test first, lazily
      ([if old then true else new]); [mvp_born_ctorsb_n3x_of] (old implies
      new), [mvp_born_ctorsb_n3x_at] (inversion to the abstract check). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpBornIx
  NestedMvpBornChecks NestedMvpBornIxK NestedMvpInfer NestedMvpBornBeta2 NestedMvpBornNu
  NestedMvpCvLead NestedMvpLateG NestedMvpBornChecksN3.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Local Abbreviation bres := (option (mvp_btab * inductive * mvp_key * list term)).

Section BornGX.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (Σ : global_declarations) (target : kername).
Context (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (Tc : context).
Context (bat : nat -> term -> bres).

Definition mvp_born_leadb_gx (bc : one_inductive_body) (c : constructor_body) : bool :=
  let gb := mvp_born_first_g bat 0 Tc in
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  alli (fun i d => (i <=? gb) || negb (mvp_born_betaf target k i d)) 0 Tc &&
  (if g <=? gb then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) &&
   alli (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf target k i d ||
      isSome (bat i d.(decl_type)) ||
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc).
End BornGX.

Section BornGXFacts.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

(** The former check is the instance at the gate's checks. *)
Lemma mvp_born_leadb_gx_g Σ target C cmd k Tc bat bc c :
  mvp_born_leadb_gx (mvp_lead_cvic (mvp_copy_cvy Σ) Σ) (mvp_lsc0 Σ) target C cmd k Tc bat bc c =
  mvp_born_leadb_g Σ target C cmd k Tc bat bc c.
Proof. reflexivity. Qed.

Lemma mvp_born_leadb_gx_mono (lic1 lic2 : context -> list term -> context -> bool)
  (lsc1 lsc2 : context -> term -> Sort.t -> bool)
  (hi : forall Γ ts Δ, lic1 Γ ts Δ -> lic2 Γ ts Δ) (hs : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s)
  target C cmd k Tc bat bc c :
  mvp_born_leadb_gx lic1 lsc1 target C cmd k Tc bat bc c -> mvp_born_leadb_gx lic2 lsc2 target C cmd k Tc bat bc c.
Proof.
  rw /mvp_born_leadb_gx. cbv zeta. move/andP => [-> h2]. cbn [andb].
  destruct (_ <=? _); [reflexivity|]. move/andP: h2 => [h3 h4]. apply/andP; split.
  - move/orP: h3 => [->|h3]; [reflexivity|]. apply/orP; right.
    exact (mvp_lead_ctorb_at_g_mono _ _ hi C cmd _ bc c h3).
  - refine (alli_impl _ _ _ _ _ h4). intros i d. cbv beta.
    move/orP => [/orP [->|h5]|h6]; [reflexivity| |].
    + by rw (mvp_late_fieldb_g_mono _ _ hs cmd i d h5) !orbT.
    + by rw (mvp_late_field1b_g_mono _ _ hs cmd _ _ i d h6) !orbT.
Qed.

Lemma mvp_born_leadb_gx_of_g lic lsc Σ (hli : mvp_lic_le Σ lic) (hls : mvp_lsc_le Σ lsc) target C cmd k Tc bat bc c :
  mvp_born_leadb_g Σ target C cmd k Tc bat bc c -> mvp_born_leadb_gx lic lsc target C cmd k Tc bat bc c.
Proof. rw -mvp_born_leadb_gx_g. exact (mvp_born_leadb_gx_mono _ _ _ _ hli hls target C cmd k Tc bat bc c). Qed.

(** The lead check, unfolded (cf. [mvp_born_leadb_g_spec]). *)
Lemma mvp_born_leadb_gx_spec lic lsc target C cmd k Tc bat bc c : mvp_born_leadb_gx lic lsc target C cmd k Tc bat bc c ->
  let gb := mvp_born_first_g bat 0 Tc in
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  (forall i d, nth_error Tc i = Some d -> gb < i -> mvp_born_betaf target k i d = false) /\
  (gb < g ->
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) /\
   (forall i d, nth_error Tc i = Some d -> gb < i -> no_ind_occ C d.(decl_type) ->
      mvp_born_betaf target k i d = false -> bat i d.(decl_type) = None ->
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d)).
Proof.
  rw /mvp_born_leadb_gx. cbv zeta.
  set gb := mvp_born_first_g bat 0 Tc. set g := mvp_slead target mvp_ssw k 0 Tc.
  set g1 := Nat.min (mvp_slead target true k 0 Tc) gb.
  have nth : forall (f : nat -> context_decl -> bool) i d, alli f 0 Tc -> nth_error Tc i = Some d -> f i d.
  { intros f i d. have : forall n, alli f n Tc -> nth_error Tc i = Some d -> f (n + i) d; [|by move=> h /(h 0)].
    clear. induction Tc as [|d0 F IH] in i |- *; intros n ha hn; [by destruct i|]. cbn in ha. move/andP: ha => [h1 h2].
    destruct i as [|i]; cbn in hn.
    - case: hn => <-. by rw Nat.add_0_r.
    - rw -Nat.add_succ_comm. exact (IH _ _ h2 hn). }
  move/andP => [h1 h2]. split.
  - intros i d hn hlt. have := nth _ _ _ h1 hn. cbn. destruct (Nat.leb_spec i gb); [lia|]. cbn.
    by destruct mvp_born_betaf.
  - intros hlt. destruct (Nat.leb_spec g gb); [lia|]. move/andP: h2 => [h3 h4]. split; [exact h3|].
    intros i d hn hi ho hbf hb. have := nth _ _ _ h4 hn. cbn. destruct (Nat.leb_spec i gb); [lia|].
    by rw ho hbf hb.
Qed.
(** Over the run 63 walk the check is the one read by the constructor
    typing. *)
Lemma mvp_born_leadb_gx_old lic lsc Σ target md T C cmd k kc Tc bc c :
  mvp_born_leadb_gx lic lsc target C cmd k Tc (mvp_born_at Σ target md T C cmd k kc Tc) bc c =
  mvp_born_leadb_x lic lsc Σ target md T C cmd k kc Tc bc c.
Proof. rw /mvp_born_leadb_gx /mvp_born_leadb_x mvp_born_first_g_old. reflexivity. Qed.
End BornGXFacts.

(** ** The n3 conjunct of the born acceptance, the former test first *)
Section BornN3X.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Definition mvp_born_leadb_n3x (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (bc : one_inductive_body) (c : constructor_body) : bool :=
  if mvp_born_leadb_n3 sb Σ target md T C cmd k kc Tc bc c then true
  else mvp_born_leadb_gx lic lsc target C cmd k Tc (mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc) bc c.

Definition mvp_born_ctorsb_n3x (keys : list mvp_key) (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in forallb (fun b => forallb (fun c =>
        let Tc := List.rev c.(cstr_args) in
        mvp_born_leadb_n3x T k.1.1 cmd k kc Tc b c &&
        (existsb (fun k0 => k == k0) keys || alli (mvp_born_redcb_n3 sb Σ target md T k.1.1 cmd k kc Tc) 0 Tc))
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (mvp_bkeys T).

Lemma mvp_born_ctorsb_n3x_of keys T : mvp_born_ctorsb_n3 sb Σ target md keys T -> mvp_born_ctorsb_n3x keys T.
Proof.
  rw /mvp_born_ctorsb_n3 /mvp_born_ctorsb_n3x. move/forallb_forall => h. apply forallb_forall => k hk.
  move: (h k hk). destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  move/forallb_forall => hb. apply forallb_forall => bc hbc. move: (hb bc hbc) => /forallb_forall hc.
  apply forallb_forall => c hcc. move: (hc c hcc) => /andP [h1 ->]. by rw /mvp_born_leadb_n3x h1.
Qed.

(** The lead and (new key) reduct checks of one constructor. *)
Lemma mvp_born_ctorsb_n3x_at (hli : mvp_lic_le Σ lic) (hls : mvp_lsc_le Σ lsc) keys T k cmd bc c :
  mvp_born_ctorsb_n3x keys T -> In k (mvp_bkeys T) ->
  mvp_container Σ k = Some cmd -> In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  mvp_born_leadb_gx lic lsc target k.1.1 cmd k (List.rev c.(cstr_args))
    (mvp_bixk_at_n2 sb Σ target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args))) bc c /\
  (existsb (fun k0 => k == k0) keys = false ->
   alli (mvp_born_redcb_n3 sb Σ target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))).
Proof.
  rw /mvp_born_ctorsb_n3x. move/forallb_forall => h hin hc hb hcc. move: (h k hin). rw hc.
  move/forallb_forall/(_ bc hb)/forallb_forall/(_ c hcc)/andP => [h1 h2]. split.
  - move: h1. rw /mvp_born_leadb_n3x /mvp_born_leadb_n3.
    destruct (mvp_born_leadb_g _ _ _ _ _ _ _ _ _) eqn:e; [|done].
    intros _. exact (mvp_born_leadb_gx_of_g lic lsc Σ hli hls target _ cmd k _ _ bc c e).
  - intros hn. by rw hn in h2.
Qed.
End BornN3X.
