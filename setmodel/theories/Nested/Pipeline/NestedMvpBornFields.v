(* Distributed under the terms of the MIT license. *)
(** * Run 121 (T3, D120-3, step b): the β-field test over the born-aware
    field-domain list

    [mvp_beta_fieldsb_wl] (NestedMvpTarget.v) threads the list of the domains
    of the earlier fields, [mvp_beta_fdl]; [copy_ncc_typed_gen] then needs
    that no born field precedes a β-field ([copy_born_beta]).  Here the same
    test threads the born-aware list [mvp_beta_fdl_b] (NestedMvpCtorTyping.v:
    the non closed dummy [tRel 0] at a born position), for an arbitrary born
    view [fb]:

    - [mvp_beta_fieldsb_wlb], with its specification
      [mvp_beta_fieldsb_wlb_spec] and the form [mvp_beta_fieldsb_wlb_hbc],
      which is literally the hypothesis [hbc] of [copy_ncc_typed_genb];
    - [mvp_beta_fieldsb_wlb_nb]: without a born field it is
      [mvp_beta_fieldsb_wl];
    - the key check [mvp_beta_key_okb_gb] over a container block, the
      born view given per constructor, with its inversion
      [mvp_beta_key_okb_gb_inv] into the two hypotheses [hbfree0] and [hbc]
      of [copy_ncc_typed_genb].

    The last section splits the born lead check [mvp_born_leadb_x]
    (NestedMvpBornLeadX.v): its first conjunct (no born field before a
    β-field) is what the born-aware list makes unnecessary; the rest is
    [mvp_born_leadb_x2], with the check over a table [mvp_born_ctorsb_xb].

    Nothing here is called by a gate. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpCvLead NestedMvpIContainer NestedMvpTarget NestedMvpLateG NestedMvpCtorTyping
  NestedMvpXOracle NestedMvpBetaX.
Set Default Goal Selector "!".

Section BornFields.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (ue : option LevelSet.t) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

(** Run 122 (T2, class c6): the tests read an abstract open-argument oracle
    [xo] ([mvp_beta_fieldb_x], NestedMvpBetaX.v); the names of run 121 are
    the instances at the gate's oracle [mvp_xoko], after the section. *)
Section FieldsX.
Context (xo : list term -> term -> term -> bool).

Section Fields.
Context (fb : nat -> term -> option nested_field_view).

Fixpoint mvp_beta_fieldsb_xlb (lt : nat -> context_decl -> bool) (alt : nat -> term -> Sort.t -> bool) (fd : option (list term))
  (m : nat) (cd : list term) (k : mvp_key) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    mvp_beta_fieldb_x xo ue Σ target md alt fd m cd k q dc &&
    (negb (no_ind_occ k.1.1 dc.(decl_type)) || mvp_is_betab target k q dc || negb seen || lt q dc) &&
    mvp_beta_fieldsb_xlb lt alt (option_map (cons (mvp_beta_fdom_b target k fb q dc)) fd) m cd k
      (seen || mvp_is_betab target k q dc) (S q) T
  end.

Lemma mvp_beta_fieldsb_xlb_spec lt alt m cd k T : forall fd seen q, mvp_beta_fieldsb_xlb lt alt fd m cd k seen q T ->
  forall Ξ1 dc Ξ2, T = Ξ1 ++ dc :: Ξ2 ->
  mvp_beta_fieldb_x xo ue Σ target md alt (option_map (mvp_beta_fdl_b target k fb q Ξ1) fd) m cd k (q + #|Ξ1|) dc /\
  (no_ind_occ k.1.1 dc.(decl_type) -> mvp_is_betab target k (q + #|Ξ1|) dc = false ->
   seen || negb (mvp_no_betab target k q Ξ1) -> lt (q + #|Ξ1|) dc).
Proof.
  induction T as [|d0 T IH]; intros fd seen q h Ξ1 dc Ξ2 e; [destruct Ξ1; discriminate|].
  cbn [mvp_beta_fieldsb_xlb] in h. move/andP: h => [/andP [hf h0] h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r. split; [by destruct fd|]. intros hno hb hs. cbn in hs. rw orb_false_r in hs.
    move: h0. by rw hno hb hs.
  - injection e as -> e. cbn [length]. rw -Nat.add_succ_comm.
    destruct (IH _ _ _ h1 Ξ1 dc Ξ2 e) as [IH1 IH2]. split; [by destruct fd|].
    intros hno hb hs. apply (IH2 hno hb). move: hs. cbn [mvp_no_betab].
    destruct seen, (mvp_is_betab target k q e0); cbn; auto.
Qed.

(** The form of the hypothesis [hbc] of [copy_ncc_typed_genb]. *)
Lemma mvp_beta_fieldsb_xlb_hbc lt alt m cd k T : mvp_beta_fieldsb_xlb lt alt (Some []) m cd k false 0 T ->
  forall Ξ1 d Ξ2, T = Ξ1 ++ d :: Ξ2 ->
  mvp_beta_fieldb_x xo ue Σ target md alt (Some (mvp_beta_fdl_b target k fb 0 Ξ1 [])) m cd k #|Ξ1| d /\
  (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
   negb (mvp_no_betab target k 0 Ξ1) -> lt #|Ξ1| d).
Proof.
  intros h Ξ1 d Ξ2 e. exact (mvp_beta_fieldsb_xlb_spec lt alt m cd k T (Some []) false 0 h Ξ1 d Ξ2 e).
Qed.

End Fields.

(** The key check over a container block: the β-field test of every
    constructor over the born-aware list, the born view [fbA] depending on the
    fields of the constructor, and the lead alternative of
    [mvp_beta_key_okb_wylx_g] unchanged. *)
Definition mvp_beta_key_okb_gbx (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool)
  (fbA : context -> nat -> term -> option nested_field_view) (alt : nat -> term -> Sort.t -> bool)
  (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_xlb (fbA A) (mvp_late_lt_g lsc ue Σ target cmd k A) alt fd m cd k false 0 A)
  then if mvp_beta_idx_okb_y Σ target true fd k cmd then true
       else match fd with Some _ => if mvp_extb then mvp_blead_gb lic target k cmd else false | None => false end
  else false.

Lemma mvp_beta_key_okb_gbx_inv lic lsc fbA alt fd m cd k cmd :
  mvp_beta_key_okb_gbx lic lsc fbA alt fd m cd k cmd = true ->
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_xlb (fbA A) (mvp_late_lt_g lsc ue Σ target cmd k A) alt fd m cd k false 0 A) = true /\
  (mvp_beta_idx_okb_y Σ target true fd k cmd = true \/ mvp_blead_gb lic target k cmd = true).
Proof.
  rw /mvp_beta_key_okb_gbx. destruct (mvp_ctors_allb cmd _) eqn:e1; [|discriminate].
  destruct (mvp_beta_idx_okb_y Σ target true fd k cmd) eqn:e2; [by split; [|left]|].
  destruct fd; [|discriminate]. destruct mvp_extb; [|discriminate]. intros h. split; [reflexivity|right; exact h].
Qed.

(** From the key check, the two hypotheses of [copy_ncc_typed_genb] at a
    constructor. *)
Lemma mvp_beta_key_okb_gbx_hbc lic lsc fbA alt m cd k cmd :
  mvp_beta_key_okb_gbx lic lsc fbA alt (Some []) m cd k cmd = true ->
  (mvp_beta_idx_okb_y Σ target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true) /\
  forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
  mvp_beta_fieldb_x xo ue Σ target md alt (Some (mvp_beta_fdl_b target k (fbA (List.rev c.(cstr_args))) 0 Ξ1 [])) m cd k #|Ξ1| d /\
  (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
   negb (mvp_no_betab target k 0 Ξ1) -> mvp_late_lt_g lsc ue Σ target cmd k (List.rev c.(cstr_args)) #|Ξ1| d).
Proof.
  move/mvp_beta_key_okb_gbx_inv => [h1 h2]. split; [exact h2|]. intros bc c hb hc.
  exact (mvp_beta_fieldsb_xlb_hbc _ _ _ _ _ _ _ (proj1 (mvp_ctors_allb_spec cmd _) h1 bc c hb hc)).
Qed.

End FieldsX.

(** The instances at the gate's open-argument oracle [mvp_xoko]: the
    definitions and lemmas of run 121. *)
Section Fields.
Context (fb : nat -> term -> option nested_field_view).

Definition mvp_beta_fieldsb_wlb := mvp_beta_fieldsb_xlb (mvp_xoko Σ ue) fb.
Definition mvp_beta_fieldsb_wlb_spec := mvp_beta_fieldsb_xlb_spec (mvp_xoko Σ ue) fb.
Definition mvp_beta_fieldsb_wlb_hbc := mvp_beta_fieldsb_xlb_hbc (mvp_xoko Σ ue) fb.

(** Without a born field the test is the former one. *)
Lemma mvp_beta_fieldsb_wlb_nb lt alt m cd k T : forall fd seen q,
  (forall j dj, nth_error T j = Some dj -> fb (q + j) dj.(decl_type) = None) ->
  mvp_beta_fieldsb_wlb lt alt fd m cd k seen q T = mvp_beta_fieldsb_wl ue Σ target md lt alt fd m cd k seen q T.
Proof.
  rw /mvp_beta_fieldsb_wlb.
  induction T as [|d0 T IH]; intros fd seen q h; [reflexivity|].
  cbn [mvp_beta_fieldsb_xlb mvp_beta_fieldsb_wl]. rw mvp_beta_fieldb_x_w.
  have e0 : mvp_beta_fdom_b target k fb q d0 = mvp_beta_fdom target k q d0.
  { rw /mvp_beta_fdom_b. have := h 0 d0 eq_refl. rw Nat.add_0_r. by move=> ->. }
  rw e0 IH; [|reflexivity]. intros j dj hj. have := h (S j) dj hj. by rw -Nat.add_succ_comm.
Qed.
End Fields.

Definition mvp_beta_key_okb_gb := mvp_beta_key_okb_gbx (mvp_xoko Σ ue).
Definition mvp_beta_key_okb_gb_inv := mvp_beta_key_okb_gbx_inv (mvp_xoko Σ ue).
Definition mvp_beta_key_okb_gb_hbc := mvp_beta_key_okb_gbx_hbc (mvp_xoko Σ ue).

End BornFields.

From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpShare NestedMvpBorn NestedMvpBornChecks.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.

(** The born lead check without its first conjunct. *)
Section BornLead2.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Section Key.
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Definition mvp_born_leadb_x2 (bc : one_inductive_body) (c : constructor_body) : bool :=
  let gb := mvp_born_first Σ target md T C cmd k kc Tc 0 Tc in
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  if g <=? gb then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) &&
   alli (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf target k i d ||
      isSome (mvp_born_at Σ target md T C cmd k kc Tc i d.(decl_type)) ||
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc.

Lemma mvp_born_leadb_x_eq bc c : mvp_born_leadb_x lic lsc Σ target md T C cmd k kc Tc bc c =
  alli (fun i d => (i <=? mvp_born_first Σ target md T C cmd k kc Tc 0 Tc) || negb (mvp_born_betaf target k i d)) 0 Tc &&
  mvp_born_leadb_x2 bc c.
Proof. reflexivity. Qed.

Lemma mvp_born_leadb_x2_of bc c : mvp_born_leadb_x lic lsc Σ target md T C cmd k kc Tc bc c -> mvp_born_leadb_x2 bc c.
Proof. rw mvp_born_leadb_x_eq. by move/andP => [_ h]. Qed.
End Key.

Definition mvp_born_ctorsb_xb (keys : list mvp_key) (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in forallb (fun b => forallb (fun c =>
        let Tc := List.rev c.(cstr_args) in
        mvp_born_leadb_x2 T k.1.1 cmd k kc Tc b c &&
        (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb Σ target md T k.1.1 cmd k kc Tc) 0 Tc))
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (mvp_bkeys T).

Lemma mvp_born_ctorsb_xb_of keys T : mvp_born_ctorsb_x lic lsc Σ target md keys T -> mvp_born_ctorsb_xb keys T.
Proof.
  rw /mvp_born_ctorsb_x /mvp_born_ctorsb_xb. move/forallb_forall => h. apply forallb_forall => k hk.
  have := h k hk. destruct (mvp_container Σ k) as [cmd|]; [|reflexivity]. cbv zeta.
  move/forallb_forall => h1. apply forallb_forall => b hb. move: (h1 b hb) => /forallb_forall h2.
  apply forallb_forall => c hc. move: (h2 c hc) => /andP [h3 ->]. by rw (mvp_born_leadb_x2_of _ _ _ _ _ _ _ _ h3).
Qed.
End BornLead2.
