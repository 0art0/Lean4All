(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Require MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpTarget.
(** * Run 119 (D118-6): the lead and late-field tests of a copy at abstract checks

    The typing of the constructors of a copy (NestedMvpCtorTyping.v) reads
    two tests of the container:
    - the lead check, an instance check of the index arguments against the
      index telescope ([mvp_lead_cvic cvl Σ], the annotated inference
      [mvp_infer_cv] with a conversion oracle);
    - the late-field check, the sorting of a field lowered to the
      parameters (and the leading fields) of the container
      ([mvp_copy_late_fieldb], [mvp_copy_late_field1b]: the strict checker
      [mvp_check]).
    Both are stated here over an abstract check: an instance check [lic]
    and a sort check [lsc].  The former tests are the instances at
    [mvp_lead_cvic cvl Σ] and [mvp_lsc0 Σ], by conversion.  A stronger
    check (an inference with a projection case, an inference in place of
    the strict checker) is then a matter of instantiation, with one
    soundness hypothesis each (the classes [mvp_lic_sound], [mvp_lsc_sound]
    of NestedMvpCtorTyping.v).

    [mvp_lic_le], [mvp_lsc_le]: the abstract check accepts whatever the
    gate's check accepts (the tests of the key read by the gate imply the
    abstract ones).

    The β key check with both: [mvp_beta_key_okb_wylx_g], which tries the
    gate's test first, lazily ([if old then true else new]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpCvLead NestedMvpIContainer NestedMvpTarget.
Set Default Goal Selector "!".

Section LateG.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

(** The strict sort check of the gate. *)
Definition mvp_lsc0 (Σ : global_declarations) : context -> term -> Sort.t -> bool :=
  fun Γ T s => mvp_check (lookup_global Σ) mvp_mono_inst Γ T (tSort s).

Class mvp_lsc_le (Σ : global_declarations) (lsc : context -> term -> Sort.t -> bool) : Prop :=
  mvp_lsc_le_at : forall Γ T s, mvp_lsc0 Σ Γ T s -> lsc Γ T s.

Lemma mvp_lsc_le_refl (Σ : global_declarations) : mvp_lsc_le Σ (mvp_lsc0 Σ).
Proof. intros Γ T s h. exact h. Qed.

Class mvp_lic_le (Σ : global_declarations) (lic : context -> list term -> context -> bool) : Prop :=
  mvp_lic_le_at : forall Γ ts Δ, mvp_lead_cvic (mvp_copy_cvy Σ) Σ Γ ts Δ -> lic Γ ts Δ.

Lemma mvp_lic_le_refl (Σ : global_declarations) : mvp_lic_le Σ (mvp_lead_cvic (mvp_copy_cvy Σ) Σ).
Proof. intros Γ ts Δ h. exact h. Qed.

Lemma mvp_lic_le_nil Σ lic (hle : mvp_lic_le Σ lic) Γ : lic Γ [] [] = true.
Proof. apply hle. apply mvp_lead_cvic_nil. Qed.

Section G.
Context (lsc : context -> term -> Sort.t -> bool).

Definition mvp_late_termb_g (cmd : mutual_inductive_body) q (T : term) (s : sort) : bool :=
  let T' := mvp_lower q T in
  (lift0 q T' == T) && lsc cmd.(ind_params) T' s.

Definition mvp_late_fieldb_g (cmd : mutual_inductive_body) q (d : context_decl) : bool :=
  let T' := mvp_lower q d.(decl_type) in
  (lift0 q T' == d.(decl_type)) && lsc cmd.(ind_params) T' d.(decl_sort).

Definition mvp_late_term1b_g (cmd : mutual_inductive_body) (Λ : context) n (T : term) (s : sort) : bool :=
  let T' := mvp_lower n T in
  (lift0 n T' == T) && lsc (cmd.(ind_params) ,,, Λ) T' s.

Definition mvp_late_field1b_g (cmd : mutual_inductive_body) (Λ : context) (g q : nat) (d : context_decl) : bool :=
  mvp_late_term1b_g cmd Λ (q - g) d.(decl_type) d.(decl_sort).

Lemma mvp_late_fieldb_g_term cmd q d :
  mvp_late_fieldb_g cmd q d = mvp_late_termb_g cmd q d.(decl_type) d.(decl_sort).
Proof. reflexivity. Qed.
End G.

(** The gate's tests are the instances at the strict check. *)
Lemma mvp_late_termb_g_old Σ cmd q T s : mvp_late_termb_g (mvp_lsc0 Σ) cmd q T s = mvp_copy_late_termb Σ cmd q T s.
Proof. reflexivity. Qed.
Lemma mvp_late_fieldb_g_old Σ cmd q d : mvp_late_fieldb_g (mvp_lsc0 Σ) cmd q d = mvp_copy_late_fieldb Σ cmd q d.
Proof. reflexivity. Qed.
Lemma mvp_late_term1b_g_old Σ cmd Λ n T s :
  mvp_late_term1b_g (mvp_lsc0 Σ) cmd Λ n T s = mvp_copy_late_term1b Σ cmd Λ n T s.
Proof. reflexivity. Qed.
Lemma mvp_late_field1b_g_old Σ cmd Λ g q d :
  mvp_late_field1b_g (mvp_lsc0 Σ) cmd Λ g q d = mvp_copy_late_field1b Σ cmd Λ g q d.
Proof. reflexivity. Qed.

Section Mono.
Context (lsc1 lsc2 : context -> term -> Sort.t -> bool) (h : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s).

Lemma mvp_late_termb_g_mono cmd q T s : mvp_late_termb_g lsc1 cmd q T s -> mvp_late_termb_g lsc2 cmd q T s.
Proof. rw /mvp_late_termb_g. move/andP => [-> h1]. exact (h _ _ _ h1). Qed.
Lemma mvp_late_fieldb_g_mono cmd q d : mvp_late_fieldb_g lsc1 cmd q d -> mvp_late_fieldb_g lsc2 cmd q d.
Proof. rw /mvp_late_fieldb_g. move/andP => [-> h1]. exact (h _ _ _ h1). Qed.
Lemma mvp_late_term1b_g_mono cmd Λ n T s : mvp_late_term1b_g lsc1 cmd Λ n T s -> mvp_late_term1b_g lsc2 cmd Λ n T s.
Proof. rw /mvp_late_term1b_g. move/andP => [-> h1]. exact (h _ _ _ h1). Qed.
Lemma mvp_late_field1b_g_mono cmd Λ g q d : mvp_late_field1b_g lsc1 cmd Λ g q d -> mvp_late_field1b_g lsc2 cmd Λ g q d.
Proof. exact (mvp_late_term1b_g_mono _ _ _ _ _). Qed.
End Mono.

Section Le.
Context (Σ : global_declarations) (lsc : context -> term -> Sort.t -> bool) (hle : mvp_lsc_le Σ lsc).

Lemma mvp_late_termb_g_of cmd q T s : mvp_copy_late_termb Σ cmd q T s -> mvp_late_termb_g lsc cmd q T s.
Proof. exact (mvp_late_termb_g_mono _ _ hle cmd q T s). Qed.
Lemma mvp_late_fieldb_g_of cmd q d : mvp_copy_late_fieldb Σ cmd q d -> mvp_late_fieldb_g lsc cmd q d.
Proof. exact (mvp_late_fieldb_g_mono _ _ hle cmd q d). Qed.
Lemma mvp_late_field1b_g_of cmd Λ g q d : mvp_copy_late_field1b Σ cmd Λ g q d -> mvp_late_field1b_g lsc cmd Λ g q d.
Proof. exact (mvp_late_field1b_g_mono _ _ hle cmd Λ g q d). Qed.
End Le.

(** The late-field test of the β key check: the gate's
    ([mvp_copy_late_lt]), or the abstract one, in the parameters or in the
    parameters and the first [mvp_slead target true k 0 A] fields. *)
Definition mvp_late_lt_g (lsc : context -> term -> Sort.t -> bool) (ue : option LevelSet.t) (Σ : global_declarations)
  (target : kername) (cmd : mutual_inductive_body) (k : mvp_key) (A : context) : nat -> context_decl -> bool :=
  fun q d =>
    if mvp_copy_late_lt ue Σ target cmd k A q d then true
    else if mvp_late_fieldb_g lsc cmd q d then true
    else let g := mvp_slead target true k 0 A in mvp_late_field1b_g lsc cmd (List.rev (firstn g A)) g q d.

Lemma mvp_late_lt_g_of lsc ue Σ target cmd k A q d :
  mvp_copy_late_lt ue Σ target cmd k A q d -> mvp_late_lt_g lsc ue Σ target cmd k A q d.
Proof. rw /mvp_late_lt_g. by move=> ->. Qed.

Lemma mvp_late_lt_g_spec lsc ue Σ (hle : mvp_lsc_le Σ lsc) target cmd k A q d :
  mvp_late_lt_g lsc ue Σ target cmd k A q d ->
  mvp_late_fieldb_g lsc cmd q d \/
  mvp_late_field1b_g lsc cmd (List.rev (firstn (mvp_slead target true k 0 A) A)) (mvp_slead target true k 0 A) q d.
Proof.
  rw /mvp_late_lt_g. destruct (mvp_copy_late_lt ue Σ target cmd k A q d) eqn:e.
  - intros _. destruct (mvp_copy_late_lt_spec ue Σ target cmd k A q d e) as [h|h].
    + left. exact (mvp_late_fieldb_g_of Σ lsc hle cmd q d h).
    + right. exact (mvp_late_field1b_g_of Σ lsc hle cmd _ _ q d h).
  - destruct (mvp_late_fieldb_g lsc cmd q d); [by left|]. cbv zeta. by right.
Qed.

(** The β-lead test at an abstract instance check. *)
Definition mvp_blead_gb (lic : context -> list term -> context -> bool) (target : kername)
  (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (fun c =>
    mvp_lead_ctorb_at_g lic k.1.1 cmd (mvp_blead target k 0 (List.rev c.(cstr_args))) bc c)
      bc.(ind_ctors)) cmd.(ind_bodies).

Lemma mvp_blead_gb_mono (ic1 ic2 : context -> list term -> context -> bool)
  (h : forall Γ ts Δ, ic1 Γ ts Δ -> ic2 Γ ts Δ) target k cmd :
  mvp_blead_gb ic1 target k cmd -> mvp_blead_gb ic2 target k cmd.
Proof.
  rw /mvp_blead_gb. move=> /forallb_forall hb. apply forallb_forall => bc hbc.
  move: (hb bc hbc) => /forallb_forall hc. apply forallb_forall => c hc'.
  exact (mvp_lead_ctorb_at_g_mono _ _ h k.1.1 cmd _ bc c (hc c hc')).
Qed.

(** The β key check at an abstract lead check and an abstract late-field
    check, and the one that tries the gate's first. *)
Definition mvp_beta_key_okb_wylr_g (lic : context -> list term -> context -> bool)
  (lsc : context -> term -> Sort.t -> bool) (ue : option LevelSet.t)
  (Σ : global_declarations) (target : kername) (md : mutual_inductive_body) (alt : nat -> term -> Sort.t -> bool)
  (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_late_lt_g lsc ue Σ target cmd k A) alt fd m cd k false 0 A)
  then match fd with Some _ => if mvp_extb then mvp_blead_gb lic target k cmd else false | None => false end
  else false.

Definition mvp_beta_key_okb_wylx_g (lic : context -> list term -> context -> bool)
  (lsc : context -> term -> Sort.t -> bool) (ue : option LevelSet.t)
  (Σ : global_declarations) (target : kername) (md : mutual_inductive_body) (alt : nat -> term -> Sort.t -> bool)
  (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_beta_key_okb_wyl ue Σ target md true alt fd m cd k cmd then true
  else mvp_beta_key_okb_wylr_g lic lsc ue Σ target md alt fd m cd k cmd.

Lemma mvp_beta_key_okb_wylx_g_of lic lsc ue Σ target md alt fd m cd k cmd :
  mvp_beta_key_okb_wyl ue Σ target md true alt fd m cd k cmd = true ->
  mvp_beta_key_okb_wylx_g lic lsc ue Σ target md alt fd m cd k cmd = true.
Proof. rw /mvp_beta_key_okb_wylx_g. by move=> ->. Qed.

Lemma mvp_late_lt_allb lsc ue Σ target md alt fd m cd k cmd :
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_copy_late_lt ue Σ target cmd k A) alt fd m cd k false 0 A) = true ->
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_late_lt_g lsc ue Σ target cmd k A) alt fd m cd k false 0 A) = true.
Proof.
  move/(mvp_ctors_allb_spec cmd _) => h. apply/(mvp_ctors_allb_spec cmd _) => bc c hb hc.
  exact (mvp_beta_fieldsb_wl_mono ue Σ target md _ _ (mvp_late_lt_g_of lsc ue Σ target cmd k _) _ _ _ _ _ _ _ _ (h bc c hb hc)).
Qed.

Lemma mvp_beta_key_okb_wylx_g_inv lic lsc ue Σ target md alt fd m cd k cmd :
  mvp_beta_key_okb_wylx_g lic lsc ue Σ target md alt fd m cd k cmd = true ->
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_late_lt_g lsc ue Σ target cmd k A) alt fd m cd k false 0 A) = true /\
  (mvp_beta_idx_okb_y Σ target true fd k cmd = true \/ mvp_blead_gb lic target k cmd = true).
Proof.
  rw /mvp_beta_key_okb_wylx_g /mvp_beta_key_okb_wylr_g.
  destruct (mvp_beta_key_okb_wyl ue Σ target md true alt fd m cd k cmd) eqn:e.
  - move=> _. move: e. rw /mvp_beta_key_okb_wyl. move/andP => [h1 h2].
    split; [exact (mvp_late_lt_allb lsc _ _ _ _ _ _ _ _ _ _ h1)|left; exact h2].
  - destruct (mvp_ctors_allb cmd _) eqn:e1; [|discriminate]. destruct fd; [|discriminate]. destruct mvp_extb; [|discriminate].
    intros h. split; [reflexivity|right; exact h].
Qed.

(** ** The order test with the general late test (run 119, D118-3)

    [mvp_copy_orderb] asks every block-free field placed after a recursive
    field to be closed and strictly checked in the parameters.  The copy
    typing chain only needs, for such a field, the late test it already
    accepts after a β field: closed in the parameters, or in the parameters
    and the leading fields ([mvp_late_lt_g]).  [mvp_order_gb] is the old
    test, or (lazy [if]) that one. *)
Fixpoint mvp_late_fieldsb_g (ltf : nat -> context_decl -> bool) (C : kername) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (if negb (no_ind_occ C d.(decl_type)) then true else if negb seen then true else ltf q d)
    && mvp_late_fieldsb_g ltf C (seen || negb (no_ind_occ C d.(decl_type))) (S q) T
  end.

Lemma mvp_late_fieldsb_g_spec (ltf : nat -> context_decl -> bool) C T : forall seen q, mvp_late_fieldsb_g ltf C seen q T ->
  forall Ξ1 d Ξ2, T = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
  seen || negb (forallb (fun e => no_ind_occ C e.(decl_type)) Ξ1) ->
  ltf (q + #|Ξ1|) d.
Proof.
  induction T as [|d0 T IH]; intros seen q h Ξ1 d Ξ2 e hno hs; [destruct Ξ1; discriminate|].
  cbn [mvp_late_fieldsb_g] in h. move/andP: h => [h0 h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r. cbn in hs. rw orb_false_r in hs.
    move: h0. by rw hno hs.
  - injection e as -> e. cbn [length]. rw -Nat.add_succ_comm. apply (IH _ _ h1 Ξ1 d Ξ2 e hno).
    move: hs. cbn [forallb]. destruct seen, (no_ind_occ C e0.(decl_type)); cbn; auto.
Qed.

Lemma mvp_late_fieldsb_g_of (ltf : nat -> context_decl -> bool) Σ C cmd (h : forall q d, mvp_copy_late_fieldb Σ cmd q d -> ltf q d) T : forall seen q,
  mvp_copy_late_fieldsb Σ C cmd seen q T -> mvp_late_fieldsb_g ltf C seen q T.
Proof.
  induction T as [|d0 T IH]; intros seen q; [reflexivity|].
  cbn [mvp_copy_late_fieldsb mvp_late_fieldsb_g]. move/andP => [h0 h1]. apply/andP; split; [|exact (IH _ _ h1)].
  destruct (negb (no_ind_occ C d0.(decl_type))); [reflexivity|]. destruct (negb seen); [reflexivity|].
  apply h. exact h0.
Qed.

Definition mvp_order_gb (lsc : context -> term -> Sort.t -> bool) (ue : option LevelSet.t) (Σ : global_declarations)
  (target : kername) (C : kername) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c =>
    let A := List.rev c.(cstr_args) in
    (if mvp_copy_late_fieldsb Σ C cmd false 0 A then true
     else mvp_late_fieldsb_g (mvp_late_lt_g lsc ue Σ target cmd k A) C false 0 A) &&
    mvp_copy_pi_domsb Σ C cmd 0 A)
    b.(ind_ctors)) cmd.(ind_bodies).

Lemma mvp_order_gb_of lsc ue Σ target C k cmd : mvp_copy_orderb Σ C cmd -> mvp_order_gb lsc ue Σ target C k cmd.
Proof.
  rw /mvp_copy_orderb /mvp_order_gb. move=> h. apply/forallb_forall => b hb. apply/forallb_forall => c hc.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc) /andP [h1 h2]. cbv zeta. by rw h1 h2.
Qed.

Lemma mvp_order_gb_spec lsc ue Σ (hle : mvp_lsc_le Σ lsc) target C k cmd : mvp_order_gb lsc ue Σ target C k cmd ->
  forall b c, In b cmd.(ind_bodies) -> In c b.(ind_ctors) ->
  forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
  forallb (fun e => no_ind_occ C e.(decl_type)) Ξ1 = false ->
  mvp_late_fieldb_g lsc cmd #|Ξ1| d \/
  mvp_late_field1b_g lsc cmd (List.rev (firstn (mvp_slead target true k 0 (List.rev c.(cstr_args))) (List.rev c.(cstr_args))))
    (mvp_slead target true k 0 (List.rev c.(cstr_args))) #|Ξ1| d.
Proof.
  move=> h b c hb hc Ξ1 d Ξ2 e hno hf.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc). cbv zeta. move/andP => [h _].
  destruct (mvp_copy_late_fieldsb Σ C cmd false 0 (List.rev c.(cstr_args))) eqn:e0.
  - left. apply (mvp_late_fieldb_g_of Σ lsc hle).
    exact (mvp_copy_late_fieldsb_spec _ _ _ _ false 0 e0 Ξ1 d Ξ2 e hno ltac:(by rw hf)).
  - apply (mvp_late_lt_g_spec lsc ue Σ hle target cmd k).
    exact (mvp_late_fieldsb_g_spec _ _ _ false 0 h Ξ1 d Ξ2 e hno ltac:(by rw hf)).
Qed.

Lemma mvp_order_gb_pi lsc ue Σ target C k cmd : mvp_order_gb lsc ue Σ target C k cmd ->
  forall b c, In b cmd.(ind_bodies) -> In c b.(ind_ctors) ->
  forall Ξ1 d Ξ2 na s1 s2 X b' idx, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
  mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b' idx ->
  mvp_copy_late_termb Σ cmd #|Ξ1| X s1 /\
  exists cb, nth_error cmd.(ind_bodies) b' = Some cb /\ cb.(ind_sort) = s2 /\ Sort.sort_of_product s1 s2 = d.(decl_sort).
Proof.
  move=> h b c hb hc Ξ1 d Ξ2 na s1 s2 X b' idx e hcl.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc). cbv zeta. move/andP => [_ h].
  exact (mvp_copy_pi_domsb_spec _ _ _ _ 0 h Ξ1 d Ξ2 na s1 s2 X b' idx e hcl).
Qed.

(** Monotone in the sort check. *)
Lemma mvp_late_lt_g_mono (lsc1 lsc2 : context -> term -> Sort.t -> bool) (h : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s) ue Σ target cmd k A q d :
  mvp_late_lt_g lsc1 ue Σ target cmd k A q d -> mvp_late_lt_g lsc2 ue Σ target cmd k A q d.
Proof.
  rw /mvp_late_lt_g. case: mvp_copy_late_lt => //.
  destruct (mvp_late_fieldb_g lsc1 cmd q d) eqn:e1.
  - by rw (mvp_late_fieldb_g_mono lsc1 lsc2 h cmd q d e1).
  - move=> e2. case: (mvp_late_fieldb_g lsc2 cmd q d) => //.
    exact (mvp_late_field1b_g_mono lsc1 lsc2 h cmd _ _ q d e2).
Qed.

Lemma mvp_late_fieldsb_g_mono (lt1 lt2 : nat -> context_decl -> bool) (h : forall q d, lt1 q d -> lt2 q d) C T : forall seen q,
  mvp_late_fieldsb_g lt1 C seen q T -> mvp_late_fieldsb_g lt2 C seen q T.
Proof.
  induction T as [|d0 T IH]; intros seen q; [reflexivity|].
  cbn [mvp_late_fieldsb_g]. move/andP => [h0 h1]. apply/andP; split; [|exact (IH _ _ h1)].
  destruct (negb (no_ind_occ C d0.(decl_type))); [reflexivity|]. destruct (negb seen); [reflexivity|].
  apply h. exact h0.
Qed.

Lemma mvp_order_gb_mono (lsc1 lsc2 : context -> term -> Sort.t -> bool) (h : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s) ue Σ target C k cmd :
  mvp_order_gb lsc1 ue Σ target C k cmd -> mvp_order_gb lsc2 ue Σ target C k cmd.
Proof.
  rw /mvp_order_gb. move=> h0. apply/forallb_forall => b hb. apply/forallb_forall => c hc.
  move/forallb_forall: h0 => /(_ b hb) /forallb_forall /(_ c hc). cbv zeta. move/andP => [h1 h2].
  apply/andP; split; [|exact h2]. move: h1. case: mvp_copy_late_fieldsb => //.
  apply mvp_late_fieldsb_g_mono. intros q d. apply mvp_late_lt_g_mono. exact h.
Qed.

End LateG.

(* ---- run 212: merged from NestedMvpS2L.v ---- *)
Module NestedMvpS2L.
(** * Run 151: the per-key lifted-reference check with a late sort check

    [mvp_s2_key_okb] (NestedMvpTarget.v) reads the late fixed fields of a
    container with lifted references through the strict check of the gate,
    [mvp_copy_late_fieldb] (empty instance).  Here the same check with the
    late conjunct read through a sort check [lsc]
    ([mvp_late_fieldb_g lsc], NestedMvpLateG.v), so that the born route can
    use the polymorphic-instance check [mvp_lsc_p] (NestedMvpBornLp.v).

    - [mvp_s2_key_okb_l lsc]: the check; [mvp_s2_key_okb_l_of]: the strict
      check implies it for every [lsc] above the strict sort check;
    - [mvp_s2_key_okb_l_up], [mvp_s2_key_okb_l_spec]: the two facts the
      constructor typing uses, as for the strict check. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpTarget.
Set Default Goal Selector "!".

Section S2L.
Context {orc : mvp_orc}.
Context (lsc : context -> term -> Sort.t -> bool) (target : kername).

Fixpoint mvp_s2_fieldsb_l (b : bool) (k : mvp_key) (cmd : mutual_inductive_body) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    (if mvp_s2_fb target b k q dc then mvp_s2_relb (mvp_beta_spec k q dc.(decl_type)) dc else true) &&
    (if seen then
       (if no_ind_occ k.1.1 dc.(decl_type) then
          (if mvp_is_betab target k q dc then true else mvp_late_fieldb_g lsc cmd q dc)
        else true)
     else true) &&
    mvp_s2_fieldsb_l b k cmd (if seen then true else mvp_s2_fb target b k q dc) (S q) T
  end.

Definition mvp_s2_key_okb_l (b : bool) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if b then
    (if mvp_ctors_allb cmd (mvp_s2_sortsb target b k 0) then
       (if mvp_ctors_allb cmd (mvp_no_s2b target b k 0) then true
        else if mvp_cmd_index_freeb cmd then mvp_ctors_allb cmd (mvp_s2_fieldsb_l b k cmd false 0) else false)
     else false)
  else true.

(** The strict check is an instance. *)
Lemma mvp_s2_fieldsb_l_of (Σ : global_declarations) (hle : mvp_lsc_le Σ lsc) b k cmd T :
  forall seen q, mvp_s2_fieldsb Σ target b k cmd seen q T -> mvp_s2_fieldsb_l b k cmd seen q T.
Proof.
  induction T as [|dc T IH]; intros seen q; [reflexivity|].
  cbn [mvp_s2_fieldsb mvp_s2_fieldsb_l]. move/andP => [/andP [h0 h1] h2].
  rw h0 (IH _ _ h2) andbT /=.
  destruct seen; [|reflexivity]. destruct (no_ind_occ _ _); [|reflexivity].
  destruct (mvp_is_betab target k q dc); [reflexivity|].
  exact (mvp_late_fieldb_g_of Σ lsc hle cmd q dc h1).
Qed.

Lemma mvp_s2_key_okb_l_of (Σ : global_declarations) (hle : mvp_lsc_le Σ lsc) b k cmd :
  mvp_s2_key_okb Σ target b k cmd = true -> mvp_s2_key_okb_l b k cmd = true.
Proof.
  rw /mvp_s2_key_okb /mvp_s2_key_okb_l. destruct b; [|done].
  destruct (mvp_ctors_allb cmd (mvp_s2_sortsb target true k 0)); [|done].
  destruct (mvp_ctors_allb cmd (mvp_no_s2b target true k 0)); [done|].
  destruct (mvp_cmd_index_freeb cmd); [|done].
  move/mvp_ctors_allb_spec => h. apply/mvp_ctors_allb_spec => bd c hbd hc.
  exact (mvp_s2_fieldsb_l_of Σ hle _ _ _ _ _ _ (h bd c hbd hc)).
Qed.

Lemma mvp_s2_key_okb_l_up b k cmd : mvp_s2_key_okb_l b k cmd = true ->
  forall bd c i d s0, In bd cmd.(ind_bodies) -> In c bd.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_s2b target b (mvp_beta_spec k i d.(decl_type)) = true ->
  mvp_up_src (mvp_beta_spec k i d.(decl_type)) = Some s0 -> mvp_up_chain s0 d.(decl_sort)@[k.1.2].
Proof.
  rw /mvp_s2_key_okb_l. intros h bd c i d s0 hbd hc hn hs he.
  destruct b; [|discriminate hs].
  destruct (mvp_ctors_allb cmd (mvp_s2_sortsb target true k 0)) eqn:hso; [|discriminate h].
  have hf := proj1 (mvp_ctors_allb_spec cmd _) hso bd c hbd hc.
  exact (mvp_up_chainb_spec _ _ _ (mvp_s2_sortsb_spec target _ _ _ 0 hf i d hn hs) he).
Qed.

Lemma mvp_s2_fieldsb_l_spec b k cmd T : forall seen q, mvp_s2_fieldsb_l b k cmd seen q T ->
  forall Ξ1 dc Ξ2, T = Ξ1 ++ dc :: Ξ2 ->
  (mvp_s2_fb target b k (q + #|Ξ1|) dc -> mvp_s2_relb (mvp_beta_spec k (q + #|Ξ1|) dc.(decl_type)) dc) /\
  (no_ind_occ k.1.1 dc.(decl_type) -> mvp_is_betab target k (q + #|Ξ1|) dc = false ->
   seen || negb (mvp_no_s2b target b k q Ξ1) -> mvp_late_fieldb_g lsc cmd (q + #|Ξ1|) dc).
Proof.
  induction T as [|d0 T IH]; intros seen q h Ξ1 dc Ξ2 e; [destruct Ξ1; discriminate|].
  cbn [mvp_s2_fieldsb_l] in h. move/andP: h => [/andP [hf h0] h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r. split.
    + intros hs. move: hf. by rw hs.
    + intros hno hb hs. cbn in hs. rw orb_false_r in hs. move: h0. by rw hs hno hb.
  - injection e as -> e. cbn [length]. rw -Nat.add_succ_comm.
    destruct (IH _ _ h1 Ξ1 dc Ξ2 e) as [IH1 IH2]. split; [exact IH1|].
    intros hno hb hs. apply (IH2 hno hb). move: hs. cbn [mvp_no_s2b].
    destruct seen, (mvp_s2_fb target b k q e0); cbn; auto.
Qed.

Lemma mvp_s2_key_okb_l_spec b k cmd : mvp_s2_key_okb_l b k cmd = true ->
  forall bd c, In bd cmd.(ind_bodies) -> In c bd.(ind_ctors) ->
  (mvp_cmd_index_freeb cmd = true \/
   mvp_slead target b k 0 (List.rev c.(cstr_args)) = mvp_blead target k 0 (List.rev c.(cstr_args))) /\
  forall Ξ1 dc Ξ2, List.rev c.(cstr_args) = Ξ1 ++ dc :: Ξ2 ->
  (mvp_s2_fb target b k #|Ξ1| dc = true -> mvp_s2_relb (mvp_beta_spec k #|Ξ1| dc.(decl_type)) dc = true) /\
  (no_ind_occ k.1.1 dc.(decl_type) = true -> mvp_is_betab target k #|Ξ1| dc = false ->
   mvp_no_s2b target b k 0 Ξ1 = false -> mvp_late_fieldb_g lsc cmd #|Ξ1| dc = true).
Proof.
  rw /mvp_s2_key_okb_l. intros h0 bd c hbd hc.
  have h : (if b then (if mvp_ctors_allb cmd (mvp_no_s2b target b k 0) then true
     else if mvp_cmd_index_freeb cmd then mvp_ctors_allb cmd (mvp_s2_fieldsb_l b k cmd false 0) else false)
    else true) = true.
  { destruct b; [|reflexivity]. destruct (mvp_ctors_allb cmd (mvp_s2_sortsb target true k 0)); [exact h0|discriminate h0]. }
  clear h0.
  have [hno|[eb hno]] : mvp_ctors_allb cmd (mvp_no_s2b target b k 0) = true \/
    (b = true /\ mvp_ctors_allb cmd (mvp_no_s2b target b k 0) = false).
  { destruct b.
    - destruct (mvp_ctors_allb _ _); [now left|now right].
    - left. apply (proj2 (mvp_ctors_allb_spec cmd _)). intros b0 c0 _ _. apply mvp_no_s2b_false. }
  - have hn := proj1 (mvp_ctors_allb_spec cmd _) hno bd c hbd hc. split.
    + right. exact (mvp_slead_no_s2 target _ _ _ _ hn).
    + intros Ξ1 dc Ξ2 e. destruct (mvp_no_s2b_spec target _ _ _ _ hn Ξ1 dc Ξ2 e) as [h1 h2]. cbn in h1. split.
      * rw h1. discriminate.
      * intros _ _ h3. rw h2 in h3. discriminate.
  - subst b. rw hno in h. destruct (mvp_cmd_index_freeb cmd) eqn:hfr; [|discriminate]. split; [now left|].
    have hf := proj1 (mvp_ctors_allb_spec cmd _) h bd c hbd hc.
    intros Ξ1 dc Ξ2 e. destruct (mvp_s2_fieldsb_l_spec _ _ _ _ _ _ hf Ξ1 dc Ξ2 e) as [h1 h2]. cbn in h1, h2. split.
    + exact h1.
    + intros a1 a2 a3. apply (h2 a1 a2). by rw a3.
Qed.
End S2L.
End NestedMvpS2L.
