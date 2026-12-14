(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContainerFam.

(** * Run 254: the semantic premises of the generic containers, by computation

    Additive, outside the [Include] chain of the theories.  The premises
    [hnpars], [hpar], [hmono] and [hΨ] of [container_inv_gen] and
    [ccomp_fam_gen] follow from one boolean, [cont_posb]: the parameters are
    block-free and every constructor telescope is positive in the decidable
    let-free fragment of [postel]. *)

Module ModelContOk (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelContainerFam.ModelContainerFam Z C.
Import L.
Set Default Goal Selector "!".

(** ** A decidable fragment of [mpos_arg] and [postel] *)

Fixpoint mposb (kn : kername) (mdecl : mutual_inductive_body) (t : term) : bool :=
  no_ind_occ kn t ||
  match t with
  | tInd ind u l =>
      (inductive_mind ind == kn) && (u == abstract_ind_instance mdecl) &&
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => (#|l| =? ind_realargs idecl) && forallb (no_ind_occ kn) l
      | None => false
      end
  | tProd _ _ _ ty ty' => no_ind_occ kn ty && mposb kn mdecl ty'
  | tUp _ _ ty => mposb kn mdecl ty
  | _ => false
  end.

Lemma mposb_sound kn mdecl t : forall Γ, mposb kn mdecl t -> mpos_arg kn mdecl Γ t.
Proof.
  induction t; intros Γ h; unfold mposb in h; fold mposb in h;
    match goal with |- mpos_arg _ _ _ ?t => destruct (no_ind_occ kn t) eqn:hno end;
    try solve [apply mpos_closed; exact hno]; cbn in h; try discriminate;
    match goal with
    | |- mpos_arg _ _ _ (tProd _ _ _ _ _) =>
        rtoProp; apply mpos_ass; [assumption|]; apply IHt2; assumption
    | |- mpos_arg _ _ _ (tUp _ _ _) => apply mpos_up; apply IHt; exact h
    | |- mpos_arg _ _ _ (tInd _ _ _) => idtac
    end.
  match goal with |- mpos_arg _ _ _ (tInd ?i ?v ?a) => rename i into ind; rename v into u; rename a into args end.
  destruct (inductive_mind ind == kn) eqn:hk; [|discriminate].
  destruct (u == abstract_ind_instance mdecl) eqn:hu; [|discriminate].
  apply eqb_eq in hk. apply eqb_eq in hu. subst u. cbn in h.
  destruct (nth_error _ _) as [idecl|] eqn:hi; [|discriminate].
  move: h => /andP [/Nat.eqb_spec hl hf].
  apply (mpos_concl kn mdecl Γ args ind idecl hl); [|split; assumption].
  apply forallb_All. exact hf.
Qed.

Fixpoint postelb (kn : kername) (mdecl : mutual_inductive_body) (n : nat) (T : list context_decl) (t : term) : bool :=
  match T with
  | [] => match t with
          | tInd _ _ args => forallb (fun a => closedn n a && no_ind_occ kn a) args
          | _ => true
          end
  | d :: T => match d.(decl_body) with
              | None => mposb kn mdecl d.(decl_type) && postelb kn mdecl n T t
              | Some _ => false
              end
  end.

Definition dummy_ctx (n : nat) : context :=
  repeat (vass {| binder_name := nAnon; binder_relevance := Relevant |} Sort.type0 (tSort Sort.type0)) n.

Lemma postelb_sound kn mdecl i n T t : postelb kn mdecl n T t -> postel kn mdecl i T t.
Proof.
  induction T as [|d T IH]; cbn.
  - intros h. apply (pt_nil _ _ _ (empty_ext empty_global_env) (dummy_ctx n)).
    intros ind u args ->. apply forallb_All in h. eapply All_impl; [exact h|].
    intros a ha. constructor. unfold no_block_occ, dummy_ctx. rw repeat_length. exact ha.
  - destruct (decl_body d) eqn:hb; [discriminate|]. move/andP => [hm ht].
    apply (pt_ass _ _ _ [] d T t hb (mposb_sound _ _ _ [] hm) (IH ht)).
Qed.

(** ** The block check *)

Fixpoint allj {A} (f : nat -> A -> bool) (j : nat) (l : list A) : bool :=
  match l with
  | [] => true
  | x :: l => f j x && allj f (S j) l
  end.

Lemma allj_nth {A} (f : nat -> A -> bool) l : forall j k x, allj f j l -> nth_error l k = Some x -> f (j + k) x.
Proof.
  induction l as [|y l IH]; intros j k x h hk; [destruct k; discriminate|].
  cbn in h. move/andP: h => [hy hl]. destruct k as [|k]; cbn in hk.
  - injection hk as <-. rw Nat.add_0_r. exact hy.
  - rw -Nat.add_succ_comm. exact (IH _ _ _ hl hk).
Qed.

Definition params_nooccb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun d => no_ind_occ kn d.(decl_type) && option_default (no_ind_occ kn) d.(decl_body) true)
    mdecl.(ind_params).

Definition block_postelb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  allj (fun j idecl => forallb (fun cdecl =>
      postelb kn mdecl (#|ptel mdecl| + #|ctel cdecl|) (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl))
    idecl.(ind_ctors)) 0 mdecl.(ind_bodies).

(** The positivity check of a container block. *)
Definition cont_posb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  (mdecl.(ind_npars) =? context_assumptions mdecl.(ind_params)) && params_nooccb kn mdecl &&
  block_postelb kn mdecl.

Section ContPos.
Context (gb : genv) (kn : kername) (mdecl : mutual_inductive_body) (hok : cont_posb kn mdecl).

Lemma cont_hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params).
Proof. move: hok => /andP [/andP [/Nat.eqb_spec h _] _]. exact h. Qed.

Lemma cont_hp : params_nooccb kn mdecl.
Proof. move: hok => /andP [/andP [_ h] _]. exact h. Qed.

Lemma cont_hb : block_postelb kn mdecl.
Proof. move: hok => /andP [_ h]. exact h. Qed.

Lemma cont_hpar R R' w : tagree (gV gb kn mdecl R) w (gV gb kn mdecl R') w (ptel mdecl).
Proof.
  have hp := cont_hp.
  apply (tagree_noocc (gV gb kn mdecl R) (gV gb kn mdecl R') w kn _ (fun _ _ _ => eqS_refl _) (gV_agree gb kn mdecl R R')).
  unfold ptel. apply Forall_rev. apply forallb_Forall in hp. eapply Forall_impl; [exact hp|].
  intros d hd. move/andP: hd => [h1 h2]. split; assumption.
Qed.

Lemma cont_hpos j idecl k cdecl : nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl).
Proof.
  intros hj hk. have hb := cont_hb.
  have h := allj_nth _ _ _ _ _ hb hj. cbn in h.
  apply forallb_Forall in h. eapply Forall_forall in h; [|exact (nth_error_In _ _ hk)].
  exact (postelb_sound _ _ _ _ _ _ h).
Qed.

Lemma cont_hmono : ctor_mono gb kn mdecl.
Proof. exact (ctor_mono_of_postel gb kn mdecl cont_hnpars cont_hpos). Qed.

Lemma cont_hΨ R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
  vfam_le (blockΨ gb kn mdecl R) (blockΨ gb kn mdecl S).
Proof.
  intros _ _ below. exact (blockΨ_mono_all gb kn mdecl cont_hnpars cont_hpar R S
    (ctor_fits_vmono gb kn mdecl cont_hnpars cont_hpos) below).
Qed.
End ContPos.

(** ** Smallness of the free fields and of the parameter prefix, by computation

    A free field is small when it is a variable or an inductive of the
    environment, known small on small arguments ([ok]), applied to small
    fields. *)

Lemma bool_l {a b : bool} : a && b -> a.
Proof. by case: a. Qed.
Lemma bool_r {a b : bool} : a && b -> b.
Proof. by case: a. Qed.

Fixpoint fsmallb (ok : inductive -> Instance.t -> nat -> bool) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tInd ind u args => if ok ind u #|args| then forallb (fsmallb ok) args else false
  | _ => false
  end.

Section FSmall.
Context (gb : genv) (w : valuation) (n : nat) (ok : inductive -> Instance.t -> nat -> bool)
  (hok : forall ind u args, ok ind u #|args| -> (forall i, nth i args ∅ ∈ 𝕍 n) -> gb.(g_ind) ind u w args ∈ 𝕍 n).

Fixpoint fsmallb_sound t : forall γ, fsmallb ok t -> (forall m, γ m ∈ 𝕍 n) -> interp gb w γ t ∈ 𝕍 n.
Proof.
  destruct t; intros γ h hγ; cbn in h; try discriminate.
  - exact (hγ _).
  - cbn. apply hok; [rw length_map; exact (bool_l h)|]. have ha := bool_r h. clear h.
    match goal with |- forall i, nth i (map _ ?l) ∅ ∈ _ => induction l as [|a l IHl] end;
      intros [|i]; cbn in *; try apply empty_in_univ.
    + exact (fsmallb_sound a γ (bool_l ha) hγ).
    + exact (IHl (bool_r ha) i).
Qed.
End FSmall.

(** The fields not read by a view ([skip]) are small.  Run 263: for any
    term check [fs] sound on a guard set [H] ([fields_smallgb]); the
    inductive oracle [ok] is the instance [fsmallb ok], sound everywhere. *)
Definition fields_smallgb (fs : term -> bool) (skip : nat -> term -> bool) (nq : nat)
    (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => forallb (fun cdecl =>
      allj (fun i d => if skip (nq + i) d.(decl_type) then true else fs d.(decl_type)) 0 (ctel cdecl))
    idecl.(ind_ctors)) mdecl.(ind_bodies).

Definition fields_smallb (ok : inductive -> Instance.t -> nat -> bool) (skip : nat -> term -> bool) (nq : nat)
    (mdecl : mutual_inductive_body) : bool :=
  fields_smallgb (fsmallb ok) skip nq mdecl.

(** The soundness of a term check on a guard set. *)
Definition fs_sound (gb : genv) (nw : valuation -> nat) (H : valuation -> Prop) (fs : term -> bool) : SProp :=
  forall w γ t, H w -> fs t -> (forall m, γ m ∈ 𝕍 (nw w)) -> interp gb w γ t ∈ 𝕍 (nw w).

(** Run 264: the weaker soundness of a check on the types of parameters:
    the inhabitants of an accepted type are small (the type itself need not be). *)
Definition qs_sound (gb : genv) (nw : valuation -> nat) (H : valuation -> Prop) (qb : term -> bool) : SProp :=
  forall w γ t x, H w -> qb t -> (forall m, γ m ∈ 𝕍 (nw w)) -> x ∈ interp gb w γ t -> x ∈ 𝕍 (nw w).

Lemma fs_qs_sound gb nw H fs : fs_sound gb nw H fs -> qs_sound gb nw H fs.
Proof. intros h w γ t x hw ht hγ hx. exact (ZFuniv_trans _ _ _ hx (h w γ t hw ht hγ)). Qed.

Lemma fsmallb_fs_soundG (gb : genv) (nw : valuation -> nat) (H : valuation -> Prop)
  (ok : inductive -> Instance.t -> nat -> bool)
  (hok : forall w, H w -> forall ind u args, ok ind u #|args| -> (forall i, nth i args ∅ ∈ 𝕍 (nw w)) ->
     gb.(g_ind) ind u w args ∈ 𝕍 (nw w)) :
  fs_sound gb nw H (fsmallb ok).
Proof. intros w γ t hw h hγ. exact (fsmallb_sound gb w (nw w) ok (hok w hw) t γ h hγ). Qed.

Lemma fsmallb_fs_sound (gb : genv) (nw : valuation -> nat) (ok : inductive -> Instance.t -> nat -> bool)
  (hok : forall w ind u args, ok ind u #|args| -> (forall i, nth i args ∅ ∈ 𝕍 (nw w)) -> gb.(g_ind) ind u w args ∈ 𝕍 (nw w)) :
  fs_sound gb nw (fun _ => True) (fsmallb ok).
Proof. exact (fsmallb_fs_soundG gb nw _ ok (fun w _ => hok w)). Qed.

Lemma fs_sound_orb gb nw H fs1 fs2 : fs_sound gb nw H fs1 -> fs_sound gb nw H fs2 ->
  fs_sound gb nw H (fun t => fs1 t || fs2 t).
Proof.
  intros h1 h2 w γ t hw h hγ. destruct (fs1 t) eqn:e.
  - exact (h1 w γ t hw e hγ).
  - exact (h2 w γ t hw h hγ).
Qed.

Lemma fields_smallgb_sound (gb : genv) (nw : valuation -> nat) (H : valuation -> Prop) (fs : term -> bool)
  (skip : nat -> term -> bool) (nq : nat) (mdecl : mutual_inductive_body)
  (hfs0 : fs_sound gb nw H fs) (hb : fields_smallgb fs skip nq mdecl) :
  forall w j idecl k cdecl i d γ, H w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
    skip (nq + i) d.(decl_type) = false ->
    (forall m, γ m ∈ 𝕍 (nw w)) -> interp gb w γ d.(decl_type) ∈ 𝕍 (nw w).
Proof.
  intros w j idecl k cdecl i d γ hw hj hk hi hs hγ.
  have hd : fs d.(decl_type).
  { apply forallb_Forall in hb. eapply Forall_forall in hb; [|exact (nth_error_In _ _ hj)].
    apply forallb_Forall in hb. eapply Forall_forall in hb; [|exact (nth_error_In _ _ hk)].
    have h := allj_nth _ _ _ _ _ hb hi. cbn in h. rw hs in h. exact h. }
  exact (hfs0 w γ _ hw hd hγ).
Qed.

Lemma fields_smallb_sound (gb : genv) (nw : valuation -> nat) (ok : inductive -> Instance.t -> nat -> bool)
  (skip : nat -> term -> bool) (nq : nat) (mdecl : mutual_inductive_body)
  (hok : forall w ind u args, ok ind u #|args| -> (forall i, nth i args ∅ ∈ 𝕍 (nw w)) -> gb.(g_ind) ind u w args ∈ 𝕍 (nw w))
  (hb : fields_smallb ok skip nq mdecl) :
  forall w j idecl k cdecl i d γ, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
    skip (nq + i) d.(decl_type) = false ->
    (forall m, γ m ∈ 𝕍 (nw w)) -> interp gb w γ d.(decl_type) ∈ 𝕍 (nw w).
Proof.
  intros w j idecl k cdecl i d γ.
  exact (fields_smallgb_sound gb nw _ _ skip nq mdecl (fsmallb_fs_sound gb nw ok hok) hb w j idecl k cdecl i d γ I).
Qed.

(** The two views of the generic containers. *)
Definition skipF kn mdecl p1 (k : nat) (t : term) : bool :=
  match fview kn mdecl k t, rviewF kn mdecl p1 k t with None, None => false | _, _ => true end.
Definition skipG kn mdecl (k : nat) (t : term) : bool :=
  is_par k t || match rview kn mdecl k t with None => false | Some _ => true end.

Lemma fields_hfsF (gb : genv) (nw : valuation -> nat) (ok : inductive -> Instance.t -> nat -> bool) kn mdecl (p1 nq : nat)
  (hok : forall w ind u args, ok ind u #|args| -> (forall i, nth i args ∅ ∈ 𝕍 (nw w)) -> gb.(g_ind) ind u w args ∈ 𝕍 (nw w))
  (hb : fields_smallb ok (skipF kn mdecl p1) nq mdecl) :
  forall w j idecl k cdecl i d γ, nth_error mdecl.(ind_bodies) j = Some idecl ->
     nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
     fview kn mdecl (nq + i) d.(decl_type) = None -> rviewF kn mdecl p1 (nq + i) d.(decl_type) = None ->
     (forall m, γ m ∈ 𝕍 (nw w)) -> interp gb w γ d.(decl_type) ∈ 𝕍 (nw w).
Proof.
  intros w j idecl k cdecl i d γ hj hk hi hf hr.
  apply (fields_smallb_sound gb nw ok _ nq mdecl hok hb w j idecl k cdecl i d γ hj hk hi).
  unfold skipF. rw hf hr. reflexivity.
Qed.

(** The same on a guard set, for a term check [fs]. *)
Lemma fields_hfsFg (gb : genv) (nw : valuation -> nat) (H : valuation -> Prop) (fs : term -> bool) kn mdecl (p1 nq : nat)
  (hfs0 : fs_sound gb nw H fs) (hb : fields_smallgb fs (skipF kn mdecl p1) nq mdecl) :
  forall w j idecl k cdecl i d γ, H w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
     nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
     fview kn mdecl (nq + i) d.(decl_type) = None -> rviewF kn mdecl p1 (nq + i) d.(decl_type) = None ->
     (forall m, γ m ∈ 𝕍 (nw w)) -> interp gb w γ d.(decl_type) ∈ 𝕍 (nw w).
Proof.
  intros w j idecl k cdecl i d γ hw hj hk hi hf hr.
  apply (fields_smallgb_sound gb nw H fs _ nq mdecl hfs0 hb w j idecl k cdecl i d γ hw hj hk hi).
  unfold skipF. rw hf hr. reflexivity.
Qed.

Lemma fields_hfsG (gb : genv) (nw : valuation -> nat) (ok : inductive -> Instance.t -> nat -> bool) kn mdecl (pk : nat)
  (hok : forall w ind u args, ok ind u #|args| -> (forall i, nth i args ∅ ∈ 𝕍 (nw w)) -> gb.(g_ind) ind u w args ∈ 𝕍 (nw w))
  (hb : fields_smallb ok (skipG kn mdecl) pk mdecl) :
  forall w j idecl k cdecl i d γ, nth_error mdecl.(ind_bodies) j = Some idecl ->
     nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
     is_par (pk + i) d.(decl_type) = false -> rview kn mdecl (pk + i) d.(decl_type) = None ->
     (forall m, γ m ∈ 𝕍 (nw w)) -> interp gb w γ d.(decl_type) ∈ 𝕍 (nw w).
Proof.
  intros w j idecl k cdecl i d γ hj hk hi hf hr.
  apply (fields_smallb_sound gb nw ok _ pk mdecl hok hb w j idecl k cdecl i d γ hj hk hi).
  unfold skipG. rw hf hr. reflexivity.
Qed.

(** Parameters of the prefix are assumptions of one sort. *)
(** ** Sorts of the same level (run 256)

    [lvl_eqb s s0]: [s] and [s0] are the same sort, or two universes with the
    same level expressions once [Set] ([(lzero, 0)], of value 0) is dropped.
    Then they have the same level under every valuation, with no constraint:
    [Type@{u}] and [Type@{max(Set, u)}] of the polymorphic [list]. *)
Definition lexs (u : Universe.t) : list LevelExpr.t :=
  filter (fun e => negb (e == (Level.lzero, 0))) (LevelExprSet.elements u).
Definition lsubb (u u' : Universe.t) : bool := forallb (fun e => LevelExprSet.mem e u') (lexs u).
Definition lvl_eqb (s s0 : sort) : bool :=
  (s == s0) || match s, s0 with sType u, sType u0 => lsubb u u0 && lsubb u0 u | _, _ => false end.

Lemma lsubb_val v u u' : lsubb u u' -> val v u <= val v u'.
Proof.
  intros h. apply val_ge_caract. intros e he.
  destruct (e == (Level.lzero, 0)) eqn:he0.
  - apply eqb_eq in he0. subst e. cbn. lia.
  - apply val_In_le. apply LevelExprSet.mem_spec.
    apply (proj1 (forallb_forall _ _) h). unfold lexs. apply filter_In. split; [|now rw he0].
    apply InA_In_eq. now apply LevelExprSet.elements_spec1.
Qed.

Lemma lvl_eqb_spec s s0 : lvl_eqb s s0 ->
  (forall v, lvl v s = lvl v s0) /\ Sort.is_propositional s = Sort.is_propositional s0.
Proof.
  move/orP => [h|h].
  - apply eqb_eq in h. subst. split; reflexivity.
  - destruct s as [| |u], s0 as [| |u0]; try discriminate. move/andP: h => [h1 h2].
    split; [|reflexivity]. intros v. unfold lvl. cbn.
    have := lsubb_val v _ _ h1. have := lsubb_val v _ _ h2. lia.
Qed.

Lemma lvl_eqb_interp s s0 v : lvl_eqb s s0 -> interp_sort v s = interp_sort v s0.
Proof.
  intros h. destruct (lvl_eqb_spec s s0 h) as [hl hp]. have := hl v.
  destruct s, s0; cbn in hp |- *; try discriminate; try reflexivity.
  unfold lvl. cbn. intros ->. reflexivity.
Qed.

Lemma lvl_eqb_refl s : lvl_eqb s s.
Proof. unfold lvl_eqb. now rw eqb_refl. Qed.

(** Run 262: a sort below [s0] under every valuation, read off the level
    expressions ([lsubb]); the parameter sorts of a container need only be
    below its sort (their values are read upwards, by cumulativity). *)
Definition lsubkb (u u' : Universe.t) : bool :=
  forallb (fun e => existsb (fun e' => (e.1 == e'.1) && (e.2 <=? e'.2)) (LevelExprSet.elements u')) (lexs u).

Lemma lsubkb_val v u u' : lsubkb u u' -> val v u <= val v u'.
Proof.
  intros h. apply val_ge_caract. intros e he.
  destruct (e == (Level.lzero, 0)) eqn:he0.
  - apply eqb_eq in he0. subst e. cbn. lia.
  - have hin : In e (lexs u).
    { unfold lexs. apply filter_In. split; [|now rw he0].
      apply InA_In_eq. now apply LevelExprSet.elements_spec1. }
    have := proj1 (forallb_forall _ _) h e hin. move/existsb_exists => [e' [hi' he']].
    move/andP: he' => [h1 h2]. apply eqb_eq in h1. apply Nat.leb_le in h2.
    have hm : LevelExprSet.In e' u'.
    { apply LevelExprSet.elements_spec1. apply InA_In_eq. exact hi'. }
    have := val_In_le u' v e' hm. destruct e as [l k], e' as [l' k']. cbn in h1, h2 |- *. subst l'. lia.
Qed.

Lemma lsubor_val v u u' : lsubb u u' || lsubkb u u' -> val v u <= val v u'.
Proof. move/orP => [h|h]; [exact (lsubb_val v _ _ h)|exact (lsubkb_val v _ _ h)]. Qed.

Definition lvl_leb (s s0 : sort) : bool :=
  lvl_eqb s s0 || match s, s0 with sType u, sType u0 => lsubb u u0 || lsubkb u u0 | _, _ => false end.

Lemma lvl_leb_in v s s0 x : lvl_leb s s0 -> Sort.is_propositional s0 = false ->
  x ∈ interp_sort v s -> x ∈ 𝕍 (lvl v s0).
Proof.
  unfold lvl_leb. intros h0 hp hx. destruct (lvl_eqb s s0) eqn:h.
  - rw (lvl_eqb_interp _ _ v h) in hx. exact (in_type_univ _ _ _ hp hx).
  - cbn in h0. destruct s as [| |u], s0 as [| |u0]; try discriminate.
    have hx' := in_type_univ v (sType u) x eq_refl hx.
    refine (univ_le_incl _ _ hx'). unfold lvl. cbn. have := lsubor_val v _ _ h0. lia.
Qed.

Lemma lvl_leb_le v s s0 : lvl_leb s s0 -> lvl v s <= lvl v s0.
Proof.
  unfold lvl_leb. intros h0. destruct (lvl_eqb s s0) eqn:h.
  - rw ((proj1 (lvl_eqb_spec _ _ h)) v). lia.
  - cbn in h0. destruct s as [| |u], s0 as [| |u0]; try discriminate.
    unfold lvl. cbn. have := lsubor_val v _ _ h0. lia.
Qed.

Definition qsortsb (s0 : sort) (Q : list context_decl) : bool :=
  forallb (fun d => match d.(decl_body), d.(decl_type) with None, tSort s => lvl_leb s s0 | _, _ => false end) Q.

Lemma tsat_sorts (gb : genv) (w : valuation) (s0 : sort) (hp : Sort.is_propositional s0 = false) Q :
  qsortsb s0 Q -> forall γ bs, #|bs| = #|Q| -> tsat gb w Q γ bs -> forall i, nth i bs ∅ ∈ 𝕍 (lvl w s0).
Proof.
  induction Q as [|d Q IH]; intros hq γ bs hl ht i.
  - destruct bs; [|discriminate]. destruct i; apply empty_in_univ.
  - destruct bs as [|b bs]; [discriminate|]. injection hl as hl. cbn in hq.
    have hd := bool_l hq. have hQ := bool_r hq.
    destruct (decl_body d) eqn:hb; [discriminate|]. destruct (decl_type d) eqn:hty; try discriminate.
    cbn in ht. rw hb hty in ht. destruct ht as [h1 h2]. cbn in h1.
    destruct i as [|i].
    + exact (lvl_leb_in _ _ _ _ hd hp h1).
    + exact (IH hQ _ _ hl h2 i).
Qed.

Lemma pushl_small n l : forall γ, (forall i, γ i ∈ 𝕍 n) -> (forall i, nth i l ∅ ∈ 𝕍 n) ->
  forall i, pushl l γ i ∈ 𝕍 n.
Proof.
  induction l as [|a l IH]; intros γ hγ hl; cbn; [exact hγ|].
  apply IH; [|intros i; exact (hl (S i))].
  intros [|i]; [exact (hl 0)|exact (hγ i)].
Qed.

Lemma qsorts_hqsF (gb : genv) (Q1 Q2 : list context_decl) (s0 : sort) (nw : valuation -> nat) (hl : forall w, lvl w s0 = nw w) (hp : Sort.is_propositional s0 = false)
  (h1 : qsortsb s0 Q1) (h2 : qsortsb s0 Q2) :
  forall w q1 q2, #|q1| = #|Q1| -> #|q2| = #|Q2| -> GqF gb Q1 Q2 w q1 q2 -> forall i, γF q1 q2 i ∈ 𝕍 (nw w).
Proof.
  intros w q1 q2 hl1 hl2 [hq1 hq2]. rw -hl. unfold γF.
  apply pushl_small; [|exact (tsat_sorts gb w s0 hp Q2 h2 _ _ hl2 hq2)].
  intros [|i]; [apply empty_in_univ|]. cbn.
  apply pushl_small; [intros; apply empty_in_univ|exact (tsat_sorts gb w s0 hp Q1 h1 _ _ hl1 hq1)].
Qed.

Lemma qsorts_hqsG (gb : genv) (Q : list context_decl) (s0 : sort) (nw : valuation -> nat) (hl : forall w, lvl w s0 = nw w) (hp : Sort.is_propositional s0 = false)
  (h : qsortsb s0 Q) :
  forall w qs, #|qs| = #|Q| -> Gq gb Q w qs -> forall i, γq qs i ∈ 𝕍 (nw w).
Proof.
  intros w qs hl1 hq. rw -hl. unfold γq.
  apply pushl_small; [|exact (tsat_sorts gb w s0 hp Q h _ _ hl1 hq)].
  intros [|i]; apply empty_in_univ.
Qed.

(** Run 263: a parameter may also have a small type (its values are then
    small too), checked by a sound term check [fs] on a guard set [H]. *)
Definition qsortsgb (fs : term -> bool) (s0 : sort) (Q : list context_decl) : bool :=
  forallb (fun d => match d.(decl_body) with
    | None => if match d.(decl_type) with tSort s => lvl_leb s s0 | _ => false end then true else fs d.(decl_type)
    | Some _ => false end) Q.

Lemma tsat_sortsg (gb : genv) (w : valuation) (s0 : sort) (hp : Sort.is_propositional s0 = false)
  (H : valuation -> Prop) (fs : term -> bool) (hfs0 : qs_sound gb (fun w => lvl w s0) H fs) (hw : H w) Q :
  qsortsgb fs s0 Q -> forall γ bs, (forall m, γ m ∈ 𝕍 (lvl w s0)) -> #|bs| = #|Q| -> tsat gb w Q γ bs ->
  forall i, nth i bs ∅ ∈ 𝕍 (lvl w s0).
Proof.
  induction Q as [|d Q IH]; intros hq γ bs hγ hl ht i.
  - destruct bs; [|discriminate]. destruct i; apply empty_in_univ.
  - destruct bs as [|b bs]; [discriminate|]. injection hl as hl. cbn in hq.
    have hd := bool_l hq. have hQ := bool_r hq.
    destruct (decl_body d) eqn:hb; [discriminate|].
    cbn in ht. rw hb in ht. destruct ht as [h1 h2]. cbn in h1.
    assert (hb0 : b ∈ 𝕍 (lvl w s0)).
    { destruct (fs (decl_type d)) eqn:hf.
      - exact (hfs0 w γ _ _ hw hf hγ h1).
      - change (is_true ((match decl_type d with tSort s => lvl_leb s s0 | _ => false end) || false)) in hd.
        rw orb_false_r in hd.
        destruct (decl_type d) eqn:hty; try discriminate. exact (lvl_leb_in _ _ _ _ hd hp h1). }
    destruct i as [|i]; [exact hb0|].
    apply (IH hQ (scons b γ) bs); [|exact hl|exact h2].
    intros [|m]; [exact hb0|exact (hγ m)].
Qed.

Lemma qsorts_hqsFg (gb : genv) (Q1 Q2 : list context_decl) (s0 : sort) (hp : Sort.is_propositional s0 = false)
  (H : valuation -> Prop) (fs : term -> bool) (hfs0 : qs_sound gb (fun w => lvl w s0) H fs)
  (h1 : qsortsgb fs s0 Q1) (h2 : qsortsgb fs s0 Q2) :
  forall w q1 q2, H w -> #|q1| = #|Q1| -> #|q2| = #|Q2| -> GqF gb Q1 Q2 w q1 q2 -> forall i, γF q1 q2 i ∈ 𝕍 (lvl w s0).
Proof.
  intros w q1 q2 hw hl1 hl2 [hq1 hq2].
  have s1 := tsat_sortsg gb w s0 hp H fs hfs0 hw Q1 h1 junk q1 (fun _ => empty_in_univ _) hl1 hq1.
  assert (hγ2 : forall m, scons ∅ (pushl q1 junk) m ∈ 𝕍 (lvl w s0)).
  { intros [|m]; [apply empty_in_univ|]. apply pushl_small; [intros; apply empty_in_univ|exact s1]. }
  unfold γF. apply pushl_small; [exact hγ2|].
  exact (tsat_sortsg gb w s0 hp H fs hfs0 hw Q2 h2 _ q2 hγ2 hl2 hq2).
Qed.

End ModelContOk.
