(* Distributed under the terms of the MIT license. *)
(** * Lowering after a delta step under a lift (run 121, D120-1)

    The lowering [mvp_cv_upn] (NestedMvpConvUpN.v) accepts an inferred
    inductive type whose arguments carry lifts, [I (tUp s s' a) ..], against
    the expected [I a' ..] when the base [a] under the lift is
    syntactically the expected argument [a'] ([mvp_up_shapeb]).  It is
    refused when [a] is a transparent constant and [a'] its unfolding: in
    [All_def_type_c_cons] Rocq elaborated a binder with [Sort.t] unfolded,
    so the expected argument is [Sort.t_ ..] where the inferred one is
    [tUp _ _ Sort.t].

    [mvp_dl_cert T B] is a certificate, in the language of
    NestedMvpNorm2.v, of the delta steps that align [T] with [B]: under the
    arguments of inductive nodes with the same spine, a constant under a
    lift whose shape test against the expected argument fails, and a bare
    constant different from the expected argument, are unfolded once.  Any
    transparent constant, at any instance; nothing is specific to [Sort.t].
    The replay [mvp_nred2] of the certificate is the certified reduction of
    run 92 ([mvp_nred2_sound]); the result is given to [mvp_cv_upn].

    [mvp_cv_dl] tries this on the inferred type and after one [mvp_dbn]
    unfolding of it; [mvp_cv_dr] does the same on the expected type and
    then asks [mvp_cv_d9].  [mvp_cv_d10] is [mvp_cv_d9], or [mvp_cv_dl], or
    [mvp_cv_dr]: additive
    and lazy, old implies new ([mvp_cv_d10_of_d9]).  Soundness
    [mvp_cv_d10_sound] has the hypotheses of [mvp_cv_d9_sound].  Existing
    typing/conversion rules only. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWfUniverses PCUICCtxInst PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaAdmissible PCUICGlobalEnv.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpConvD NestedMvpConvUpN NestedMvpConvRup NestedMvpConvRup2 NestedMvpNorm NestedMvpNorm2.
Set Default Goal Selector "!".

Section D10.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

(** The delta steps that align the inferred type [T] with the expected [B]. *)
Fixpoint mvp_dl_cert (T B : term) {struct T} : mvp_nc2 :=
  match T with
  | tInd _ _ args =>
    match B with
    | tInd _ _ args' =>
      (fix go (n : nat) (l l' : list term) {struct l} : mvp_nc2 :=
         match l, l' with
         | a :: l, a' :: l' => nc2_seq (nc2_ind n (mvp_dl_cert a a')) (go (S n) l l')
         | _, _ => nc2_old nc_id
         end) 0 args args'
    | _ => nc2_old nc_id
    end
  | tUp _ _ (tConst k u) =>
    if mvp_up_shapeb B T then nc2_old nc_id else
    match mvp_ndelta lk (tConst k u) with
    | Some _ => nc2_up (nc2_old nc_delta)
    | None => nc2_old nc_id
    end
  | tConst _ _ =>
    if T == B then nc2_old nc_id else
    match mvp_ndelta lk T with
    | Some _ => nc2_old nc_delta
    | None => nc2_old nc_id
    end
  | _ => nc2_old nc_id
  end.

(** The lowering after the replay of these steps. *)
Definition mvp_cv_dlu (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_nred2 lk (mvp_dl_cert T B) T with
  | Some T' => mvp_cv_upn lk oki Γ s T' B
  | None => false
  end.

Definition mvp_cv_dl (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if match mvp_infer_app lk oki Γ T with
     | Some (tSort _) => mvp_cv_dlu Γ s T B
     | _ => false
     end then true else
  match mvp_dbn lk oki Γ T with
  | Some (T1, tSort _) => mvp_cv_dlu Γ s T1 B
  | _ => false
  end.

(** The same delta steps on the expected side: the expected type [B] (or
    its [mvp_dbn] unfolding, at the same sort) is aligned with the inferred
    [T] and the previous conversion is asked against the result.  In
    [All_def_type_c_cons] this is the check of the whole conclusion index,
    of inferred type [list (def (Sort.t_ ..) term)], against the index type
    [mfixpoint (tUp _ _ Sort.t) term]. *)
Definition mvp_cv_dru (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_nred2 lk (mvp_dl_cert B T) B with
  | Some B' => mvp_cv_d9 lk oki decls Γ s T B'
  | None => false
  end.

Definition mvp_cv_dr (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_dru decls Γ s T B then true else
  match mvp_dbn lk oki Γ B with
  | Some (B1, tSort s1) => if s1 == s then mvp_cv_dru decls Γ s T B1 else false
  | _ => false
  end.

Definition mvp_cv_d10 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_d9 lk oki decls Γ s T B then true else
  if mvp_cv_dl Γ s T B then true else mvp_cv_dr decls Γ s T B.

Lemma mvp_cv_d10_of_d9 decls Γ s T B : mvp_cv_d9 lk oki decls Γ s T B -> mvp_cv_d10 decls Γ s T B.
Proof. rw /mvp_cv_d10 => ->. reflexivity. Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_cv_dlu_sound Γ s T B : mvp_cv_dlu Γ s T B -> wf_local Σ Γ ->
  forall t sT, Σ ;;; Γ |- t : T -> Σ ;;; Γ |- T : tSort sT -> Σ ;;; Γ |- B : tSort s -> Σ ;;; Γ |- t : B.
Proof.
  rw /mvp_cv_dlu.
  destruct (mvp_nred2 lk (mvp_dl_cert T B) T) as [T'|] eqn:e; [|discriminate].
  intros h hw t sT t0 tT tB.
  have hlk' : forall k d, lk k = Some d -> lookup_env Σ.1 k = Some d.
  { intros k d ek. rw -(hlk k). exact ek. }
  have c := mvp_nred2_sound (pst := pst) (gcc := gcc) lk Σ wfΣ hlk' (hs := mvp_up_sound_ext Σ hup) _ Γ T T' _ tT e.
  have tT' := snd (conv_typing (positivity_stable := pst) (gcc := gcc) wfΣ Γ T T' _ c).
  exact (mvp_cv_upn_sound lk oki Σ wfΣ hlk hoki Γ s T' B h hw t (type_Conv _ _ _ _ _ _ t0 tT' c) tB).
Qed.

Lemma mvp_cv_dl_sound : mvp_cv_sound Σ mvp_cv_dl.
Proof.
  intros Γ s T B. rw /mvp_cv_dl.
  destruct (mvp_infer_app lk oki Γ T) as [Ty|] eqn:hi.
  - destruct (match Ty with tSort _ => mvp_cv_dlu Γ s T B | _ => false end) eqn:h0.
    + intros _ hw t t0 tB.
      destruct Ty as [| | |sT| | | | | | | | | | | | | | | | ]; try discriminate.
      pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ huT].
      have tTs := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hi hw huT.
      exact (mvp_cv_dlu_sound Γ s T B h0 hw t sT t0 tTs tB).
    + destruct (mvp_dbn lk oki Γ T) as [[T1 Ty1]|] eqn:hd; [|discriminate].
      destruct Ty1 as [| | |s0| | | | | | | | | | | | | | | | ]; try discriminate.
      intros h hw t t0 tB.
      pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
      destruct (mvp_dbn_sound lk oki Σ wfΣ hlk hoki T Γ _ _ hd hw hu0) as [c1 t1].
      exact (mvp_cv_dlu_sound Γ s T1 B h hw t s0 (type_Conv _ _ _ _ _ _ t0 t1 c1) t1 tB).
  - destruct (mvp_dbn lk oki Γ T) as [[T1 Ty1]|] eqn:hd; [|discriminate].
    destruct Ty1 as [| | |s0| | | | | | | | | | | | | | | | ]; try discriminate.
    intros h hw t t0 tB.
    pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
    destruct (mvp_dbn_sound lk oki Σ wfΣ hlk hoki T Γ _ _ hd hw hu0) as [c1 t1].
    exact (mvp_cv_dlu_sound Γ s T1 B h hw t s0 (type_Conv _ _ _ _ _ _ t0 t1 c1) t1 tB).
Qed.

Lemma mvp_cv_dru_sound decls : mvp_cv_sound Σ (mvp_cv_dru decls).
Proof.
  pose proof (@mvp_cv_d9_sound lk oki orc cf gc pc pst gcc Σ wfΣ hlk hoki hup decls) as h9.
  intros Γ s T B. rw /mvp_cv_dru.
  destruct (mvp_nred2 lk (mvp_dl_cert B T) B) as [B'|] eqn:e; [|discriminate].
  intros h hw t t0 tB.
  have hlk' : forall k d, lk k = Some d -> lookup_env Σ.1 k = Some d.
  { intros k d ek. rw -(hlk k). exact ek. }
  have c := mvp_nred2_sound (pst := pst) (gcc := gcc) lk Σ wfΣ hlk' (hs := mvp_up_sound_ext Σ hup) _ Γ B B' _ tB e.
  have tB' := snd (conv_typing (positivity_stable := pst) (gcc := gcc) wfΣ Γ B B' _ c).
  exact (type_Conv _ _ _ _ _ _ (h9 Γ s T B' h hw t t0 tB') tB (conv_Sym _ _ _ _ _ _ c)).
Qed.

Lemma mvp_cv_dr_sound decls : mvp_cv_sound Σ (mvp_cv_dr decls).
Proof.
  intros Γ s T B. rw /mvp_cv_dr.
  destruct (mvp_cv_dru decls Γ s T B) eqn:h0.
  - intros _. exact (mvp_cv_dru_sound decls Γ s T B h0).
  - destruct (mvp_dbn lk oki Γ B) as [[B1 Ty1]|] eqn:hd; [|discriminate].
    destruct Ty1 as [| | |s1| | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (s1 == s) eqn:es; [|discriminate].
    apply eqb_eq in es. subst s1.
    intros h hw t t0 tB.
    pose proof (andb_prop _ _ (typing_wf_universes wfΣ tB)) as [huB _].
    destruct (mvp_dbn_sound lk oki Σ wfΣ hlk hoki B Γ _ _ hd hw huB) as [c1 t1].
    exact (type_Conv _ _ _ _ _ _ (mvp_cv_dru_sound decls Γ s T B1 h hw t t0 t1) tB (conv_Sym _ _ _ _ _ _ c1)).
Qed.

Theorem mvp_cv_d10_sound decls : mvp_cv_sound Σ (mvp_cv_d10 decls).
Proof.
  pose proof (@mvp_cv_d9_sound lk oki orc cf gc pc pst gcc Σ wfΣ hlk hoki hup decls) as h9.
  intros Γ s T B. rw /mvp_cv_d10.
  destruct (mvp_cv_d9 lk oki decls Γ s T B) eqn:h.
  - intros _. exact (h9 Γ s T B h).
  - destruct (mvp_cv_dl Γ s T B) eqn:hl.
    + intros _. exact (mvp_cv_dl_sound Γ s T B hl).
    + exact (mvp_cv_dr_sound decls Γ s T B).
Qed.

End Sound.
End D10.
