(** * Run 115 (D114-2): a certified-normalisation conversion step for the
    argument checker

    On ten real-environment arguments the n12 checker stops at a lambda
    whose inferred type differs from the expected one only by binder names
    or by lambda domains of the form [tUp S0 U' (tInd def u args)] facing
    [tInd def u' args'] (template annotations), so the template step
    [mvp_cv_tmpl] (tInd/tInd only) is never reached.  [mvp_cv_c6 cv] lets
    the oracle answer [T ≤ B] by:
    - inferring [T : tSort s'] ([mvp_infer_cvs], over the oracle [cv]);
    - proposing, UNTRUSTED, a certificate [c] from [T] towards [B]
      ([NestedMvpNormGen4.mvp_c6gen]: congruences through Prod/App/Up/Ind,
      delta, and the lift push [nc_upind] = FAS [conv_up_Ind]);
    - replaying it with the certified [mvp_nred2] (so [T ≡ T'] at
      [tSort s'], [mvp_nred2_sound]);
    - accepting if [T'] is [B], or equal to [B] up to binder names
      ([mvp_anb], [alpha_convSpec0_closed]) with matching sorts.
    [mvp_cv_d6 decls := mvp_cv_d5 decls || mvp_cv_c6 (mvp_cv_d5 decls)];
    [mvp_cv_d6_sound] has exactly the hypotheses of [mvp_cv_d5_sound]. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICGlobalEnv PCUICAlphaCase.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpConvD NestedMvpConvZ NestedMvpConvTmpl NestedMvpInferA NestedMvpInferS
  NestedMvpNorm NestedMvpNorm2 NestedMvpNormGen2 NestedMvpNormGen4 NestedMvpConvUpN.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvZ.NestedMvpConvZT.
Set Default Goal Selector "!".

(** The lift push needs the flag of [nc_upind]. *)
Definition mvp_c6nfl : mvp_nfl := {| mvp_nirr := true |}.

Section C6.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

Definition mvp_c6red (T B : term) : option term :=
  @mvp_nred2 lk mvp_c6nfl orc (mvp_c6gen lk B T) T.

Definition mvp_cv_c6 (cv : context -> Sort.t -> term -> term -> bool) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_infer_cvs lk oki cv Γ T with
  | Some (tSort s') =>
    match mvp_c6red T B with
    | Some T' =>
      (T' == B) ||
      (mvp_anb T' B &&
        ((s' == s) || match mvp_infer_cvs lk oki cv Γ B with Some (tSort s0) => s0 == s' | _ => false end))
    | None => false
    end
  | _ => false
  end.

Definition mvp_cv_d6 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_cv_d5 lk oki decls Γ s T B || mvp_cv_c6 (mvp_cv_d5 lk oki decls) Γ s T B.

Lemma mvp_cv_d6_of_d5 decls Γ s T B : mvp_cv_d5 lk oki decls Γ s T B -> mvp_cv_d6 decls Γ s T B.
Proof. rw /mvp_cv_d6. move=> ->. reflexivity. Qed.

(** Run 115 (c7): the expected type [B] is reduced towards the inferred [T]
    (delta / beta / lift push certificates, same replay), then compared by d6. *)
Fixpoint mvp_c7dl (t : term) : option mvp_nc2 :=
  match t with
  | tConst _ _ => Some (nc2_old nc_delta)
  | tApp _ _ _ _ _ f _ => option_map (fun c => mvp_n2seq (nc2_fun c) nc2_beta2) (mvp_c7dl f)
  | _ => None
  end.

(** Untrusted: unfold the head constant of [B] and contract the spine, then
    the run 115 generator towards [T]; the whole certificate is replayed. *)
Definition mvp_c7cert (T B : term) : mvp_nc2 :=
  match mvp_c7dl B with
  | Some c1 =>
    match @mvp_nred2 lk mvp_c6nfl orc c1 B with
    | Some B1 => mvp_n2seq c1 (mvp_c6gen lk T B1)
    | None => mvp_c6gen lk T B
    end
  | None => mvp_c6gen lk T B
  end.

Definition mvp_c7red (T B : term) : option term :=
  @mvp_nred2 lk mvp_c6nfl orc (mvp_c7cert T B) B.

Definition mvp_cv_c7 (cv : context -> Sort.t -> term -> term -> bool) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_c7red T B with
  | Some B' => (T == B') || cv Γ s T B'
  | None => false
  end.

(** The comparison after unfolding [B]: [d6] or the middle-type step [mvp_cv_upnd]. *)
Definition mvp_cv_d6u (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_cv_d6 decls Γ s T B || mvp_cv_upnd lk oki Γ s T B.

Definition mvp_cv_d7 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_cv_d6 decls Γ s T B || mvp_cv_c7 (mvp_cv_d6u decls) Γ s T B.

Lemma mvp_cv_d7_of_d6 decls Γ s T B : mvp_cv_d6 decls Γ s T B -> mvp_cv_d7 decls Γ s T B.
Proof. rw /mvp_cv_d7. move=> ->. reflexivity. Qed.
End C6.

Section C6Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_cv_c6_sound cv (hcv : mvp_cv_sound Σ cv) : mvp_cv_sound Σ (mvp_cv_c6 lk oki cv).
Proof.
  intros Γ s T B. rw /mvp_cv_c6.
  destruct (mvp_infer_cvs lk oki cv Γ T) as [[| | |s'| | | | | | | | | | | | | | | |]|] eqn:hT; try discriminate.
  destruct (mvp_c6red lk T B) as [T'|] eqn:hr; [|discriminate].
  intros h hw t tT tB.
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ tT))) as huT.
  pose proof (mvp_infer_cvs_sound lk oki Σ wfΣ hlk hoki (hup := hup) cv hcv T Γ _ hT hw huT) as tTs.
  have hlk' : forall k d, lk k = Some d -> lookup_env Σ.1 k = Some d.
  { intros k d e. rw -hlk. exact e. }
  pose proof (@mvp_nred2_sound lk mvp_c6nfl orc cf gc pc pst gcc Σ wfΣ hlk' (mvp_up_sound_ext Σ hup) _ Γ T T' _ tTs hr) as hc.
  pose proof (snd (conv_typing wfΣ Γ T T' _ hc)) as tT's.
  pose proof (type_Conv Σ Γ t T T' s' tT tT's hc) as tt'.
  destruct (T' == B) eqn:e.
  { apply eqb_eq in e. subst T'. exact tt'. }
  cbn in h. move/andP: h => [ha hs].
  have tBs : Σ ;;; Γ |- B : tSort s'.
    { destruct (s' == s) eqn:es.
      - apply eqb_eq in es. subst s'. exact tB.
      - cbn in hs. destruct (mvp_infer_cvs lk oki cv Γ B) as [[| | |s0| | | | | | | | | | | | | | | |]|] eqn:hB; try discriminate.
        apply eqb_eq in hs. subst s0.
        pose proof (proj1 (andb_prop _ _ (typing_wf_universes wfΣ tB))) as huB.
        exact (mvp_infer_cvs_sound lk oki Σ wfΣ hlk hoki (hup := hup) cv hcv B Γ _ hB hw huB). }
    pose proof (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := wfΣ) tT's tBs (mvp_anb_eq_term Σ T' B ha)) as hcb.
    exact (type_Conv Σ Γ t T' B s' tt' tBs hcb).
Qed.

Theorem mvp_cv_d6_sound decls : mvp_cv_sound Σ (mvp_cv_d6 lk oki decls).
Proof.
  pose proof (mvp_cv_d5_sound lk oki Σ wfΣ hlk hoki (hup := hup) decls) as h5.
  intros Γ s T B. rw /mvp_cv_d6.
  destruct (mvp_cv_d5 lk oki decls Γ s T B) eqn:h.
  - intros _. exact (h5 Γ s T B h).
  - exact (mvp_cv_c6_sound _ h5 Γ s T B).
Qed.
Lemma mvp_cv_c7_sound cv (hcv : mvp_cv_sound Σ cv) : mvp_cv_sound Σ (mvp_cv_c7 lk cv).
Proof.
  intros Γ s T B. rw /mvp_cv_c7.
  destruct (mvp_c7red lk T B) as [B'|] eqn:hr; [|discriminate].
  intros h hw t tT tB.
  have hlk' : forall k d, lk k = Some d -> lookup_env Σ.1 k = Some d.
  { intros k d e. rw -hlk. exact e. }
  pose proof (@mvp_nred2_sound lk mvp_c6nfl orc cf gc pc pst gcc Σ wfΣ hlk' (mvp_up_sound_ext Σ hup) _ Γ B B' _ tB hr) as hc.
  pose proof (snd (conv_typing wfΣ Γ B B' _ hc)) as tB's.
  have tt' : Σ ;;; Γ |- t : B'.
  { destruct (T == B') eqn:e.
    - apply eqb_eq in e. subst B'. exact tT.
    - cbn in h. exact (hcv Γ s T B' h hw t tT tB's). }
  exact (type_Conv Σ Γ t B' B s tt' tB (conv_Sym typing Σ Γ B B' (tSort s) hc)).
Qed.

Lemma mvp_cv_d6u_sound decls : mvp_cv_sound Σ (mvp_cv_d6u lk oki decls).
Proof.
  pose proof (mvp_cv_d6_sound decls) as h6.
  pose proof (@mvp_cv_upnd_sound lk oki orc cf gc pc pst gcc Σ wfΣ hlk hoki hup) as hu.
  intros Γ s T B. rw /mvp_cv_d6u.
  destruct (mvp_cv_d6 lk oki decls Γ s T B) eqn:h.
  - intros _. exact (h6 Γ s T B h).
  - exact (hu Γ s T B).
Qed.

Theorem mvp_cv_d7_sound decls : mvp_cv_sound Σ (mvp_cv_d7 lk oki decls).
Proof.
  pose proof (mvp_cv_d6_sound decls) as h6.
  pose proof (mvp_cv_d6u_sound decls) as h6u.
  intros Γ s T B. rw /mvp_cv_d7.
  destruct (mvp_cv_d6 lk oki decls Γ s T B) eqn:h.
  - intros _. exact (h6 Γ s T B h).
  - exact (mvp_cv_c7_sound _ h6u Γ s T B).
Qed.
End C6Sound.
