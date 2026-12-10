(** * Run 92 (D91-1): certificates with the oracle β step

    [mvp_nc2] extends the run 16 certificates [mvp_nc] (replayed unchanged
    by [nc2_old]) with the β step modulo lifts [mvp_nbeta2]
    ([NestedMvpBetaChain]) and the congruences that reach it.  The replay
    [mvp_nred2] is sound ([mvp_nred2_sound]) under the hypotheses of
    [mvp_nred_sound] plus the soundness of the universe oracle. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWfUniverses PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpNorm NestedMvpBetaChain.
Set Default Goal Selector "!".

Inductive mvp_nc2 : Type :=
| nc2_old (c : mvp_nc)
| nc2_beta2
| nc2_seq (c1 c2 : mvp_nc2)
| nc2_fun (c : mvp_nc2)
| nc2_arg (c : mvp_nc2)
| nc2_up (c : mvp_nc2)
| nc2_lam (c : mvp_nc2)
| nc2_cod (c : mvp_nc2)
| nc2_ind (n : nat) (c : mvp_nc2)
| nc2_scrut (c : mvp_nc2)
| nc2_fold (k : kername)
| nc2_cstr (n : nat) (c : mvp_nc2)
(* run 93 (D92-1): conversion of the annotations of a lambda or product *)
| nc2_ldom (c : mvp_nc2)
| nc2_lcod (c : mvp_nc2)
| nc2_pdom (c : mvp_nc2).

Section Red2.
Context (lk : kername -> option global_decl) {nfl : mvp_nfl} {orc : mvp_orc}.

(** Reverse delta at a monomorphic constant, empty instance: [t] is
    syntactically the body of [k]. *)
Definition mvp_nfold (k : kername) (t : term) : option term :=
  match lk k with
  | Some (ConstantDecl cb) =>
    match cb.(cst_universes), cb.(cst_body) with
    | Monomorphic_ctx, Some b => if b@[[]] == t then Some (tConst k []) else None
    | _, _ => None
    end
  | _ => None
  end.

Fixpoint mvp_nred2 (c : mvp_nc2) (t : term) {struct c} : option term :=
  match c with
  | nc2_old c => mvp_nred lk c t
  | nc2_beta2 => mvp_nbeta2 t
  | nc2_seq c1 c2 => match mvp_nred2 c1 t with Some t1 => mvp_nred2 c2 t1 | None => None end
  | nc2_fun c =>
    match t with
    | tApp na sA sB A B f a => option_map (fun f' => tApp na sA sB A B f' a) (mvp_nred2 c f)
    | _ => None
    end
  | nc2_arg c =>
    match t with
    | tApp na sA sB A B f a => option_map (fun a' => tApp na sA sB A B f a') (mvp_nred2 c a)
    | _ => None
    end
  | nc2_up c =>
    match t with
    | tUp s s' A => option_map (tUp s s') (mvp_nred2 c A)
    | _ => None
    end
  | nc2_lam c =>
    match t with
    | tLambda na s s2 A B b => option_map (tLambda na s s2 A B) (mvp_nred2 c b)
    | _ => None
    end
  | nc2_cod c =>
    match t with
    | tProd na s s2 A B => option_map (tProd na s s2 A) (mvp_nred2 c B)
    | _ => None
    end
  | nc2_ind n c =>
    match t with
    | tInd i u args =>
      match nth_error args n with
      | Some a => option_map (fun a' => tInd i u (firstn n args ++ a' :: skipn (S n) args)) (mvp_nred2 c a)
      | None => None
      end
    | _ => None
    end
  | nc2_scrut c =>
    match t with
    | tCase ci p c0 brs => option_map (fun c' => tCase ci p c' brs) (mvp_nred2 c c0)
    | _ => None
    end
  | nc2_fold k => mvp_nfold k t
  | nc2_cstr n c =>
    match t with
    | tConstruct i k u args =>
      match nth_error args n with
      | Some a => option_map (fun a' => tConstruct i k u (firstn n args ++ a' :: skipn (S n) args)) (mvp_nred2 c a)
      | None => None
      end
    | _ => None
    end
  | nc2_ldom c =>
    match t with
    | tLambda na s s2 A B b => option_map (fun A' => tLambda na s s2 A' B b) (mvp_nred2 c A)
    | _ => None
    end
  | nc2_lcod c =>
    match t with
    | tLambda na s s2 A B b => option_map (fun B' => tLambda na s s2 A B' b) (mvp_nred2 c B)
    | _ => None
    end
  | nc2_pdom c =>
    match t with
    | tProd na s s2 A B => option_map (fun A' => tProd na s s2 A' B) (mvp_nred2 c A)
    | _ => None
    end
  end.

(** On old certificates the replay is the run 16 replay. *)
Lemma mvp_nred2_old c t : mvp_nred2 (nc2_old c) t = mvp_nred lk c t.
Proof. reflexivity. Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k d, lk k = Some d -> lookup_env Σ.1 k = Some d)
  {hs : mvp_up_sound (global_ext_constraints Σ)}.

Lemma mvp_wfs2 {Γ t s} : Σ ;;; Γ |- t : tSort s -> wf_sort Σ s.
Proof. intros h. exact (PCUICWfUniverses.typing_wf_sort (positivity_stable := pst) (gcc := gcc) wfΣ h). Qed.

Lemma mvp_nfold_sound k Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_nfold k t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  rw /mvp_nfold. intros ht.
  destruct (lk k) as [[cb|]|] eqn:hl; try discriminate.
  destruct (cst_universes cb) eqn:hu; try discriminate.
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate].
  destruct (b@[[]] == t) eqn:he; [|discriminate]. intros [= <-].
  apply eqb_eq in he. subst t.
  have hd' : declared_constant Σ k cb.
  { apply lookup_global_Some_if_In. have e := hlk k _ hl. rw /lookup_env in e. exact e. }
  have hw : wf_local Σ Γ := typing_wf_local ht.
  have hc : consistent_instance_ext Σ (cst_universes cb) [].
  { rw hu. reflexivity. }
  refine (PCUICAlphaAdmissible.conv_retarget _ ht).
  exact (conv_Sym typing Σ Γ _ _ _ (conv_delta typing Σ Γ k cb b hd' [] (type_Const _ _ _ _ _ hw hd' hc) hb)).
Qed.

Theorem mvp_nred2_sound c : forall Γ t t' Ty,
  Σ ;;; Γ |- t : Ty -> mvp_nred2 c t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  induction c as [c| |c1 IH1 c2 IH2|c IH|c IH|c IH|c IH|c IH|n c IH|c IH|k|n c IH|c IH|c IH|c IH]; intros Γ t t' Ty ht; cbn [mvp_nred2].
  - exact (mvp_nred_sound lk Σ wfΣ hlk c Γ t t' Ty ht).
  - exact (mvp_nbeta2_sound Σ wfΣ Γ t t' Ty ht).
  - destruct (mvp_nred2 c1 t) as [t1|] eqn:h1; [|discriminate]. intros h2.
    have hc1 := IH1 _ _ _ _ ht h1.
    exact (mvp_nc_trans Σ wfΣ hc1 (IH2 _ _ _ _ (snd (conv_typing wfΣ Γ t t1 Ty hc1)) h2)).
  - destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | | | | ]; try discriminate.
    destruct (mvp_nred2 c f) as [f'|] eqn:hf'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tApp ht) as [hj [hB [hf ha]]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_App typing Σ Γ na na f f' a a A A B B sA sA sB sB _ _ _ _ _ hj _ _ (IH _ _ _ _ hf hf') (mvp_nc_refl Σ ha)).
    + reflexivity.
    + reflexivity.
    + exact (mvp_wfs2 (unlift_TypUniv hj)).
    + reflexivity.
    + exact (mvp_wfs2 hB).
    + exact (mvp_nc_refl Σ (unlift_TypUniv hj)).
    + exact (mvp_nc_refl Σ hB).
  - destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | | | | ]; try discriminate.
    destruct (mvp_nred2 c a) as [a'|] eqn:ha'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tApp ht) as [hj [hB [hf ha]]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_App typing Σ Γ na na f f a a' A A B B sA sA sB sB _ _ _ _ _ hj _ _ (mvp_nc_refl Σ hf) (IH _ _ _ _ ha ha')).
    + reflexivity.
    + reflexivity.
    + exact (mvp_wfs2 (unlift_TypUniv hj)).
    + reflexivity.
    + exact (mvp_wfs2 hB).
    + exact (mvp_nc_refl Σ (unlift_TypUniv hj)).
    + exact (mvp_nc_refl Σ hB).
  - destruct t as [| | | |s s' A| | | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_nred2 c A) as [A'|] eqn:hA'; [|discriminate]. cbn. intros [= <-].
    destruct (inversion_tUp ht) as [hA [hs' hle]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    pose proof (hs0 := mvp_wfs2 hA).
    refine (conv_Up typing Σ Γ A A' s s' s s' hs0 hs' hs0 hs' _ _ hle hle (IH _ _ _ _ hA hA')); reflexivity.
  - destruct t as [| | | | | |na s s2 A B b| | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_nred2 c b) as [b'|] eqn:hb'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tLambda ht) as [hj [hB hb]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Lambda typing Σ Γ na na A A B B s s s2 s2 b b' _ _ _ _ _ hj _ _ (IH _ _ _ _ hb hb')).
    + reflexivity.
    + reflexivity.
    + exact (mvp_wfs2 (unlift_TypUniv hj)).
    + reflexivity.
    + exact (mvp_wfs2 hB).
    + exact (mvp_nc_refl Σ (unlift_TypUniv hj)).
    + exact (mvp_nc_refl Σ hB).
  - destruct t as [| | | | |na s s2 A B| | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_nred2 c B) as [B'|] eqn:hB'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tProd ht) as [hj hB].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Prod typing Σ Γ na na A A B B' s s s2 s2 _ _ _ _ _ hj _ (IH _ _ _ _ hB hB')).
    + reflexivity.
    + reflexivity.
    + exact (mvp_wfs2 (unlift_TypUniv hj)).
    + reflexivity.
    + exact (mvp_wfs2 hB).
    + exact (mvp_nc_refl Σ (unlift_TypUniv hj)).
  - destruct t as [| | | | | | | | | |i u args| | | | | | | | | ]; try discriminate.
    destruct (nth_error args n) as [a|] eqn:hn; [|discriminate].
    destruct (mvp_nred2 c a) as [a'|] eqn:ha'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tInd ht) as [mdecl [idecl [hw [hd [hc hinst]]]]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Ind typing Σ Γ i u u args _ mdecl idecl hw hd hc hc _ _).
    + reflexivity.
    + exact (mvp_nc_ctx_inst Σ Γ args _ hinst n a a' hn (fun T hT => IH _ _ _ _ hT ha')).
  - destruct t as [| | | | | | | | | | | |ci p c0 brs| | | | | | | ]; try discriminate.
    destruct (mvp_nred2 c c0) as [c0'|] eqn:hc'; [|discriminate]. cbn. intros [= <-].
    exact (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ ht
             (fun A hA => IH _ _ _ _ hA hc')).
  - exact (mvp_nfold_sound k Γ t t' Ty ht).
  - destruct t as [| | | | | | | | | | |i k u args| | | | | | | | ]; try discriminate.
    destruct (nth_error args n) as [a|] eqn:hn; [|discriminate].
    destruct (mvp_nred2 c a) as [a'|] eqn:ha'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tConstruct ht) as [mdecl [idecl [cdecl [hw [hd [hc hinst]]]]]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Construct typing Σ Γ i k u u args _ mdecl idecl cdecl hw hd hc hc _ _).
    + reflexivity.
    + exact (mvp_nc_ctx_inst Σ Γ args _ hinst n a a' hn (fun T hT => IH _ _ _ _ hT ha')).
  - destruct t as [| | | | | |na s s2 A B b| | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_nred2 c A) as [A'|] eqn:hA'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tLambda ht) as [hj [hB hb]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Lambda typing Σ Γ na na A A' B B s s s2 s2 b b _ _ _ _ _ hj _ _ (mvp_nc_refl Σ hb)).
    + reflexivity.
    + reflexivity.
    + exact (mvp_wfs2 (unlift_TypUniv hj)).
    + reflexivity.
    + exact (mvp_wfs2 hB).
    + exact (IH _ _ _ _ (unlift_TypUniv hj) hA').
    + exact (mvp_nc_refl Σ hB).
  - destruct t as [| | | | | |na s s2 A B b| | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_nred2 c B) as [B'|] eqn:hB'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tLambda ht) as [hj [hB hb]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Lambda typing Σ Γ na na A A B B' s s s2 s2 b b _ _ _ _ _ hj _ _ (mvp_nc_refl Σ hb)).
    + reflexivity.
    + reflexivity.
    + exact (mvp_wfs2 (unlift_TypUniv hj)).
    + reflexivity.
    + exact (mvp_wfs2 hB).
    + exact (mvp_nc_refl Σ (unlift_TypUniv hj)).
    + exact (IH _ _ _ _ hB hB').
  - destruct t as [| | | | |na s s2 A B| | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_nred2 c A) as [A'|] eqn:hA'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tProd ht) as [hj hB].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Prod typing Σ Γ na na A A' B B s s s2 s2 _ _ _ _ _ hj _ (mvp_nc_refl Σ hB)).
    + reflexivity.
    + reflexivity.
    + exact (mvp_wfs2 (unlift_TypUniv hj)).
    + reflexivity.
    + exact (mvp_wfs2 hB).
    + exact (IH _ _ _ _ (unlift_TypUniv hj) hA').
Qed.

End Sound.
End Red2.
