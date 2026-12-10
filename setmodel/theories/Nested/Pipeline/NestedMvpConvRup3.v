(* Distributed under the terms of the MIT license. *)
(** * Run 129 (F1): the raise check with a lift on the expected side

    [mvp_ru2] (NestedMvpConvRup2.v) decides [tUp sa sb a = b : tSort sb]
    when [b] is an inductive node or [a] a lift.  On the late field 7 of
    [type_Fix] / [type_CoFix] of [typing] the inferred argument type
    [mfixpoint (tUp Sort.t) term] unfolds ([mvp_dbn]) to
    [list (def (tUp Sort.t) term)] while the expected one is
    [list (tUp (def Sort.t term))]: under [list] the inferred inductive
    [def (tUp ..) ..] meets a LIFT [tUp x sb (def ..)] on the expected side.
    [mvp_ru3_upr] handles that shape: [b = tUp x sb ae] and [mvp_ru2] relates
    [tUp x sa ae] to [a]; then [conv_Sym], [conv_Up] (congruence under the
    outer lift) and [conv_up_up] (composition) give
    [tUp sa sb a = tUp x sb ae].  [mvp_ru3] is [mvp_ru2] (tried first) plus
    that arm, recursively through the inductive arguments.  [mvp_cv_rup3],
    [mvp_cv_rupd3] (one [mvp_dbn] unfolding of the inferred type) and
    [mvp_cv_d11 := if mvp_cv_d10 then true else mvp_cv_rupd3] are the
    corresponding oracles; old implies new ([mvp_cv_d11_of_d10]); soundness
    [mvp_cv_d11_sound] has the hypotheses of [mvp_cv_d10_sound].  Existing
    typing/conversion rules only. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWfUniverses PCUICCtxInst.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaAdmissible PCUICGlobalEnv PCUICConversionBoundary.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpConvD NestedMvpConvUpN NestedMvpConvCert NestedMvpConvRup NestedMvpConvRup2 NestedMvpConvD10.
Set Default Goal Selector "!".

Section Rup3.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Local Abbreviation mvp_rup_midst := (mvp_rup_midst lk oki).
Local Abbreviation mvp_rup_args2 := (mvp_rup_args2 lk oki).

(** [tUp sa sb a = tUp x sb ae] from [tUp x sa ae = a] ([mvp_ru2]). *)
Definition mvp_ru3_upr (a : term) (Γ : context) (sa sb : Sort.t) (b : term) : bool :=
  match b with
  | tUp x sb' ae =>
    if sb' == sb then if mvp_upb x sa then if mvp_upb sa sb then
    if mvp_check_app lk oki Γ ae (tSort x) then
    if mvp_check_app lk oki Γ a (tSort sa) then mvp_ru2 lk oki ae Γ x sa a
    else false else false else false else false else false
  | _ => false
  end.

Fixpoint mvp_ru3 (a : term) (Γ : context) (sa sb : Sort.t) (b : term) {struct a} : bool :=
  if mvp_ru2 lk oki a Γ sa sb b then true else
  if mvp_ru3_upr a Γ sa sb b then true else
  if mvp_ru_refl lk oki Γ sa sb a b then true else
  match a with
  | tInd i u args =>
    match b with
    | tInd i' u' args' =>
      match lk i.(inductive_mind) with
      | Some (InductiveDecl mdecl) =>
        match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance) with
        | Some idecl, Some v =>
          let Δ := List.rev (ind_telescope mdecl idecl u') in
          let mids := mvp_rup_midst Γ args args' Δ in
          let sb' := subst_instance_sort u' idecl.(ind_sort) in
          if (i == i') && (sa == subst_instance_sort u idecl.(ind_sort)) then
          if mvp_seqb sb' sb then
          if ind_movable i mdecl idecl && mvp_varb v u u' && forallb2 mvp_up_shapeb args mids then
          if mvp_upb sa sb then
          if oki mdecl.(ind_universes) u' then
          if mvp_check_app lk oki Γ (tInd i u args) (tSort sa) then
          if mvp_check_app lk oki Γ (tInd i u' mids) (tSort sb') then
            mvp_rup_args2 Γ (fun a0 x y a' => mvp_ru3 a0 Γ x y a') args args' Δ
          else false else false else false else false else false else false else false
        | _, _ => false
        end
      | _ => false
      end
    | _ => false
    end
  | tUp s0 s1 a0 =>
    if (s1 == sa) && mvp_upb s0 s1 then
    if mvp_upb s1 sb then
    if mvp_check_app lk oki Γ a0 (tSort s0) then mvp_ru3 a0 Γ s0 sb b
    else false else false else false
  | _ => false
  end.

Definition mvp_cv_rup3 (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_infer_app lk oki Γ T with
  | Some (tSort sT) => if mvp_upb sT s then mvp_ru3 T Γ sT s B else false
  | _ => false
  end.

Definition mvp_cv_rupd3 (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_rup3 Γ s T B then true else
  match mvp_dbn lk oki Γ T with
  | Some (T1, tSort _) => mvp_cv_rup3 Γ s T1 B
  | _ => false
  end.

Definition mvp_cv_d11 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_d10 lk oki decls Γ s T B then true else mvp_cv_rupd3 Γ s T B.

Lemma mvp_cv_d11_of_d10 decls Γ s T B : mvp_cv_d10 lk oki decls Γ s T B -> mvp_cv_d11 decls Γ s T B.
Proof. rw /mvp_cv_d11 => ->. reflexivity. Qed.

Lemma mvp_ru3_of_ru2 a Γ sa sb b : mvp_ru2 lk oki a Γ sa sb b -> mvp_ru3 a Γ sa sb b.
Proof. destruct a; cbn [mvp_ru3]; move=> ->; reflexivity. Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Let mvp_ru2_sound := @mvp_ru2_sound lk oki orc cf gc pc pst gcc Σ wfΣ hlk hoki hup.
Let mvp_rup_midst_wf := @mvp_rup_midst_wf lk oki orc cf gc pc pst gcc Σ wfΣ hlk hoki hup.
Let mvp_rup_args2_sound := @mvp_rup_args2_sound lk oki orc cf gc pc pst gcc Σ wfΣ hlk hoki hup.
Let mvp_seqb_sound := @mvp_seqb_sound orc Σ hup.

Lemma mvp_ru3_upr_sound a Γ sa sb b : mvp_ru3_upr a Γ sa sb b -> wf_local Σ Γ ->
  wf_universes Σ a -> wf_universes Σ b -> wf_sort Σ sb -> convSpec0 typing Σ Γ (tUp sa sb a) b (tSort sb).
Proof.
  rw /mvp_ru3_upr. destruct b; try (move=> h; discriminate h).
  case: ifP => e1; [|discriminate]. case: ifP => hl1; [|discriminate]. case: ifP => hl2; [|discriminate].
  case: ifP => hc1; [|discriminate]. case: ifP => hc2; [|discriminate].
  move=> h hw hua hub hws. apply eqb_eq in e1. subst.
  cbn in hub. move/andP: hub => [/andP [hwx _] hu0].
  have hwx' : wf_sort Σ s by now apply/wf_sort_reflect.
  have tae := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc1 hw hu0.
  have ta := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc2 hw hua.
  pose proof (typing_wf_sort wfΣ ta) as hwsa.
  pose proof (mvp_up_sound_ext Σ hup _ _ hl1) as hle1.
  pose proof (mvp_up_sound_ext Σ hup _ _ hl2) as hle2.
  have c0 := mvp_ru2_sound _ Γ s sa a h hw hu0 hua hwsa.
  have c1 := conv_Sym typing Σ Γ _ _ _ c0.
  have c2 := conv_Up typing Σ Γ a _ sa sb sa sb hwsa hws hwsa hws ltac:(reflexivity) ltac:(reflexivity) hle2 hle2 c1.
  have c3 := conv_up_up typing Σ Γ b s sa sb tae hwsa hws hle1 hle2.
  exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c2 (c3 gc)).
Qed.

Lemma mvp_ru3_sound a : forall Γ sa sb b, mvp_ru3 a Γ sa sb b -> wf_local Σ Γ ->
  wf_universes Σ a -> wf_universes Σ b -> wf_sort Σ sb -> convSpec0 typing Σ Γ (tUp sa sb a) b (tSort sb).
Proof.
  induction a using term_forall_list_ind; intros Γ sa sb b; cbn [mvp_ru3];
    (destruct (mvp_ru2 lk oki _ Γ sa sb b) eqn:h2;
      [intros _ hw hua hub hws; exact (mvp_ru2_sound _ Γ sa sb b h2 hw hua hub hws)|]);
    (destruct (mvp_ru3_upr _ Γ sa sb b) eqn:h3;
      [intros _ hw hua hub hws; exact (mvp_ru3_upr_sound _ Γ sa sb b h3 hw hua hub hws)|]);
    (destruct (mvp_ru_refl lk oki Γ sa sb _ b) eqn:hr;
      [intros _ hw _ hub _; exact (mvp_ru_refl_sound lk oki Σ hlk hoki Γ sa sb _ b hr hw hub)|]); try discriminate.
  - (* an inductive node *)
    clear hr. rename i into j, args into l.
    destruct b as [| | | | | | | | | |i' u' args'| | | | | | | | | ]; try discriminate.
    destruct (lk (inductive_mind j)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind j)) as [idecl|] eqn:hbd; [|discriminate].
    destruct (ind_variance mdecl) as [v|] eqn:ev; [|discriminate].
    cbv zeta. case: ifP => hc; [|discriminate]. case: ifP => hseq; [|discriminate].
    case: ifP => hc3; [|discriminate]. case: ifP => hup1; [|discriminate].
    case: ifP => hoku; [|discriminate]. case: ifP => hc1; [|discriminate]. case: ifP => hc2; [|discriminate].
    move=> hargs hw hua hub hws.
    move/andP: hc => [ei esa]. move/andP: hc3 => [/andP [hmov hv] hsh].
    apply eqb_eq in ei. apply eqb_eq in esa. subst i' sa.
    have decl : declared_inductive Σ j mdecl idecl.
    { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind j); rw /lookup_env in e; rw -e; exact hl|exact hbd]. }
    cbn in hua, hub. move/andP: hua => [hui huas]. move/andP: hub => [hui' huas'].
    have hcu2 := hoki _ _ hoku hui'.
    destruct (PCUICConversionBoundary.conv_boundary_ind_telescope (Σ := Σ) (Γ := Γ) hw decl hcu2) as [hwl hws'].
    have hΔ : wf_ctx_universes Σ (List.rev (ind_telescope mdecl idecl u')).
    { pose proof (env_prop_wf_local wf_types Σ wfΣ _ hwl) as h. cbn in h.
      move: h. rw /wf_ctx_universes /app_context forallb_app forallb_rev. by move=> /andP [h _]. }
    have hum := mvp_rup_midst_wf Γ l args' _ hw hΔ huas.
    have huT : wf_universes Σ (tInd j u l) by (cbn; rw hui; exact huas).
    have huM : wf_universes Σ (tInd j u' (mvp_rup_midst Γ l args' (List.rev (ind_telescope mdecl idecl u'))))
      by (cbn; rw hui'; exact hum).
    have tA := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc1 hw huT.
    have tM := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc2 hw huM.
    destruct (PCUICAlphaAdmissible.inversion_tInd tA) as [m1 [i1 [_ [hd1 [hcu1 hinst1]]]]].
    destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd1) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
    destruct (PCUICAlphaAdmissible.inversion_tInd tM) as [m2 [i2 [_ [hd2 [_ hinst2]]]]].
    destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd2) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
    pose proof (mvp_up_sound_ext Σ hup _ _ hup1) as hle.
    pose proof (mvp_seqb_sound _ _ hseq) as heq.
    have c1 : convSpec0 typing Σ Γ (tUp (subst_instance_sort u (ind_sort idecl)) sb (tInd j u l))
        (tInd j u' (mvp_rup_midst Γ l args' (List.rev (ind_telescope mdecl idecl u')))) (tSort sb).
    { exact (conv_up_Ind typing Σ Γ j u u' l _ mdecl idecl v _ hw decl ev hmov hcu1 hcu2
        (mvp_varb_sound Σ v u u' hv) hinst1 hinst2 (mvp_up_shapeb_sound l _ hsh) hws hle heq). }
    have c2 : convSpec0 typing Σ Γ (tInd j u' (mvp_rup_midst Γ l args' (List.rev (ind_telescope mdecl idecl u')))) (tInd j u' args')
        (tSort (subst_instance_sort u' (ind_sort idecl))).
    { refine (conv_Ind typing Σ Γ j u' u' _ args' mdecl idecl hw decl hcu2 hcu2 _ _).
      - reflexivity.
      - refine (mvp_rup_args2_sound Γ hw _ l _ args' _ hargs hΔ huas huas').
        clear -X hw. induction X as [|a0 l h0 _ IH]; constructor; [|exact IH].
        intros sa sb b hru hu0 hub hwsb. exact (h0 Γ sa sb b hru hw hu0 hub hwsb). }
    have c3 : convSpec0 typing Σ Γ (tInd j u' (mvp_rup_midst Γ l args' (List.rev (ind_telescope mdecl idecl u')))) (tInd j u' args')
        (tSort sb).
    { refine (conv_Conv typing Σ Γ _ _ _ _ (Sort.super sb) c2 _ _).
      - apply type_Sort; [exact hw|exact hws].
      - exact (conv_Sort typing Σ Γ _ sb hw hws' hws heq). }
    exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c1 c3).
  - (* a lift: composition *)
    clear hr. case: ifP => hc; [|discriminate]. case: ifP => hle2; [|discriminate].
    case: ifP => hc0; [|discriminate]. move=> hru hw hua hub hws.
    move/andP: hc => [e1 hle1]. apply eqb_eq in e1. subst sa.
    cbn in hua. move/andP: hua => [/andP [hw0 hw1] hu0].
    have ta0 := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc0 hw hu0.
    have hws1 : wf_sort Σ s' by now apply/wf_sort_reflect.
    pose proof (conv_up_up typing Σ Γ a s s' sb ta0 hws1 hws
      (mvp_up_sound_ext Σ hup _ _ hle1) (mvp_up_sound_ext Σ hup _ _ hle2)) as c1.
    have c2 := IHa Γ s sb b hru hw hu0 hub hws.
    exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c1 c2).
Qed.

Lemma mvp_cv_rup3_sound : mvp_cv_sound Σ mvp_cv_rup3.
Proof.
  intros Γ s T B. rw /mvp_cv_rup3.
  destruct (mvp_infer_app lk oki Γ T) as [[| | |sT| | | | | | | | | | | | | | | |]|] eqn:hi; try discriminate.
  case: ifP => hle; [|discriminate].
  intros h hw t tT tB.
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ tT)) as [_ huT].
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ tB)) as [huB _].
  have tTs := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hi hw huT.
  pose proof (typing_wf_sort wfΣ tB) as hws.
  pose proof (mvp_up_sound_ext Σ hup _ _ hle) as hle'.
  have tr : Σ ;;; Γ |- t : tUp sT s T by exact (type_Raise Σ Γ t T sT s tT tTs hws hle').
  have c := mvp_ru3_sound T Γ sT s B h hw huT huB hws.
  exact (type_Conv _ _ _ _ _ _ tr tB c).
Qed.

Lemma mvp_cv_rupd3_sound : mvp_cv_sound Σ mvp_cv_rupd3.
Proof.
  intros Γ s T B. rw /mvp_cv_rupd3.
  destruct (mvp_cv_rup3 Γ s T B) eqn:h0.
  { intros _. exact (mvp_cv_rup3_sound Γ s T B h0). }
  destruct (mvp_dbn lk oki Γ T) as [[T1 Ty1]|] eqn:hd; [|discriminate].
  destruct Ty1 as [| | |s0| | | | | | | | | | | | | | | | ]; try discriminate.
  intros h hw t t0 tB.
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
  destruct (mvp_dbn_sound lk oki Σ wfΣ hlk hoki T Γ _ _ hd hw hu0) as [c1 t1].
  exact (mvp_cv_rup3_sound Γ s T1 B h hw t (type_Conv _ _ _ _ _ _ t0 t1 c1) tB).
Qed.

Theorem mvp_cv_d11_sound decls : mvp_cv_sound Σ (mvp_cv_d11 decls).
Proof.
  pose proof (@mvp_cv_d10_sound lk oki orc cf gc pc pst gcc Σ wfΣ hlk hoki hup decls) as h10.
  intros Γ s T B. rw /mvp_cv_d11.
  destruct (mvp_cv_d10 lk oki decls Γ s T B) eqn:h.
  - intros _. exact (h10 Γ s T B h).
  - exact (mvp_cv_rupd3_sound Γ s T B).
Qed.

End Sound.
End Rup3.
