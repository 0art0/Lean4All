(** * The raise check with sort equality through the oracle and lift
    composition (run 120, D119-2)

    [mvp_ru] (NestedMvpConvRup.v) decides [tUp sa sb a = b : tSort sb] by
    the rule [conv_up_Ind].  It is refused on two shapes that the rules
    accept:

    - the middle argument [tUp x y a0] of a moved argument is built at the
      INFERRED sort [y] of the expected argument, and the declared type of
      the parameter must be literally [tSort y]; when the expected argument
      is itself an inductive node whose sort is only EQUAL to the declared
      one (e.g. [def@{l,l} ..] at [max(0,191,l)] under a parameter of type
      [Type@{l}]) the test is refused;
    - an argument that is already a lift, [tUp s0 s1 a0], against a lift of
      the same code to another sort needs the composition of lifts.

    [mvp_ru2] is the same decision with
    - the middle argument built along the telescope at the DECLARED sort of
      the parameter ([mvp_rup_midt], [mvp_rup_midst]);
    - the target sort compared with the sort of the expected node by
      equality or by the oracle in both directions ([mvp_seqb]; the rule
      [conv_up_Ind] asks [eq_sort], and the type of the second step is
      converted by [conv_Sort] and [conv_Conv]);
    - one more case, [a = tUp s0 s1 a0] with [s1 = sa]: by [conv_up_up] the
      problem is [tUp s0 sb a0 = b], decided by the recursive call.
    Structural on [a]; no fuel.  The soundness statement gains the premise
    [wf_sort Σ sb], which every caller has.

    [mvp_cv_d9] is [mvp_cv_d8], or the raise check at [mvp_ru2] (also after
    one [mvp_dbn] unfolding).  Old implies new: [mvp_cv_d9_of_d8].
    Soundness [mvp_cv_d9_sound] has the hypotheses of [mvp_cv_d8_sound].
    Existing typing/conversion rules only; universe facts come from the
    oracle [mvp_upb] alone. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWfUniverses PCUICCtxInst.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaAdmissible PCUICGlobalEnv PCUICConversionBoundary.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpConvD NestedMvpConvUpN NestedMvpConvCert NestedMvpConvRup.
Set Default Goal Selector "!".

Section Rup2.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

(** Equality of sorts: literal, or both directions of the oracle. *)
Definition mvp_seqb (s s' : Sort.t) : bool :=
  if s == s' then true else if mvp_upb s s' then mvp_upb s' s else false.

(** The middle argument at the declared type [T] of the parameter: the
    inferred one when it is the expected one, else the inferred one under
    one lift from its inferred sort to the declared sort. *)
Definition mvp_rup_midt (Γ : context) (a a' T : term) : term :=
  if a == a' then a else
  match T with
  | tSort y =>
    match mvp_infer_app lk oki Γ a with
    | Some (tSort x) => tUp x y a
    | _ => a
    end
  | _ => a
  end.

Fixpoint mvp_rup_midst (Γ : context) (l l' : list term) (Δ : context) {struct l} : list term :=
  match l, l', Δ with
  | a :: l, a' :: l', d :: Δ =>
    let m := mvp_rup_midt Γ a a' d.(decl_type) in
    m :: mvp_rup_midst Γ l l' (subst_telescope [m] 0 Δ)
  | _, _, _ => []
  end.

Section RArgs.
Context (Γ : context) (ru : term -> Sort.t -> Sort.t -> term -> bool).
Fixpoint mvp_rup_args2 (l l' : list term) (Δ : context) {struct l} : bool :=
  match l, l', Δ with
  | [], [], [] => true
  | a0 :: l, a' :: l', d :: Δ =>
    match d.(decl_body) with
    | None =>
      let m := mvp_rup_midt Γ a0 a' d.(decl_type) in
      if (if m == a' then mvp_check_app lk oki Γ m d.(decl_type) else
          match m with
          | tUp x y a1 => if (a1 == a0) && (d.(decl_type) == tSort y) then ru a0 x y a' else false
          | _ => false
          end)
      then mvp_rup_args2 l l' (subst_telescope [m] 0 Δ) else false
    | Some _ => false
    end
  | _, _, _ => false
  end.
End RArgs.

Fixpoint mvp_ru2 (a : term) (Γ : context) (sa sb : Sort.t) (b : term) {struct a} : bool :=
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
            mvp_rup_args2 Γ (fun a0 x y a' => mvp_ru2 a0 Γ x y a') args args' Δ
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
    if mvp_check_app lk oki Γ a0 (tSort s0) then mvp_ru2 a0 Γ s0 sb b
    else false else false else false
  | _ => false
  end.

Definition mvp_cv_rup2 (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_infer_app lk oki Γ T with
  | Some (tSort sT) => if mvp_upb sT s then mvp_ru2 T Γ sT s B else false
  | _ => false
  end.

Definition mvp_cv_rupd2 (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_rup2 Γ s T B then true else
  match mvp_dbn lk oki Γ T with
  | Some (T1, tSort _) => mvp_cv_rup2 Γ s T1 B
  | _ => false
  end.

Definition mvp_cv_d9 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_d8 lk oki decls Γ s T B then true else mvp_cv_rupd2 Γ s T B.

Lemma mvp_cv_d9_of_d8 decls Γ s T B : mvp_cv_d8 lk oki decls Γ s T B -> mvp_cv_d9 decls Γ s T B.
Proof. rw /mvp_cv_d9 => ->. reflexivity. Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_seqb_sound s s' : mvp_seqb s s' -> eq_sort Σ s s'.
Proof.
  rw /mvp_seqb. case: ifP => e.
  - intros _. apply eqb_eq in e. subst s'. reflexivity.
  - case: ifP => h1; [|discriminate]. intros h2.
    apply leq_sort_antisym; [exact (mvp_up_sound_ext Σ hup _ _ h1)|exact (mvp_up_sound_ext Σ hup _ _ h2)].
Qed.

Lemma mvp_subst_telescope_wf m Δ : wf_universes Σ m -> wf_ctx_universes Σ Δ ->
  wf_ctx_universes Σ (subst_telescope [m] 0 Δ).
Proof.
  intros hm. rw /wf_ctx_universes /subst_telescope /mapi. generalize 0 at 2.
  induction Δ as [|d Δ IH]; intros k; cbn; [done|].
  move=> /andP [hd hΔ]. apply/andP; split; [|exact (IH _ hΔ)].
  have hs : All (wf_universes Σ) [m] by repeat constructor.
  have es : forall t, on_universes (wf_universeb Σ) closedu (subst [m] (k + 0) t) = on_universes (wf_universeb Σ) closedu t.
  { intros t. exact (wf_universes_subst Σ [m] (k + 0) t hs). }
  move: hd. rw /wf_decl_universes /on_decl_universes.
  destruct d as [na [b|] ty s]; cbn; rw !es; done.
Qed.

Lemma mvp_rup_midt_wf Γ a a' T : wf_local Σ Γ -> wf_universes Σ a -> wf_universes Σ T ->
  wf_universes Σ (mvp_rup_midt Γ a a' T).
Proof.
  intros hw hu hT. rw /mvp_rup_midt.
  destruct (a == a'); [exact hu|].
  destruct T as [| | |y| | | | | | | | | | | | | | | | ]; try exact hu.
  destruct (mvp_infer_app lk oki Γ a) as [[| | |x| | | | | | | | | | | | | | | |]|] eqn:hi; try exact hu.
  have ta := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) a Γ _ hi hw hu.
  pose proof (typing_wf_sort wfΣ ta) as hwa.
  cbn. apply/andP; split; [apply/andP; split; [now apply/wf_sort_reflect|exact hT]|exact hu].
Qed.

Lemma mvp_decl_type_wf d Δ : wf_ctx_universes Σ (d :: Δ) -> wf_universes Σ d.(decl_type) × wf_ctx_universes Σ Δ.
Proof.
  rw /wf_ctx_universes. cbn. move=> /andP [hd hΔ]. split; [|exact hΔ].
  move: hd. rw /wf_decl_universes /on_decl_universes. by move=> /andP [_ /andP [h _]].
Qed.

Lemma mvp_rup_midst_wf Γ args : forall args' Δ, wf_local Σ Γ -> wf_ctx_universes Σ Δ ->
  forallb (wf_universes Σ) args -> forallb (wf_universes Σ) (mvp_rup_midst Γ args args' Δ).
Proof.
  induction args as [|a args IH]; intros [|a' args'] [|d Δ] hw hΔ; cbn; try reflexivity.
  move=> /andP [h hs].
  destruct (mvp_decl_type_wf d Δ hΔ) as [hT hΔ'].
  have hm := mvp_rup_midt_wf Γ a a' d.(decl_type) hw h hT.
  apply/andP; split; [exact hm|].
  exact (IH _ _ hw (mvp_subst_telescope_wf _ _ hm hΔ') hs).
Qed.

Lemma mvp_rup_args2_sound Γ (hw : wf_local Σ Γ) (ru : term -> Sort.t -> Sort.t -> term -> bool) args :
  All (fun a => forall sa sb b, ru a sa sb b -> wf_universes Σ a -> wf_universes Σ b -> wf_sort Σ sb ->
        convSpec0 typing Σ Γ (tUp sa sb a) b (tSort sb)) args ->
  forall args' Δ, mvp_rup_args2 Γ ru args args' Δ -> wf_ctx_universes Σ Δ ->
  forallb (wf_universes Σ) args -> forallb (wf_universes Σ) args' ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ (mvp_rup_midst Γ args args' Δ) args' Δ.
Proof.
  intros X. induction X as [|a args ha _ IH]; intros args' Δ.
  - destruct args', Δ; cbn; try discriminate. intros. constructor.
  - destruct args' as [|a' args'], Δ as [|[na [b|] ty s] Δ]; cbn; try discriminate.
    case: ifP => hc; [|discriminate]. move=> hr hΔ /andP [hu hus] /andP [hu' hus'].
    move: hΔ => /andP [/andP [hT _] hΔ'].
    have hm := mvp_rup_midt_wf Γ a a' ty hw hu hT.
    constructor.
    + destruct (mvp_rup_midt Γ a a' ty == a') eqn:e.
      * apply eqb_eq in e. rw e. rw e in hc. apply conv_Refl.
        exact (mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ a' ty hc hw hu').
      * destruct (mvp_rup_midt Γ a a' ty) as [| | | |x y a1| | | | | | | | | | | | | | | ]; try discriminate.
        move: hc. case: ifP => hc; [|discriminate]. move=> hru.
        move/andP: hc => [e1 e2]. apply eqb_eq in e1. apply eqb_eq in e2. subst a1 ty.
        refine (ha x y a' hru hu hu' _). cbn in hT. now apply/wf_sort_reflect.
    + exact (IH _ _ hr (mvp_subst_telescope_wf _ _ hm hΔ') hus hus').
Qed.

Lemma mvp_ru2_sound a : forall Γ sa sb b, mvp_ru2 a Γ sa sb b -> wf_local Σ Γ ->
  wf_universes Σ a -> wf_universes Σ b -> wf_sort Σ sb -> convSpec0 typing Σ Γ (tUp sa sb a) b (tSort sb).
Proof.
  induction a using term_forall_list_ind; intros Γ sa sb b; cbn [mvp_ru2];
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

Lemma mvp_cv_rup2_sound : mvp_cv_sound Σ mvp_cv_rup2.
Proof.
  intros Γ s T B. rw /mvp_cv_rup2.
  destruct (mvp_infer_app lk oki Γ T) as [[| | |sT| | | | | | | | | | | | | | | |]|] eqn:hi; try discriminate.
  case: ifP => hle; [|discriminate].
  intros h hw t tT tB.
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ tT)) as [_ huT].
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ tB)) as [huB _].
  have tTs := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hi hw huT.
  pose proof (typing_wf_sort wfΣ tB) as hws.
  pose proof (mvp_up_sound_ext Σ hup _ _ hle) as hle'.
  have tr : Σ ;;; Γ |- t : tUp sT s T by exact (type_Raise Σ Γ t T sT s tT tTs hws hle').
  have c := mvp_ru2_sound T Γ sT s B h hw huT huB hws.
  exact (type_Conv _ _ _ _ _ _ tr tB c).
Qed.

Lemma mvp_cv_rupd2_sound : mvp_cv_sound Σ mvp_cv_rupd2.
Proof.
  intros Γ s T B. rw /mvp_cv_rupd2.
  destruct (mvp_cv_rup2 Γ s T B) eqn:h0.
  { intros _. exact (mvp_cv_rup2_sound Γ s T B h0). }
  destruct (mvp_dbn lk oki Γ T) as [[T1 Ty1]|] eqn:hd; [|discriminate].
  destruct Ty1 as [| | |s0| | | | | | | | | | | | | | | | ]; try discriminate.
  intros h hw t t0 tB.
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
  destruct (mvp_dbn_sound lk oki Σ wfΣ hlk hoki T Γ _ _ hd hw hu0) as [c1 t1].
  exact (mvp_cv_rup2_sound Γ s T1 B h hw t (type_Conv _ _ _ _ _ _ t0 t1 c1) tB).
Qed.

Theorem mvp_cv_d9_sound decls : mvp_cv_sound Σ (mvp_cv_d9 decls).
Proof.
  pose proof (@mvp_cv_d8_sound lk oki orc cf gc pc pst gcc Σ wfΣ hlk hoki hup decls) as h8.
  intros Γ s T B. rw /mvp_cv_d9.
  destruct (mvp_cv_d8 lk oki decls Γ s T B) eqn:h.
  - intros _. exact (h8 Γ s T B h).
  - exact (mvp_cv_rupd2_sound Γ s T B).
Qed.

End Sound.
End Rup2.
