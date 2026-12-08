(* Distributed under the terms of the MIT license. *)
(** * Run 116 (D115-2): raising through nested template inductives

    The inferred type [T] and the expected type [B] are the same inductive
    at two instances, the EXPECTED one being the lift of the inferred one,
    possibly through several nested inductives:
    [list@{l} (def@{w} Sort.t term)] against
    [list@{l'} (def@{w'} (tUp _ _ Sort.t) term)].  This is the orientation
    opposite to [mvp_cv_upn] (NestedMvpConvUpN.v), where the inferred type
    carries the lifts.

    [mvp_ru a Γ sa sb b] decides a conversion
    [tUp sa sb a =s b : tSort sb]:
    - [b] is literally [tUp sa sb a], typed at [tSort sb]
      ([mvp_ru_refl], [conv_Refl]); or
    - [a = tInd i u args] and [b = tInd i u' args'] for a movable inductive
      with a variance, [sa]/[sb] being literally its sort at [u]/[u'], the
      instances equal at the non-[Irrelevant] positions ([mvp_varb]),
      [sa <= sb] by the oracle.  The middle arguments
      [mids = map2 (mvp_rup_mid Γ) args args'] keep an argument equal to the
      expected one and put the others under one lift between their inferred
      sorts.  The step [tUp sa sb (tInd i u args) =s tInd i u' mids] is
      [conv_up_Ind]; then [conv_Ind] compares [mids] with [args']
      ([mvp_rup_args]): a middle argument is the expected one (checked
      against the telescope), or it is a lift [tUp x y a0] which is
      compared with the expected argument by [mvp_ru] again.
    The recursion is structural on [a]: any depth of nesting, any movable
    inductive with a variance; no fuel.

    [mvp_cv_rup Γ s T B]: infer the sort [sT] of [T], ask [sT <= s] to the
    oracle, then [mvp_ru T Γ sT s B].  Sound by [type_Raise] then
    [type_Conv] ([mvp_cv_rup_sound], in the form [mvp_cv_sound]).
    [mvp_cv_rupd] also tries after one [mvp_dbn] unfolding of [T].

    [mvp_cv_d8] is [mvp_cv_d7] (NestedMvpConvCert.v), or [mvp_cv_rupd], or
    the certified unfolding [mvp_cv_c7] of the expected type followed by
    [mvp_cv_d6v = mvp_cv_d6u or mvp_cv_rupd].  Old implies new:
    [mvp_cv_d8_of_d7].  Soundness [mvp_cv_d8_sound] has the hypotheses of
    [mvp_cv_d7_sound].  Existing typing/conversion rules only; universe
    facts come from the oracle [mvp_upb] alone. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWfUniverses PCUICCtxInst.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaAdmissible PCUICGlobalEnv.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpConvD NestedMvpConvUpN NestedMvpConvCert.
Set Default Goal Selector "!".

Section Rup.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

(** The middle argument: the inferred one when it is the expected one, else
    the inferred one under one lift between the two inferred sorts. *)
Definition mvp_rup_mid (Γ : context) (a a' : term) : term :=
  if a == a' then a else
  match mvp_infer_app lk oki Γ a, mvp_infer_app lk oki Γ a' with
  | Some (tSort x), Some (tSort y) => tUp x y a
  | _, _ => a
  end.

Section RArgs.
Context (Γ : context) (ru : term -> Sort.t -> Sort.t -> term -> bool).
Fixpoint mvp_rup_args (l l' : list term) (Δ : context) {struct l} : bool :=
  match l, l', Δ with
  | [], [], [] => true
  | a0 :: l, a' :: l', d :: Δ =>
    match d.(decl_body) with
    | None =>
      let m := mvp_rup_mid Γ a0 a' in
      (if m == a' then mvp_check_app lk oki Γ m d.(decl_type) else
       match m with
       | tUp x y a1 => if (a1 == a0) && (d.(decl_type) == tSort y) then ru a0 x y a' else false
       | _ => false
       end) && mvp_rup_args l l' (subst_telescope [m] 0 Δ)
    | Some _ => false
    end
  | _, _, _ => false
  end.
End RArgs.

Definition mvp_ru_refl (Γ : context) (sa sb : Sort.t) (a b : term) : bool :=
  if b == tUp sa sb a then mvp_check_app lk oki Γ b (tSort sb) else false.

Fixpoint mvp_ru (a : term) (Γ : context) (sa sb : Sort.t) (b : term) {struct a} : bool :=
  if mvp_ru_refl Γ sa sb a b then true else
  match a with
  | tInd i u args =>
    match b with
    | tInd i' u' args' =>
      match lk i.(inductive_mind) with
      | Some (InductiveDecl mdecl) =>
        match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance) with
        | Some idecl, Some v =>
          let mids := map2 (mvp_rup_mid Γ) args args' in
          if (i == i') && (sa == subst_instance_sort u idecl.(ind_sort)) &&
             (sb == subst_instance_sort u' idecl.(ind_sort)) &&
             ind_movable i mdecl idecl && mvp_varb v u u' && forallb2 mvp_up_shapeb args mids &&
             mvp_upb sa sb &&
             mvp_check_app lk oki Γ (tInd i u args) (tSort sa) &&
             mvp_check_app lk oki Γ (tInd i u' mids) (tSort sb)
          then mvp_rup_args Γ (fun a0 x y a' => mvp_ru a0 Γ x y a') args args'
                 (List.rev (ind_telescope mdecl idecl u'))
          else false
        | _, _ => false
        end
      | _ => false
      end
    | _ => false
    end
  | _ => false
  end.

Definition mvp_cv_rup (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_infer_app lk oki Γ T with
  | Some (tSort sT) => if mvp_upb sT s then mvp_ru T Γ sT s B else false
  | _ => false
  end.

Definition mvp_cv_rupd (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_rup Γ s T B then true else
  match mvp_dbn lk oki Γ T with
  | Some (T1, tSort _) => mvp_cv_rup Γ s T1 B
  | _ => false
  end.

Definition mvp_cv_d6v (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_d6u lk oki decls Γ s T B then true else mvp_cv_rupd Γ s T B.

Definition mvp_cv_d8 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_d7 lk oki decls Γ s T B then true else
  if mvp_cv_rupd Γ s T B then true else mvp_cv_c7 lk (mvp_cv_d6v decls) Γ s T B.

Lemma mvp_cv_d8_of_d7 decls Γ s T B : mvp_cv_d7 lk oki decls Γ s T B -> mvp_cv_d8 decls Γ s T B.
Proof. rw /mvp_cv_d8 => ->. reflexivity. Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_rup_mid_wf Γ a a' : wf_local Σ Γ -> wf_universes Σ a -> wf_universes Σ a' ->
  wf_universes Σ (mvp_rup_mid Γ a a').
Proof.
  intros hw hu hu'. rw /mvp_rup_mid.
  destruct (a == a'); [exact hu|].
  destruct (mvp_infer_app lk oki Γ a) as [[| | |x| | | | | | | | | | | | | | | |]|] eqn:hi; try exact hu.
  destruct (mvp_infer_app lk oki Γ a') as [[| | |y| | | | | | | | | | | | | | | |]|] eqn:hi'; try exact hu.
  have ta := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) a Γ _ hi hw hu.
  have tb := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) a' Γ _ hi' hw hu'.
  pose proof (typing_wf_sort wfΣ ta) as hwa.
  pose proof (typing_wf_sort wfΣ tb) as hwb.
  cbn. apply/andP; split; [apply/andP; split; now apply/wf_sort_reflect|exact hu].
Qed.

Lemma mvp_rup_mids_wf Γ args : forall args', wf_local Σ Γ -> forallb (wf_universes Σ) args ->
  forallb (wf_universes Σ) args' -> forallb (wf_universes Σ) (map2 (mvp_rup_mid Γ) args args').
Proof.
  induction args as [|a args IH]; intros [|a' args'] hw; cbn; try reflexivity.
  move=> /andP [h hs] /andP [h' hs']. apply/andP; split.
  - exact (mvp_rup_mid_wf Γ a a' hw h h').
  - exact (IH _ hw hs hs').
Qed.

Lemma mvp_rup_args_sound Γ (hw : wf_local Σ Γ) (ru : term -> Sort.t -> Sort.t -> term -> bool) args :
  All (fun a => forall sa sb b, ru a sa sb b -> wf_universes Σ a -> wf_universes Σ b ->
        convSpec0 typing Σ Γ (tUp sa sb a) b (tSort sb)) args ->
  forall args' Δ, mvp_rup_args Γ ru args args' Δ ->
  forallb (wf_universes Σ) args -> forallb (wf_universes Σ) args' ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ (map2 (mvp_rup_mid Γ) args args') args' Δ.
Proof.
  intros X. induction X as [|a args ha _ IH]; intros args' Δ.
  - destruct args', Δ; cbn; try discriminate. intros. constructor.
  - destruct args' as [|a' args'], Δ as [|[na [b|] ty s] Δ]; cbn; try discriminate.
    move=> /andP [hc hr] /andP [hu hus] /andP [hu' hus'].
    constructor.
    + destruct (mvp_rup_mid Γ a a' == a') eqn:e.
      * apply eqb_eq in e. rw e. rw e in hc. apply conv_Refl.
        exact (mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ a' ty hc hw hu').
      * destruct (mvp_rup_mid Γ a a') as [| | | |x y a1| | | | | | | | | | | | | | | ]; try discriminate.
        move: hc. case: ifP => hc; [|discriminate]. move=> hru.
        move/andP: hc => [e1 e2]. apply eqb_eq in e1. apply eqb_eq in e2. subst a1 ty.
        exact (ha x y a' hru hu hu').
    + exact (IH _ _ hr hus hus').
Qed.

Lemma mvp_ru_refl_sound Γ sa sb a b : mvp_ru_refl Γ sa sb a b -> wf_local Σ Γ ->
  wf_universes Σ b -> convSpec0 typing Σ Γ (tUp sa sb a) b (tSort sb).
Proof.
  rw /mvp_ru_refl. case: ifP => e; [|discriminate]. apply eqb_eq in e. subst b.
  intros hc hw hu. apply conv_Refl.
  exact (mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc hw hu).
Qed.

Lemma mvp_ru_sound a : forall Γ sa sb b, mvp_ru a Γ sa sb b -> wf_local Σ Γ ->
  wf_universes Σ a -> wf_universes Σ b -> convSpec0 typing Σ Γ (tUp sa sb a) b (tSort sb).
Proof.
  induction a using term_forall_list_ind; intros Γ sa sb b; cbn [mvp_ru];
    (destruct (mvp_ru_refl Γ sa sb _ b) eqn:hr;
      [intros _ hw _ hub; exact (mvp_ru_refl_sound Γ sa sb _ b hr hw hub)|]); try discriminate.
  clear hr. rename i into j, args into l.
  destruct b as [| | | | | | | | | |i' u' args'| | | | | | | | | ]; try discriminate.
  destruct (lk (inductive_mind j)) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind j)) as [idecl|] eqn:hbd; [|discriminate].
  destruct (ind_variance mdecl) as [v|] eqn:ev; [|discriminate].
  cbv zeta. case: ifP => hc; [|discriminate]. move=> hargs hw hua hub.
  move/andP: hc => [/andP [/andP [/andP [/andP [/andP [/andP [/andP [ei esa] esb] hmov] hv] hsh] hup1] hc1] hc2].
  apply eqb_eq in ei. apply eqb_eq in esa. apply eqb_eq in esb. subst i' sa sb.
  have decl : declared_inductive Σ j mdecl idecl.
  { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind j); rw /lookup_env in e; rw -e; exact hl|exact hbd]. }
  cbn in hua, hub. move/andP: hua => [hui huas]. move/andP: hub => [hui' huas'].
  have hum := mvp_rup_mids_wf Γ l args' hw huas huas'.
  have huT : wf_universes Σ (tInd j u l) by (cbn; rw hui; exact huas).
  have huM : wf_universes Σ (tInd j u' (map2 (mvp_rup_mid Γ) l args')) by (cbn; rw hui'; exact hum).
  have tA := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc1 hw huT.
  have tM := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc2 hw huM.
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as [m1 [i1 [_ [hd1 [hcu1 hinst1]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd1) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  destruct (PCUICAlphaAdmissible.inversion_tInd tM) as [m2 [i2 [_ [hd2 [hcu2 hinst2]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd2) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  pose proof (typing_wf_sort wfΣ tM) as hws.
  pose proof (mvp_up_sound_ext Σ hup _ _ hup1) as hle.
  have c1 : convSpec0 typing Σ Γ (tUp (subst_instance_sort u (ind_sort idecl)) (subst_instance_sort u' (ind_sort idecl)) (tInd j u l))
      (tInd j u' (map2 (mvp_rup_mid Γ) l args')) (tSort (subst_instance_sort u' (ind_sort idecl))).
  { refine (conv_up_Ind typing Σ Γ j u u' l _ mdecl idecl v _ hw decl ev hmov hcu1 hcu2
      (mvp_varb_sound Σ v u u' hv) hinst1 hinst2 (mvp_up_shapeb_sound l _ hsh) hws hle _).
    reflexivity. }
  have c2 : convSpec0 typing Σ Γ (tInd j u' (map2 (mvp_rup_mid Γ) l args')) (tInd j u' args')
      (tSort (subst_instance_sort u' (ind_sort idecl))).
  { refine (conv_Ind typing Σ Γ j u' u' _ args' mdecl idecl hw decl hcu2 hcu2 _ _).
    - reflexivity.
    - refine (mvp_rup_args_sound Γ hw _ l _ args' _ hargs huas huas').
      clear -X hw. induction X as [|a0 l h0 _ IH]; constructor; [|exact IH].
      intros sa sb b hru hu0 hub. exact (h0 Γ sa sb b hru hw hu0 hub). }
  exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c1 c2).
Qed.

Lemma mvp_cv_rup_sound : mvp_cv_sound Σ mvp_cv_rup.
Proof.
  intros Γ s T B. rw /mvp_cv_rup.
  destruct (mvp_infer_app lk oki Γ T) as [[| | |sT| | | | | | | | | | | | | | | |]|] eqn:hi; try discriminate.
  case: ifP => hle; [|discriminate].
  intros h hw t tT tB.
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ tT)) as [_ huT].
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ tB)) as [huB _].
  have tTs := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hi hw huT.
  pose proof (typing_wf_sort wfΣ tB) as hws.
  pose proof (mvp_up_sound_ext Σ hup _ _ hle) as hle'.
  have tr : Σ ;;; Γ |- t : tUp sT s T by exact (type_Raise Σ Γ t T sT s tT tTs hws hle').
  have c := mvp_ru_sound T Γ sT s B h hw huT huB.
  exact (type_Conv _ _ _ _ _ _ tr tB c).
Qed.

Lemma mvp_cv_rupd_sound : mvp_cv_sound Σ mvp_cv_rupd.
Proof.
  intros Γ s T B. rw /mvp_cv_rupd.
  destruct (mvp_cv_rup Γ s T B) eqn:h0.
  { intros _. exact (mvp_cv_rup_sound Γ s T B h0). }
  destruct (mvp_dbn lk oki Γ T) as [[T1 Ty1]|] eqn:hd; [|discriminate].
  destruct Ty1 as [| | |s0| | | | | | | | | | | | | | | | ]; try discriminate.
  intros h hw t t0 tB.
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
  destruct (mvp_dbn_sound lk oki Σ wfΣ hlk hoki T Γ _ _ hd hw hu0) as [c1 t1].
  exact (mvp_cv_rup_sound Γ s T1 B h hw t (type_Conv _ _ _ _ _ _ t0 t1 c1) tB).
Qed.

Lemma mvp_cv_d6v_sound decls : mvp_cv_sound Σ (mvp_cv_d6v decls).
Proof.
  pose proof (@mvp_cv_d6u_sound cf gc pc pst gcc lk oki orc Σ wfΣ hlk hoki hup decls) as h6.
  intros Γ s T B. rw /mvp_cv_d6v.
  destruct (mvp_cv_d6u lk oki decls Γ s T B) eqn:h.
  - intros _. exact (h6 Γ s T B h).
  - exact (mvp_cv_rupd_sound Γ s T B).
Qed.

Theorem mvp_cv_d8_sound decls : mvp_cv_sound Σ (mvp_cv_d8 decls).
Proof.
  pose proof (@mvp_cv_d7_sound cf gc pc pst gcc lk oki orc Σ wfΣ hlk hoki hup decls) as h7.
  intros Γ s T B. rw /mvp_cv_d8.
  destruct (mvp_cv_d7 lk oki decls Γ s T B) eqn:h.
  { intros _. exact (h7 Γ s T B h). }
  destruct (mvp_cv_rupd Γ s T B) eqn:h'.
  { intros _. exact (mvp_cv_rupd_sound Γ s T B h'). }
  exact (@mvp_cv_c7_sound cf gc pc pst gcc lk orc Σ wfΣ hlk hup _ (mvp_cv_d6v_sound decls) Γ s T B).
Qed.

End Sound.
End Rup.
