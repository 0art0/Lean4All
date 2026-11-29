(* Distributed under the terms of the MIT license. *)
(** * Nested lifted arguments: [conv_up_Ind] under an inductive

    The inferred type and the expected type are the same inductive whose
    arguments are themselves inductives at different instances, the
    inferred one carrying lifted arguments.  For a template inductive like
    [BasicAst.def], [mfixpoint Sort.t term] unfolds to
    [list (def@{w'} (tUp _ _ Sort.t) term)] while a field may expect
    [list (def@{w} Sort.t term)].  [mvp_cv_upn] first rewrites each
    argument [a] of the inferred type to a middle argument [tUp sb sa b]
    over the expected argument [b] ([mvp_upn_mid]), each step by
    [mvp_ycv] or by [conv_up_Ind] read right to left ([mvp_upn_arg]),
    under [conv_Ind]; the outer step is then [mvp_cv_d2s] (in practice
    [mvp_cv_upind_r], i.e. [type_Lower], or [mvp_cv_upind]).
    [mvp_cv_upnd] also tries after one [mvp_dbn] unfolding of the inferred
    type.  Soundness: [mvp_cv_upnd_sound], in the form [mvp_cv_sound]. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWfUniverses PCUICCtxInst.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaAdmissible PCUICGlobalEnv.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpConvD.

Section UpN.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

Definition mvp_upn_mid (Γ : context) (a a' : term) : term :=
  match a' with
  | tUp sb _ b =>
    if a == b then a else
    match mvp_infer_app lk oki Γ a with Some (tSort sa) => tUp sb sa b | _ => a end
  | tInd _ _ _ =>
    if a == a' then a else
    match mvp_infer_app lk oki Γ a', mvp_infer_app lk oki Γ a with
    | Some (tSort sb), Some (tSort sa) => tUp sb sa a'
    | _, _ => a end
  | _ => a
  end.

Definition mvp_upn_arg (Γ : context) (ty a a2 : term) : bool :=
  match a, a2 with
  | tInd j w' cs', tUp sb sa (tInd j' w cs) =>
    (j == j') && (ty == tSort sa) &&
    match lk j.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) j.(inductive_ind), mdecl.(ind_variance) with
      | Some idecl, Some v =>
        (sb == subst_instance_sort w idecl.(ind_sort)) && (sa == subst_instance_sort w' idecl.(ind_sort)) &&
        ind_movable j mdecl idecl && mvp_varb v w w' && forallb2 mvp_up_shapeb cs cs' &&
        mvp_upb sb sa &&
        mvp_check_app lk oki Γ (tInd j w cs) (tSort sb) && mvp_check_app lk oki Γ a (tSort sa)
      | _, _ => false
      end
    | _ => false
    end
  | _, _ => false
  end.

Definition mvp_upn_cvt (a : term) (Γ : context) (ty a2 : term) : bool :=
  if mvp_ycv lk oki a Γ ty a2 then true else mvp_upn_arg Γ ty a a2.

Definition mvp_cv_upn (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match T, B with
  | tInd i u args, tInd _ _ args' =>
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind) with
      | Some idecl =>
        let margs := map2 (mvp_upn_mid Γ) args args' in
        if oki mdecl.(ind_universes) u &&
           mvp_xconv_args (mvp_check_app lk oki Γ) (fun a ty a2 => mvp_upn_cvt a Γ ty a2)
             args margs (List.rev (ind_telescope mdecl idecl u)) &&
           mvp_check_app lk oki Γ (tInd i u margs) (tSort (subst_instance_sort u idecl.(ind_sort)))
        then mvp_cv_d2s lk oki Γ s (tInd i u margs) B else false
      | None => false
      end
    | _ => false
    end
  | _, _ => false
  end.

Definition mvp_cv_upnd (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_upn Γ s T B then true else
  match mvp_dbn lk oki Γ T with
  | Some (T1, tSort _) => mvp_cv_upn Γ s T1 B
  | _ => false
  end.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

(** One argument: [conv_up_Ind] read from right to left. *)
Lemma mvp_upn_arg_sound Γ ty a a2 : mvp_upn_arg Γ ty a a2 -> wf_local Σ Γ ->
  wf_universes Σ a -> wf_universes Σ a2 -> convSpec0 typing Σ Γ a a2 ty.
Proof.
  rewrite /mvp_upn_arg.
  destruct a as [| | | | | | | | | |j w' cs'| | | | | | | |]; try discriminate.
  destruct a2 as [| | | |sb sa A| | | | | | | | | | | | | |]; try discriminate.
  destruct A as [| | | | | | | | | |j' w cs| | | | | | | |]; try discriminate.
  move=> /andP [/andP [ej ety] h] hw hua hua2. apply eqb_eq in ej. apply eqb_eq in ety. subst j' ty.
  destruct (lk (inductive_mind j)) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind j)) as [idecl|] eqn:hbd; [|discriminate].
  destruct (ind_variance mdecl) as [v|] eqn:ev; [|discriminate].
  move/andP: h => [/andP [/andP [/andP [/andP [/andP [/andP [esb esa] hmov] hv] hsh] hup1] hc] hc'].
  apply eqb_eq in esb. apply eqb_eq in esa. subst sb sa.
  have decl : declared_inductive Σ j mdecl idecl.
  { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind j); rewrite /lookup_env in e; rewrite -e; exact hl|exact hbd]. }
  cbn in hua2. move/andP: hua2 => [_ huA].
  have tA := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc hw huA.
  have ta := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc' hw hua.
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as [m1 [i1 [_ [hd1 [hc1 hinst1]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd1) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  destruct (PCUICAlphaAdmissible.inversion_tInd ta) as [m2 [i2 [_ [hd2 [hc2 hinst2]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd2) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  pose proof (typing_wf_sort wfΣ ta) as hws.
  pose proof (mvp_up_sound_ext Σ hup _ _ hup1) as hle.
  apply conv_Sym.
  refine (conv_up_Ind typing Σ Γ j w w' cs cs' mdecl idecl v _ hw decl ev hmov hc1 hc2
    (mvp_varb_sound Σ v w w' hv) hinst1 hinst2 (mvp_up_shapeb_sound cs cs' hsh) hws hle _).
  reflexivity.
Qed.

Lemma mvp_upn_cvt_sound a : forall Γ Ty B, mvp_upn_cvt a Γ Ty B -> wf_local Σ Γ ->
  wf_universes Σ a -> wf_universes Σ B -> (a = B) + convSpec0 typing Σ Γ a B Ty.
Proof.
  intros Γ Ty B. rewrite /mvp_upn_cvt.
  destruct (mvp_ycv lk oki a Γ Ty B) eqn:hy.
  - intros _ hw hu hb. exact (mvp_ycv_sound lk oki Σ wfΣ hlk hoki a Γ Ty B hy hw hu hb).
  - intros h hw hu hb. right. exact (mvp_upn_arg_sound Γ Ty a B h hw hu hb).
Qed.

Lemma mvp_upn_cvt_all args : All (fun a => forall Γ Ty B, mvp_upn_cvt a Γ Ty B -> wf_local Σ Γ ->
  wf_universes Σ a -> wf_universes Σ B -> (a = B) + convSpec0 typing Σ Γ a B Ty) args.
Proof. induction args as [|a args IH]; constructor; [exact (mvp_upn_cvt_sound a)|exact IH]. Qed.

Lemma mvp_upn_mid_wf Γ a a' : wf_local Σ Γ -> wf_universes Σ a -> wf_universes Σ a' ->
  wf_universes Σ (mvp_upn_mid Γ a a').
Proof.
  intros hw hu hu'. rewrite /mvp_upn_mid.
  destruct a' as [| | | |sb s0 b| | | | | |j w cs| | | | | | | |]; try exact hu.
  - destruct (a == b); [exact hu|].
    destruct (mvp_infer_app lk oki Γ a) as [[| | |sa| | | | | | | | | | | | | | |]|] eqn:hi; try exact hu.
    have ta := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) a Γ _ hi hw hu.
    pose proof (typing_wf_sort wfΣ ta) as hws.
    cbn in hu' |- *. move/andP: hu' => [/andP [hsb _] hb].
    apply/andP; split; [apply/andP; split; [exact hsb|now apply/wf_sort_reflect]|exact hb].
  - destruct (a == _); [exact hu|].
    destruct (mvp_infer_app lk oki Γ (tInd j w cs)) as [[| | |sb| | | | | | | | | | | | | | |]|] eqn:hi'; try exact hu.
    destruct (mvp_infer_app lk oki Γ a) as [[| | |sa| | | | | | | | | | | | | | |]|] eqn:hi; try exact hu.
    have ta := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) a Γ _ hi hw hu.
    have tb := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) _ Γ _ hi' hw hu'.
    pose proof (typing_wf_sort wfΣ ta) as hwa.
    pose proof (typing_wf_sort wfΣ tb) as hwb.
    apply/andP; split; [apply/andP; split; now apply/wf_sort_reflect|exact hu'].
Qed.

Lemma mvp_upn_margs_wf Γ args : forall args', wf_local Σ Γ -> forallb (wf_universes Σ) args ->
  forallb (wf_universes Σ) args' -> forallb (wf_universes Σ) (map2 (mvp_upn_mid Γ) args args').
Proof.
  induction args as [|a args IH]; intros [|a' args'] hw; cbn; try reflexivity.
  move=> /andP [h hs] /andP [h' hs']. apply/andP; split.
  - exact (mvp_upn_mid_wf Γ a a' hw h h').
  - exact (IH _ hw hs hs').
Qed.

Lemma mvp_cv_upn_sound : mvp_cv_sound Σ mvp_cv_upn.
Proof.
  intros Γ s T B. rewrite /mvp_cv_upn.
  move=> h hw t t0 tB.
  destruct T as [| | | | | | | | | |i u args| | | | | | | |]; try discriminate.
  destruct B as [| | | | | | | | | |i' u' args'| | | | | | | |]; try discriminate.
  destruct (lk (inductive_mind i)) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind i)) as [idecl|] eqn:hbd; [|discriminate].
  cbv zeta in h.
  move: h. case: ifP => hc; [|discriminate]. move=> h.
  move/andP: hc => [/andP [ho hargs] hcm].
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ tB)) as [hub _].
  cbn in hu0, hub. move/andP: hu0 => [hui hua]. move/andP: hub => [_ hua'].
  have huam := mvp_upn_margs_wf Γ args args' hw hua hua'.
  have hum : wf_universes Σ (tInd i u (map2 (mvp_upn_mid Γ) args args')).
  { cbn. rewrite hui. exact huam. }
  have decl : declared_inductive Σ i mdecl idecl.
  { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind i); rewrite /lookup_env in e; rewrite -e; exact hl|exact hbd]. }
  have hcu := hoki _ _ ho hui.
  have tm := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hcm hw hum.
  have cI : convSpec0 typing Σ Γ (tInd i u args) (tInd i u (map2 (mvp_upn_mid Γ) args args'))
      (tSort (subst_instance_sort u (ind_sort idecl))).
  { refine (conv_Ind typing Σ Γ i u u args _ mdecl idecl hw decl hcu hcu _ _).
    - reflexivity.
    - exact (mvp_gconv_args_sound lk oki Σ hlk hoki mvp_upn_cvt Γ hw args (mvp_upn_cvt_all args) _ _ hargs hua huam). }
  have t1 := type_Conv _ _ _ _ _ _ t0 tm cI.
  exact (mvp_cv_d2s_sound lk oki Σ wfΣ hlk hoki Γ s _ _ h hw t t1 tB).
Qed.

Lemma mvp_cv_upnd_sound : mvp_cv_sound Σ mvp_cv_upnd.
Proof.
  intros Γ s T B. rewrite /mvp_cv_upnd.
  destruct (mvp_cv_upn Γ s T B) eqn:h0.
  { intros _. exact (mvp_cv_upn_sound Γ s T B h0). }
  destruct (mvp_dbn lk oki Γ T) as [[T1 Ty1]|] eqn:hd; [|discriminate].
  destruct Ty1 as [| | |s0| | | | | | | | | | | | | | |]; try discriminate.
  intros h hw t t0 tB.
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
  destruct (mvp_dbn_sound lk oki Σ wfΣ hlk hoki T Γ _ _ hd hw hu0) as [c1 t1].
  exact (mvp_cv_upn_sound Γ s T1 B h hw t (type_Conv _ _ _ _ _ _ t0 t1 c1) tB).
Qed.

End Sound.
End UpN.
