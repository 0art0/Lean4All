(** * Run 110: template re-instantiation in the comparison

    A template inductive of Rocq ([option], [list], [prod], ...) is quoted
    as a [Polymorphic_ctx] cumulative block over its template levels, with
    [ind_variance = Some v] where every template level that occurs only as
    the sort of a parameter is [Variance.Irrelevant] (quoter.ml,
    [template_variance]); each occurrence carries an explicit instance.  Two
    occurrences [tInd i u args : tSort ind_sort@[u]] and
    [tInd i u' args' : tSort ind_sort@[u']] of the same inductive at
    different instances live in different sorts, so no conversion relates
    them ([conv_Ind] compares instances pointwise, [conv_up_Ind] needs
    [ind_sort@[u] <= ind_sort@[u']]).  Real Rocq accepts the coercion
    because the type is template: both are instances of the type at the
    level of the parameters.

    The step below goes through the MIDDLE type [M := tInd i w m] at the
    parameters' own level: [m] strips one lift from each argument and [w]
    reads, at each template level [j], the source universe of a lifted
    argument whose parameter is declared at [tSort (Type@{lvar j})].  Then

      t : T  ~>  t : tUp ind_sort@[w] ind_sort@[u] M      (conv_up_Ind, conv_Sym, type_Conv)
             ~>  t : M                                    (type_Lower)
             ~>  t : tUp ind_sort@[w] ind_sort@[u'] M     (type_Raise)
             ~>  t : B                                    (conv_up_Ind, type_Conv)

    Only [ind_sort@[w] <= ind_sort@[u]] and [ind_sort@[w] <= ind_sort@[u']]
    are asked, never [ind_sort@[u] <= ind_sort@[u']]; each is answered by
    the oracle or ([mvp_upw]) through a lift pair [(C, D)] of the arguments
    with the left side syntactically included in [C] and [D] syntactically
    included in the right side (on the real block: {0,a} <= {b} gives
    {0,a} <= {0,b}).  No new
    typing rule and no new hypothesis: soundness uses [mvp_up_sound] only.
    [mvp_cv_d5 := mvp_cv_d4 || mvp_cv_tmpl] (and the lowered variant).  Not
    wired into the gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICGlobalEnv.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpConvD NestedMvpConvZ.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvZ.NestedMvpConvZT.

(** ** The middle instance and arguments (untrusted: everything is checked) *)
Definition mvp_tsrc (a : term) : option Universe.t :=
  match a with tUp (sType U) _ _ => Some U | _ => None end.

Fixpoint mvp_tpick (j : nat) (args : list term) (ps : list context_decl) : option Universe.t :=
  match args, ps with
  | a :: args, p :: ps =>
    if p.(decl_type) == tSort (sType (Universe.make (Level.lvar j, 0))) then
      match mvp_tsrc a with Some U => Some U | None => mvp_tpick j args ps end
    else mvp_tpick j args ps
  | _, _ => None
  end.

Fixpoint mvp_tinst (ps : list context_decl) (args args' : list term) (j : nat) (u : Instance.t) : Instance.t :=
  match u with
  | [] => []
  | uj :: u =>
    match mvp_tpick j args ps with
    | Some U => U
    | None => match mvp_tpick j args' ps with Some U => U | None => uj end
    end :: mvp_tinst ps args args' (S j) u
  end.

Definition mvp_tstrip (a : term) : term := match a with tUp _ _ b => b | _ => a end.

(** Syntactic inclusion of the level expressions of two [Type] sorts. *)
Definition mvp_ssub (C B : sort) : bool :=
  match C, B with sType c, sType b => LevelExprSet.subset c b | _, _ => false end.

(** The lift pairs carried by the arguments. *)
Definition mvp_tups (args : list term) : list (sort * sort) :=
  flat_map (fun a => match a with tUp s s' _ => [(s, s')] | _ => [] end) args.

Section TConv.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

(** A lift query, answered by the oracle, or through a lift pair [(C, D)] of the
    arguments with [A] syntactically below [C] and [D] syntactically below [B]. *)
Definition mvp_upw (cs : list (sort * sort)) (A B : sort) : bool :=
  mvp_upb A B || existsb (fun p => mvp_ssub A p.1 && mvp_upb p.1 p.2 && mvp_ssub p.2 B) cs.

Definition mvp_cv_tmpl (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match T, B with
  | tInd i u args, tInd i' u' args' =>
    (i == i') &&
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance) with
      | Some idecl, Some v =>
        let w := mvp_tinst (List.rev mdecl.(ind_params)) args args' 0 u in
        let m := map mvp_tstrip args in
        let sw := subst_instance_sort w idecl.(ind_sort) in
        let su := subst_instance_sort u idecl.(ind_sort) in
        let su' := subst_instance_sort u' idecl.(ind_sort) in
        let cs := mvp_tups args ++ mvp_tups args' in
        ind_movable i mdecl idecl && mvp_varb v w u && mvp_varb v w u' &&
        forallb2 mvp_up_shapeb m args && forallb2 mvp_up_shapeb m args' &&
        mvp_upw cs sw su && mvp_upw cs sw su' &&
        mvp_check_app lk oki Γ (tInd i w m) (tSort sw) &&
        mvp_check_app lk oki Γ T (tSort su) && mvp_check_app lk oki Γ B (tSort su')
      | _, _ => false
      end
    | _ => false
    end
  | _, _ => false
  end.

Definition mvp_cv_d5 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_d4 lk oki decls Γ s T B then true else
  if mvp_cv_tmpl Γ s T B then true else
  if mvp_isup T then
    (if isSome (mvp_infer_app lk oki Γ T) then mvp_cv_tmpl Γ s (mvp_up_strip T) B else false)
  else false.

Lemma mvp_cv_d5_of_d4 decls Γ s T B : mvp_cv_d4 lk oki decls Γ s T B -> mvp_cv_d5 decls Γ s T B.
Proof. rw /mvp_cv_d5 => ->. reflexivity. Qed.
End TConv.

(** ** Soundness *)
Section TSound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_tsrc_wf a U : mvp_tsrc a = Some U -> wf_universes Σ a -> wf_universeb Σ U.
Proof.
  destruct a; cbn; try discriminate. destruct s; try discriminate. intros [= <-] h.
  cbn in h. by move/andP: h => [/andP [h _] _].
Qed.

Lemma mvp_tpick_wf j args : forall ps U, mvp_tpick j args ps = Some U -> forallb (wf_universes Σ) args -> wf_universeb Σ U.
Proof.
  induction args as [|a args IH]; intros [|p ps] U; cbn; try discriminate.
  move=> h /andP [ha hs]. destruct (_ == _).
  - destruct (mvp_tsrc a) eqn:e.
    + injection h as <-. exact (mvp_tsrc_wf a _ e ha).
    + exact (IH _ _ h hs).
  - exact (IH _ _ h hs).
Qed.

Lemma mvp_tinst_wf ps args args' : forallb (wf_universes Σ) args -> forallb (wf_universes Σ) args' ->
  forall u j, forallb (wf_universeb Σ) u -> forallb (wf_universeb Σ) (mvp_tinst ps args args' j u).
Proof.
  intros ha ha'. induction u as [|uj u IH]; intros j; cbn; [reflexivity|].
  move=> /andP [hj hs]. apply/andP; split; [|exact (IH _ hs)].
  destruct (mvp_tpick j args ps) eqn:e1; [exact (mvp_tpick_wf _ _ _ _ e1 ha)|].
  destruct (mvp_tpick j args' ps) eqn:e2; [exact (mvp_tpick_wf _ _ _ _ e2 ha')|exact hj].
Qed.

Lemma mvp_tstrip_wf args : forallb (wf_universes Σ) args -> forallb (wf_universes Σ) (map mvp_tstrip args).
Proof.
  induction args as [|a args IH]; cbn; [reflexivity|].
  move=> /andP [h hs]. apply/andP; split; [|exact (IH hs)].
  destruct a; try exact h. cbn in h. by move/andP: h => [_ h].
Qed.

Lemma mvp_ssub_sound φ C B : mvp_ssub C B -> leq_sort φ C B.
Proof.
  destruct C as [| |c], B as [| |b]; try discriminate. cbn.
  move=> /LevelExprSet.subset_spec hs v _.
  apply val_ge_caract. intros e he. apply val_In_le. now apply hs.
Qed.

Lemma mvp_upw_sound φ (hu : mvp_up_sound φ) cs A B : mvp_upw cs A B -> leq_sort φ A B.
Proof.
  rw /mvp_upw. move/orP => [h|/existsb_exists [[C D] [_ /andP [/andP [h1 h2] h3]]]].
  - exact (hu _ _ h).
  - cbn in h1, h2, h3.
    transitivity C; [exact (mvp_ssub_sound φ _ _ h1)|].
    transitivity D; [exact (hu _ _ h2)|exact (mvp_ssub_sound φ _ _ h3)].
Qed.

Lemma mvp_cv_tmpl_sound : mvp_cv_sound Σ (mvp_cv_tmpl lk oki).
Proof.
  intros Γ s T B. rw /mvp_cv_tmpl.
  destruct T as [| | | | | | | | | |i u args| | | | | | | | | ]; try discriminate.
  destruct B as [| | | | | | | | | |i' u' args'| | | | | | | | | ]; try discriminate.
  move/andP => [ei h]. apply eqb_eq in ei. subst i'.
  destruct (lk (inductive_mind i)) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind i)) as [idecl|] eqn:hbd; [|discriminate].
  destruct (ind_variance mdecl) as [v|] eqn:ev; [|discriminate].
  set w := mvp_tinst _ args args' 0 u in h. set m := map mvp_tstrip args in h.
  move: h => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hmov hv1] hv2] hs1] hs2] hle1] hle2] hcM] hcT] hcB].
  intros hw t tT tB.
  have decl : declared_inductive Σ i mdecl idecl.
  { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind i); rw /lookup_env in e; rw -e; exact hl|exact hbd]. }
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ tT))) as huT.
  pose proof (proj1 (andb_prop _ _ (typing_wf_universes wfΣ tB))) as huB.
  have hwM : wf_universes Σ (tInd i w m).
  { cbn in huT, huB |- *. move/andP: huT => [hu ha]. move/andP: huB => [hu' ha'].
    rw (mvp_tinst_wf _ _ _ ha ha' u 0 hu) (mvp_tstrip_wf _ ha). reflexivity. }
  have tM := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hcM hw hwM.
  have tTT := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hcT hw huT.
  have tBB := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hcB hw huB.
  destruct (PCUICAlphaAdmissible.inversion_tInd tM) as [m0 [i0 [_ [hd0 [hc0 hinst0]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd0) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  destruct (PCUICAlphaAdmissible.inversion_tInd tTT) as [m1 [i1 [_ [hd1 [hc1 hinst1]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd1) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  destruct (PCUICAlphaAdmissible.inversion_tInd tBB) as [m2 [i2 [_ [hd2 [hc2 hinst2]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd2) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  pose proof (typing_wf_sort wfΣ tTT) as hwsu.
  pose proof (typing_wf_sort wfΣ tBB) as hwsu'.
  pose proof (mvp_upw_sound _ (mvp_up_sound_ext Σ hup) _ _ _ hle1) as l1.
  pose proof (mvp_upw_sound _ (mvp_up_sound_ext Σ hup) _ _ _ hle2) as l2.
  have c1 := conv_up_Ind typing Σ Γ i w u m args mdecl idecl v _ hw decl ev hmov hc0 hc1
    (mvp_varb_sound Σ v w u hv1) hinst0 hinst1 (mvp_up_shapeb_sound m args hs1) hwsu l1 ltac:(reflexivity).
  have tUpM := type_Up _ _ _ _ _ tM hwsu l1.
  have t1 := type_Conv _ _ _ _ _ _ tT tUpM (conv_Sym _ _ _ _ _ _ c1).
  have t2 := type_Lower _ _ _ _ _ _ t1 tM hwsu l1.
  have t3 := type_Raise _ _ _ _ _ _ t2 tM hwsu' l2.
  have c2 := conv_up_Ind typing Σ Γ i w u' m args' mdecl idecl v _ hw decl ev hmov hc0 hc2
    (mvp_varb_sound Σ v w u' hv2) hinst0 hinst2 (mvp_up_shapeb_sound m args' hs2) hwsu' l2 ltac:(reflexivity).
  exact (type_Conv _ _ _ _ _ _ t3 tBB c2).
Qed.

Theorem mvp_cv_d5_sound decls : mvp_cv_sound Σ (mvp_cv_d5 lk oki decls).
Proof.
  intros Γ s T B. rw /mvp_cv_d5.
  destruct (mvp_cv_d4 lk oki decls Γ s T B) eqn:h1; [intros _; exact (mvp_cv_d4_sound lk oki Σ wfΣ hlk hoki (hup := hup) decls Γ s T B h1)|].
  destruct (mvp_cv_tmpl lk oki Γ s T B) eqn:h2; [intros _; exact (mvp_cv_tmpl_sound Γ s T B h2)|].
  destruct (mvp_isup T); [|discriminate].
  destruct (mvp_infer_app lk oki Γ T) as [S|] eqn:hT; [|discriminate]. cbn [isSome].
  intros h hw t t0 tB.
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
  have tT : Σ ;;; Γ |- T : S := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hT hw hu0.
  exact (mvp_cv_tmpl_sound Γ s _ B h hw t (mvp_up_lower Σ Γ t T _ tT t0) tB).
Qed.
End TSound.
