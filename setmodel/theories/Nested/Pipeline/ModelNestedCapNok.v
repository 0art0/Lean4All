From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import FreshNameInvariance.
From MetaRocq.PCUIC Require Import PCUICInduction.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import ModelNestedBetaInst.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpShareIx NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedTauNewIndG ModelNestedNewInd ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpBornBeta2 ModelNestedBornBlock NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.

(** * Run 173: the capture comparison of the born key oracle (route (i))

    [born_capnok xo ue rest bok t t'] certifies [interp t ≡ interp t'] for
    a computed capture type [t] whose head is a transparent constant of
    [rest] (δ, e.g. [mfixpoint]) applied to arguments (β, through the
    membership oracle [xo [] t]), up to lifts ([mvp_unup], deep erasure of
    [tUp]/[tUpA]) and up to the universe instance of an inductive head:
    both inclusions are checked by [born_icmpw true born_aeqb]
    ([ModelNestedBetaInst.v]), which compares instances through the
    variance of the inductive (irrelevant positions, or certified level
    equalities [mvp_upb] both ways) and compares arguments up to
    certified-equal instances ([born_aeqb]).  Universe facts come only from
    the certified oracle [mvp_upb] ([mvp_up_sound]).  The δ step is a
    hypothesis of the generic soundness lemma [born_capnok_sound]
    (discharged from [rm_body] in [ModelNestedBornOrc.v]).

    No axiom, no admitted statement. *)
Set Default Goal Selector "!".

(** Deep erasure of lifts (draft of run 172): through products, λs,
    let-ins, applications and inductive arguments. *)
Fixpoint mvp_unup (t : term) : term :=
  match t with
  | tUp _ _ A => mvp_unup A
  | tUpA _ _ f => mvp_unup f
  | tProd na sA sB A B => tProd na sA sB (mvp_unup A) (mvp_unup B)
  | tLambda na sA sB A B b => tLambda na sA sB (mvp_unup A) (mvp_unup B) (mvp_unup b)
  | tLetIn na sB b B u T => tLetIn na sB (mvp_unup b) (mvp_unup B) (mvp_unup u) (mvp_unup T)
  | tApp na sA sB A B u v => tApp na sA sB (mvp_unup A) (mvp_unup B) (mvp_unup u) (mvp_unup v)
  | tInd ind ui args => tInd ind ui (map mvp_unup args)
  | _ => t
  end.

(** Certified equality of two instances: every position compared both ways
    by [mvp_upb] ([born_irrb] at an all-invariant variance). *)
Definition born_ueqb {orc : mvp_orc} (u u' : Instance.t) : bool :=
  born_irrb (map (fun _ => Variance.Invariant) u) u u'.

(** Equality of two arguments, up to the certified-equal instances of the
    inductives of [rest] (run 174, NEW-C: deep, through inductive
    arguments, products and applications with equal annotations; run 173
    compared the arguments of the inductive head with [==]). *)
Fixpoint born_teqb {orc : mvp_orc} (rest : global_declarations) (t t' : term) {struct t} : bool :=
  if t == t' then true else
  match t, t' with
  | tInd i u a, tInd i' u' a' =>
    (i == i') && isSome (lookup_global rest i.(inductive_mind)) && closedu_instance 0 u &&
    closedu_instance 0 u' && born_ueqb u u' && forallb2 (born_teqb rest) a a'
  | tProd na sA sB A B, tProd na' sA' sB' A' B' =>
    (na == na') && (sA == sA') && (sB == sB') && born_teqb rest A A' && born_teqb rest B B'
  | tApp na sA sB A B f x, tApp na' sA' sB' A' B' f' x' =>
    (na == na') && (sA == sA') && (sB == sB') && born_teqb rest A A' && born_teqb rest B B' &&
    born_teqb rest f f' && born_teqb rest x x'
  | _, _ => false
  end.

Definition born_aeqb {orc : mvp_orc} (rest : global_declarations) (l l' : list term) : bool :=
  forallb2 (born_teqb rest) l l'.

(** The capture comparison. *)
Definition born_capnok {orc : mvp_orc} (xo : list term -> term -> term -> term -> bool) (ue : option LevelSet.t)
  (rest : global_declarations) (bok : term -> bool) (t t' : term) : bool :=
  match mvp_head t with
  | tConst c u =>
    match lookup_global rest c with
    | Some (ConstantDecl cb) =>
      match cb.(cst_body) with
      | Some bd =>
        if bok (subst_instance u bd) then
        match mvp_lam_body #|mvp_args t| (subst_instance u bd) with
        | Some b =>
          if beta_argsg (beta_argc (mvp_wfu 0) (xo [] t) []) (subst_instance u bd) (mvp_args t) then
            born_icmpw true (born_aeqb rest) (xo [] t) ue rest (mvp_unup (subst (mvp_args_subst (mvp_args t)) 0 b)) (mvp_unup t') &&
            born_icmpw true (born_aeqb rest) (xo [] t) ue rest (mvp_unup t') (mvp_unup (subst (mvp_args_subst (mvp_args t)) 0 b))
          else false
        | None => false
        end
        else false
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

(** Run 174: the copy comparison of step 2 of R171: the capture comparison
    from either side (δ of the computed type or of the expected one), or
    no δ: deep up-strip and certified-equal instances only (NEW-C). *)
Definition born_capnok_or {orc : mvp_orc} (xo : list term -> term -> term -> term -> bool) (ue : option LevelSet.t)
  (rest : global_declarations) (bok : term -> bool) (t t' : term) : bool :=
  if born_capnok xo ue rest bok t t' then true else
  if born_capnok xo ue rest bok t' t then true else
  born_teqb rest (mvp_unup t) (mvp_unup t').

Module ModelNestedCapNok (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornKbxTau.ModelNestedBornKbxTau Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.TauCorr FX.BX.BF.KE.KM.E.TauSource FX.BX.BF.KE.KM.E.BornTau FX.BX.BF.KE.KM.E.BornHcorr FX.BX.BF.KE.KM.E.BornNp.
Import FX.BX.BF.KE.KM.E.TauGenvNp FX.BX.BF.KE.KM.E.TauCorrNp FX.BX.BF.KE.KM.E.BornCorrR FX.BX.BF.KE.KM.E.BornBlock.

(** The conversion oracle of the born key check, extended by the capture
    comparison when [c = true] ([c = false]: the old [mvp_nokdb]). *)
Definition born_nosw {orc : mvp_orc} {hxf : mvp_hxf} (FT : mvp_ftab) (rest : global_declarations) (tg : kername)
  (md : mutual_inductive_body) (c : bool) (ue : option LevelSet.t) (D : list term) (t t' : term) : bool :=
  if c then mvp_nokdb (ft := FT) rest tg md D t t' ||
    born_capnok_or (born_xos true ue rest) ue rest (tau_free tg 0) t t'
  else mvp_nokdb (ft := FT) rest tg md D t t'.

Lemma interp_unup_box g v t : Box (forall γ, interp g v γ (mvp_unup t) ≡ interp g v γ t).
Proof.
  induction t using term_forall_list_ind; constructor; intros γ; cbn; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact (IHt1 γ)|intros a _; apply IHt2].
    + apply setPi_ext; [exact (IHt1 γ)|intros a _; apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (IHt1 γ)|intros a _; apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _) _). apply interp_ext. intros [|j0]; [exact (IHt1 γ)|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h γ).
  - destruct IHt as [IHt]. exact (IHt γ).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ).
Qed.

Lemma interp_unup g v γ t : interp g v γ (mvp_unup t) ≡ interp g v γ t.
Proof. destruct (interp_unup_box g v t) as [h]. apply h. Qed.

(** [born_ueqb] gives agreeing instances (for closed instances). *)
Lemma born_ueqb_agree {orc : mvp_orc} ϕ v (valid : satisfies v ϕ) (hs : mvp_up_sound ϕ) u u' :
  closedu_instance 0 u -> closedu_instance 0 u' -> born_ueqb u u' = true ->
  inst_agree u u' (subst_instance_valuation [] v) (subst_instance_valuation [] v).
Proof.
  intros hu hu' h.
  destruct (born_irrb_agree ϕ v valid hs _ u u' h) as [_ hp].
  split; [reflexivity|]. intros i.
  have e : valuation_poly (subst_instance_valuation u v) i = valuation_poly (subst_instance_valuation u' v) i.
  { apply hp. rw /irrelevant_positions nth_error_map. by destruct (nth_error u i). }
  cbn in e.
  exact (eq_trans (proj2 (inst_agree_closed u v hu) i) (eq_trans e (eq_sym (proj2 (inst_agree_closed u' v hu') i)))).
Qed.

Lemma map_eqS_forallb2 {A} (f : A -> ZFSet) (R : A -> A -> bool) l l' :
  All (fun a => Box (forall a', R a a' = true -> f a ≡ f a')) l -> forallb2 R l l' = true -> map f l ≡ map f l'.
Proof.
  induction 1 as [|a l [h] _ IH] in l' |- *; destruct l' as [|a' l']; cbn [forallb2]; try discriminate.
  - intros _. reflexivity.
  - intros hh. apply andb_prop in hh. destruct hh as [ha hl]. cbn [map]. exact (fequal2 (fun x y => x :: y) (h a' ha) (IH l' hl)).
Qed.

(** Run 174: soundness of the deep comparison, for every environment
    [γ]. *)
Lemma born_teqb_sound {cf : checker_flags} {orc : mvp_orc} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ))) rest
  g' (hgi : forall Ii u w l, isSome (lookup_global rest Ii.(inductive_mind)) -> g'.(g_ind) Ii u w l ≡ g.(g_ind) Ii u w l)
  t t' γ :
  born_teqb rest t t' = true ->
  interp g' (subst_instance_valuation [] v) γ t ≡ interp g' (subst_instance_valuation [] v) γ t'.
Proof.
  have hg : genv_ok g := rm_ok _ _ m.
  have hs := mvp_up_sound_ext (Σt, φ) hup.
  destruct hg as [_ [hind _]].
  set w := subst_instance_valuation [] v.
  enough (H : Box (forall t' γ, born_teqb rest t t' = true -> interp g' w γ t ≡ interp g' w γ t')).
  { destruct H as [H]. apply H. }
  clear γ t'.
  induction t using term_forall_list_ind; constructor; intros t' γ h; cbn [born_teqb] in h;
    (destruct (_ == t') eqn:e; [apply eqb_eq in e; rw e; reflexivity|]); try discriminate h;
    destruct t'; try discriminate h.
  - apply andb_prop in h as [h h2]. apply andb_prop in h as [h h1]. apply andb_prop in h as [h hB].
    apply andb_prop in h as [hn hA].
    apply eqb_eq in hn, hA, hB. subst. cbn [interp].
    destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact (IHt1 _ γ h1)|intros a _; exact (IHt2 _ _ h2)].
    + apply setPi_ext; [exact (IHt1 _ γ h1)|intros a _; exact (IHt2 _ _ h2)].
  - apply andb_prop in h as [h h4]. apply andb_prop in h as [h h3]. apply andb_prop in h as [h h2].
    apply andb_prop in h as [h h1]. apply andb_prop in h as [h hB]. apply andb_prop in h as [hn hA].
    apply eqb_eq in hn, hA, hB. subst. cbn [interp].
    destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 _ γ h3) (IHt4 _ γ h4)).
  - apply andb_prop in h as [h ha]. apply andb_prop in h as [h hq]. apply andb_prop in h as [h hu'].
    apply andb_prop in h as [h hu]. apply andb_prop in h as [hi hl].
    apply eqb_eq in hi. subst. cbn [interp].
    refine (trans (fequal _ (map_eqS_forallb2 (interp g' w γ) _ _ _ _ ha)) _).
    { eapply All_impl; [exact X|]. intros a [h]. constructor. intros a' h'. exact (h a' γ h'). }
    refine (trans (hgi _ _ _ _ hl) _). refine (trans _ (sym (hgi _ _ _ _ hl))).
    exact (hind _ _ _ _ _ _ (born_ueqb_agree _ v valid hs _ _ hu hu' hq)).
Qed.

Lemma born_aeqb_sound {cf : checker_flags} {orc : mvp_orc} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ))) rest
  g' (hgi : forall Ii u w l, isSome (lookup_global rest Ii.(inductive_mind)) -> g'.(g_ind) Ii u w l ≡ g.(g_ind) Ii u w l)
  γ l l' :
  born_aeqb rest l l' = true ->
  map (interp g' (subst_instance_valuation [] v) γ) l ≡ map (interp g' (subst_instance_valuation [] v) γ) l'.
Proof.
  intros h. apply (map_eqS_forallb2 _ (born_teqb rest) l l'); [|exact h].
  apply All_Forall.forall_nth_error_All. intros n a _. constructor. intros a' h'.
  exact (born_teqb_sound Σt hup g m φ v valid rest g' hgi a a' γ h').
Qed.

(** Soundness of the capture comparison, for any [g'] agreeing with a
    model [g] on the inductives of [rest], given the δ step for the
    constants of [rest] accepted by [bok]. *)
Lemma born_capnok_sound {cf : checker_flags} {orc : mvp_orc} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  ue (hue : mvp_ue_ok ue (global_levels Σt.(universes))) rest
  (hrest : forall kd, In kd rest -> In kd (declarations Σt))
  g' (hgi : forall Ii u w l, isSome (lookup_global rest Ii.(inductive_mind)) -> g'.(g_ind) Ii u w l ≡ g.(g_ind) Ii u w l)
  bok (hδ : forall c u cb bd γ, lookup_global rest c = Some (ConstantDecl cb) -> cb.(cst_body) = Some bd ->
     bok (subst_instance u bd) = true ->
     g'.(g_const) c u (subst_instance_valuation [] v) ≡ interp g' (subst_instance_valuation [] v) γ (subst_instance u bd))
  γ xo (hxs : forall Y x A, xo [] Y x A = true ->
    interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A)
  t t' :
  born_capnok xo ue rest bok t t' = true ->
  interp g' (subst_instance_valuation [] v) γ t ≡ interp g' (subst_instance_valuation [] v) γ t'.
Proof.
  set w := subst_instance_valuation [] v.
  rw /born_capnok. destruct (mvp_head t) eqn:eh; try discriminate.
  destruct (lookup_global rest k) as [[cb|]|] eqn:hl; try discriminate.
  destruct (cst_body cb) as [bd|] eqn:hb; [|discriminate].
  destruct (bok (subst_instance ui bd)) eqn:hbk; [|discriminate].
  destruct (mvp_lam_body #|mvp_args t| (subst_instance ui bd)) as [b|] eqn:hlb; [|discriminate].
  destruct (beta_argsg _ _ _) eqn:hba; [|discriminate].
  destruct (born_icmpw _ _ _ _ _ (mvp_unup (subst _ 0 b)) (mvp_unup t')) eqn:h1; [|discriminate]. cbn [andb]. intros h2.
  have haeq : forall l l', born_aeqb rest l l' = true -> map (interp g' w γ) l ≡ map (interp g' w γ) l' :=
    fun l l' => born_aeqb_sound Σt hup g m φ v valid rest g' hgi γ l l'.
  have hx : forall a A0, xo [] t a A0 = true -> interp g' w γ a ∈ interp g' w γ A0 := hxs t.
  assert (hh : interp g' w γ (mvp_head t) ≡ interp g' w γ (subst_instance ui bd)).
  { rw eh. exact (hδ k ui cb bd γ hl hb hbk). }
  have e1 := interp_beta_bodyh g' w γ (beta_argc (mvp_wfu 0) (xo [] t) [])
    (beta_argc_n xo [] t) (beta_argc_p xo [] t)
    (beta_argc_m xo g' w junk [] γ t hx ltac:(intros i B e; destruct i; discriminate))
    t _ b hh hlb hba.
  refine (trans e1 _). refine (trans (sym (interp_unup _ _ _ _)) _). refine (trans _ (interp_unup _ _ _ t')).
  apply ZFext; intros X hX.
  - exact (born_icmpw_mem Σt hup g m φ v valid ue hue rest hrest g' hgi γ true _ haeq _ hx _ _ X h1 hX).
  - exact (born_icmpw_mem Σt hup g m φ v valid ue hue rest hrest g' hgi γ true _ haeq _ hx _ _ X h2 hX).
Qed.

Lemma born_capnok_or_sound {cf : checker_flags} {orc : mvp_orc} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  ue (hue : mvp_ue_ok ue (global_levels Σt.(universes))) rest
  (hrest : forall kd, In kd rest -> In kd (declarations Σt))
  g' (hgi : forall Ii u w l, isSome (lookup_global rest Ii.(inductive_mind)) -> g'.(g_ind) Ii u w l ≡ g.(g_ind) Ii u w l)
  bok (hδ : forall c u cb bd γ, lookup_global rest c = Some (ConstantDecl cb) -> cb.(cst_body) = Some bd ->
     bok (subst_instance u bd) = true ->
     g'.(g_const) c u (subst_instance_valuation [] v) ≡ interp g' (subst_instance_valuation [] v) γ (subst_instance u bd))
  γ xo (hxs : forall Y x A, xo [] Y x A = true ->
    interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A)
  t t' :
  born_capnok_or xo ue rest bok t t' = true ->
  interp g' (subst_instance_valuation [] v) γ t ≡ interp g' (subst_instance_valuation [] v) γ t'.
Proof.
  rw /born_capnok_or. destruct (born_capnok xo ue rest bok t t') eqn:h1.
  { intros _. exact (born_capnok_sound Σt hup g m φ v valid ue hue rest hrest g' hgi bok hδ γ xo hxs t t' h1). }
  destruct (born_capnok xo ue rest bok t' t) eqn:h2.
  { intros _. exact (sym (born_capnok_sound Σt hup g m φ v valid ue hue rest hrest g' hgi bok hδ γ xo hxs t' t h2)). }
  intros h3. refine (trans (sym (interp_unup _ _ _ t)) (trans _ (interp_unup _ _ _ t'))).
  exact (born_teqb_sound Σt hup g m φ v valid rest g' hgi _ _ γ h3).
Qed.

End ModelNestedCapNok.
