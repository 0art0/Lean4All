(* Distributed under the terms of the MIT license. *)
(** * Run 190 (T1): the open-argument oracle with a projection case

    [mvp_xoko_g] (NestedMvpXOracle.v) refuses an argument containing a
    projection [tProj]: neither its level test on the argument
    ([mvp_levels_xb]) nor its inference ([mvp_infer_cv]) has a [tProj]
    case.  [mvp_xoko_gp] is the same oracle, reading the argument [x0]
    with the level test [mvp_levels_xpb] ([mvp_levels_xb] with a [tProj]
    case: instance, parameters, sort and scrutinee) and the inference with the projection case of
    run 119 ([mvp_check_cvpi], NestedMvpInferP.v, rule [type_Proj]).  The
    domains and the expected type [A] are read as in [mvp_xoko_g].
    Nothing upstream is edited.

    [mvp_xoko_sp] is the oracle after the strengthening of the domain list
    of run 189 ([mvp_xo_strg]), read through the generic strengthening
    [mvp_xo_strw].  Soundness: [mvp_xoko_p_typed] (the same statement as
    [mvp_xoko_c_typed]) and the inversion [mvp_xo_strw_inv]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpCvLead NestedMvpConvD NestedMvpInferP NestedMvpXOracle.
Set Default Goal Selector "!".

(** The level test of [mvp_levels_xb] with a projection case.  It reads
    no checker flag (the sort [Prop] is refused, as by [mvp_sort_okb]). *)
Fixpoint mvp_levels_xpb (L : LevelSet.t) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => mvp_sort_okb L s
  | tProd _ s1 s2 A B => mvp_sort_okb L s1 && mvp_sort_okb L s2 && mvp_levels_xpb L A && mvp_levels_xpb L B
  | tLambda _ s1 s2 A B b =>
    mvp_sort_okb L s1 && mvp_sort_okb L s2 && mvp_levels_xpb L A && mvp_levels_xpb L B && mvp_levels_xpb L b
  | tApp _ s1 s2 A B f a =>
    mvp_sort_okb L s1 && mvp_sort_okb L s2 && mvp_levels_xpb L A && mvp_levels_xpb L B &&
    mvp_levels_xpb L f && mvp_levels_xpb L a
  | tConst _ u => forallb (mvp_univ_okb L) u
  | tInd _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_xpb L) args
  | tConstruct _ _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_xpb L) args
  | tUp s s' A => mvp_sort_okb L s && mvp_sort_okb L s' && mvp_levels_xpb L A
  | tProj _ u pars sp c =>
    forallb (mvp_univ_okb L) u && forallb (mvp_levels_xpb L) pars && mvp_sort_okb L sp && mvp_levels_xpb L c
  | _ => false
  end.

Lemma mvp_levels_xpb_wf {cf : checker_flags} (Σ : global_env_ext) L t :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_levels_xpb L t -> wf_universes Σ t.
Proof.
  intros hL. have hu := fun u => mvp_univ_okb_wf Σ L u hL.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - exact (mvp_sort_okb_wf Σ L s hL).
  - move=> /andP [/andP [/andP [h1 h2] h3] h4].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) -/(wf_universes Σ t3)
      (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt1 h3) (IHt2 h4) (IHt3 h5). reflexivity.
  - move=> /andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) -/(wf_universes Σ t3) -/(wf_universes Σ t4)
      (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt1 h3) (IHt2 h4) (IHt3 h5) (IHt4 h6). reflexivity.
  - intros h. solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [/andP [/andP [h1 h2] h3] h4].
    rw /wf_universes /= -/(wf_universes Σ t) (mvp_sort_okb_wf Σ L _ hL h3) (IHt h4).
    apply/andP; split; [solve_all|]. apply/andP; split; [solve_all|]. reflexivity.
  - move=> /andP [/andP [h1 h2] h3].
    rw /wf_universes /= -/(wf_universes Σ t) (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt h3). reflexivity.
Qed.

Section XP.
Context {orc : mvp_orc} (D : global_declarations).

Definition mvp_xoko_gp (wf : nat -> term -> bool) (cv : context -> sort -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  match ue with
  | Some L =>
    let n := mvp_xo_drop_g wf doms in
    let l := skipn n doms in
    let x0 := mvp_lower n x in
    match mvp_xo_ctx D l with
    | Some Γ0 =>
      if subst (mvp_xo_rels n #|l|) 0 x0 == x then if closedn #|l| x0 then
      if forallb (wf 0) l then if forallb (closedu 0) l then if forallb (mvp_levels_xb L) l then
      if closedu 0 x0 then if mvp_levels_xpb L x0 then
      if closedu 0 A then if closedn 0 A then if wf 0 A then if mvp_levels_xb L A then
      if mvp_ctx_check_cv (lookup_global D) mvp_poly_inst cv [] Γ0 then
        match mvp_infer_cv (lookup_global D) mvp_poly_inst cv Γ0 A with
        | Some (tSort s) => mvp_check_cvpi (lookup_global D) mvp_poly_inst cv Γ0 s x0 A
        | _ => false
        end
      else false else false else false else false else false else false else false else false else false
      else false else false else false
    | None => false
    end
  | None => false
  end.

Definition mvp_xoko_p (cvy : context -> sort -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  mvp_xoko_gp mvp_wfu cvy ue doms x A.

(** The strengthening of run 189 ([mvp_xoko_s]) around any oracle [ok]. *)
Definition mvp_xo_strw (ok : list term -> term -> bool) (doms : list term) (x : term) : bool :=
  let '(d', s, t) := mvp_xo_strg mvp_wfu x 0 0 doms in
  let x' := subst t 0 x in
  if subst s 0 x' == x then ok d' x' else false.

Definition mvp_xoko_sp (cvy : context -> sort -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  mvp_xo_strw (fun d' x' => mvp_xoko_p cvy ue d' x' A) doms x.

Lemma mvp_xo_strw_inv ok doms x : mvp_xo_strw ok doms x = true ->
  { d' : list term & { s : list term & { x' : term |
    #|s| = #|d'| /\
    (forall j B, nth_error d' j = Some B -> exists k, nth_error s j = Some (tRel k) /\ nth_error doms k = Some B) /\
    x = subst s 0 x' /\ ok d' x' = true } } }.
Proof.
  rw /mvp_xo_strw. have hs := mvp_xo_strg_spec mvp_wfu x doms 0 0.
  destruct (mvp_xo_strg mvp_wfu x 0 0 doms) as [[d' s] t].
  destruct hs as [el hn].
  destruct (subst s 0 (subst t 0 x) == x) eqn:e; [|discriminate].
  intros h. exists d', s, (subst t 0 x). split; [exact el|]. split; [exact hn|].
  split; [symmetry; exact (eqb_eq _ _ e)|exact h].
Qed.

Lemma mvp_xoko_gp_inv wf cv (hwf : forall k t, wf k t = true -> mvp_wfu k t = true) ue doms x A :
  mvp_xoko_gp wf cv ue doms x A = true ->
  { L : LevelSet.t & { n : nat & { Γ0 : context & { x0 : term & { s : sort | ue = Some L /\
    map decl_type Γ0 = skipn n doms /\ (forall d, In d Γ0 -> d.(decl_body) = None) /\
    (forall B, In B (skipn n doms) -> exists s', mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B = Some (tSort s')) /\
    x = subst (mvp_xo_rels n #|Γ0|) 0 x0 /\ closedn #|Γ0| x0 /\
    forallb (mvp_wfu 0) (skipn n doms) /\ forallb (closedu 0) (skipn n doms) /\ forallb (mvp_levels_xb L) (skipn n doms) /\
    closedu 0 x0 /\ mvp_levels_xpb L x0 /\ closedu 0 A /\ closedn 0 A /\ mvp_wfu 0 A /\ mvp_levels_xb L A /\
    mvp_ctx_check_cv (lookup_global D) mvp_poly_inst cv [] Γ0 /\
    mvp_infer_cv (lookup_global D) mvp_poly_inst cv Γ0 A = Some (tSort s) /\
    mvp_check_cvpi (lookup_global D) mvp_poly_inst cv Γ0 s x0 A } } } } }.
Proof.
  have hwl : forall l, forallb (wf 0) l = true -> forallb (mvp_wfu 0) l = true.
  { intros l0 hl0. apply forallb_forall => t ht. exact (hwf 0 t (proj1 (forallb_forall _ _) hl0 t ht)). }
  rw /mvp_xoko_gp. destruct ue as [L|]; [|discriminate]. cbv zeta.
  destruct (mvp_xo_ctx _) as [Γ0|] eqn:eΓ; [|discriminate].
  destruct (mvp_xo_ctx_spec _ _ _ eΓ) as [em [eb ei]].
  have el : #|skipn (mvp_xo_drop_g wf doms) doms| = #|Γ0| by rw -em length_map.
  rw el. intros h.
  repeat match type of h with context [if ?b then _ else _] =>
    lazymatch type of b with bool => let e := fresh "e" in destruct b eqn:e; [|discriminate h] end end.
  destruct (mvp_infer_cv _ _ _ Γ0 A) as [T0|] eqn:eA; [|discriminate h].
  destruct T0; try discriminate h.
  exists L, (mvp_xo_drop_g wf doms), Γ0, (mvp_lower (mvp_xo_drop_g wf doms) x). eexists.
  repeat split; try eassumption; try (apply hwl; eassumption); try (apply hwf; eassumption).
  symmetry. exact (eqb_eq _ _ e).
Qed.
End XP.

Section SoundP.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {orc : mvp_orc}.
Context (Σ : global_env_ext) (wfΣ : wf Σ) (D : global_declarations)
  (hlk : forall k, lookup_global D k = lookup_env Σ.1 k)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

(** The statement of [mvp_xoko_c_typed]. *)
Lemma mvp_xoko_p_typed cvy (hcvy : mvp_cv_sound Σ cvy) ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) doms x A : mvp_xoko_p D cvy ue doms x A = true ->
  { n : nat & { Γ0 : context & { x0 : term &
    (map decl_type Γ0 = skipn n doms) × (forall d, In d Γ0 -> d.(decl_body) = None) ×
    (x = subst (mvp_xo_rels n #|Γ0|) 0 x0) × (closedn #|Γ0| x0) ×
    (forallb (mvp_wfu 0) (skipn n doms)) × (forallb (closedu 0) (skipn n doms)) ×
    (closedu 0 x0) × (closedu 0 A) × (closedn 0 A) × (mvp_wfu 0 A) ×
    wf_local Σ Γ0 × Σ ;;; Γ0 |- x0 : A × { s : sort & Σ ;;; Γ0 |- A : tSort s } ×
    (forall B, In B (skipn n doms) -> { s : sort & Σ ;;; [] |- B : tSort s }) } } }.
Proof.
  intros h. destruct (mvp_xoko_gp_inv D mvp_wfu cvy (fun _ _ h => h) ue doms x A h) as
    (L & n & Γ0 & x0 & s & eL & em & eb & ei & ex & hcl & hwf & hcu & hlv & hcux & hlvx & hcuA & hclA & hwA & hlvA & hctx & hinf & hck).
  exists n, Γ0, x0.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
  have hw : wf_local Σ Γ0.
  { rw -(app_context_nil_l Γ0). refine (mvp_ctx_check_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvy [] Γ0 hctx localenv_nil _).
    apply forallb_forall. intros d hd.
    apply (mvp_levels_xb_wf Σ L _ hL).
    have hin : In d.(decl_type) (skipn n doms) by rw -em; exact (in_map decl_type _ _ hd).
    exact (proj1 (forallb_forall _ _) hlv _ hin). }
  have tA : Σ ;;; Γ0 |- A : tSort s.
  { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvy
      A Γ0 _ hinf hw (mvp_levels_xb_wf Σ L _ hL hlvA)). }
  have tx : Σ ;;; Γ0 |- x0 : A.
  { exact (mvp_check_cvpi_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvy
      Γ0 s x0 A hck hw (mvp_levels_xpb_wf Σ L _ hL hlvx) tA). }
  have tl : forall B, In B (skipn n doms) -> { s : sort & Σ ;;; [] |- B : tSort s }.
  { intros B hB.
    have hex := ei B hB.
    destruct (mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B) as [T|] eqn:eB;
      [|exfalso; destruct hex as [? es]; discriminate es].
    destruct T; try (exfalso; destruct hex as [? es]; discriminate es).
    eexists.
    exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _
      (mvp_cv_ext_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) D)
      B [] _ eB localenv_nil (mvp_levels_xb_wf Σ L _ hL (proj1 (forallb_forall _ _) hlv _ hB))). }
  repeat split; try assumption. exists s. exact tA.
Qed.
End SoundP.
